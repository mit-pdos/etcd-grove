/-
The consistent-index protocol of etcd's apply thread (`server/etcdserver/server.go`): the
shared vocabulary of the apply thread's specs (`Spec/EtcdServer__*.lean`). Lean-first (no
Rocq counterpart).

**What the consistent index is for.** The backend persists, in one bbolt transaction, the
effects of applied raft entries *and* the consistent index `ci`: after a crash, etcd
replays the raft log from `ci + 1`, applying to the backend only the entries above `ci`
(`apply`: `shouldApplyV3 = e.Index > ci`). So every commit must persist a `ci` that matches
the effects it persists: an entry with effects in the backend and an index above the saved
`ci` is applied twice after a crash (double apply); an entry at or below the saved `ci` whose
effects are not in the backend is never applied (lost update, etcd's #13766).

**The model.** The batch transaction's buffer is not modelled as data but by two indices
(ghost, the apply thread's): `eff`, the index of the last entry with writes in the buffer,
and `p`, the index through which every entry has been processed (its writes, if any, are in
the buffer). The invariant `consInv`, whenever no entry's writes are in flight, has
`eff ≤ ci ≤ p` (`ci` read as the stored index while the consistent index is 0, unloaded:
`cik`). A commit holds the batch transaction's lock and saves `ci` as the stored meta index
(`OnPreCommitUnsafe` → `UnsafeSave`), so what it persists satisfies `eff ≤ meta ≤ p`: exactly
the two properties above.

**Who moves what.** The apply thread is the only writer of `ci`, `p` and `eff`; it holds half
of a ghost variable with all four of `(k, p, eff, pending)` (`applyThread`), the invariant the
other half. The steps (the lemmas below):
- loading `ci` (it is 0 after `NewConsistentIndex`/`SetBackend`) from the stored index: `cik`
  unchanged (`ci_load_au`, for `ConsistentIndex`/`UnsafeConsistentIndex`);
- the post-lock hook, under the batch transaction's lock, before an entry's writes:
  `ci := i` for the entry `i = p + 1` being applied, with its writes now in flight
  (`pending`; the lock's token `pend` is deposited in the invariant: `hook_set_au`);
- the entry's writes, still under the lock: `p, eff := i` (`writes_done`, which takes `pend`
  back);
- an entry processed with no writes (the applier's contract says so of its outcome without
  the lock; or the code applies nothing, as for an entry without data): `p := i`
  (`skip_done`); then `ci := i` outside the lock (`ci_advance_au`, the deferred update in
  `applyEntryNormal`).
A commit, holding `pend`, finds the invariant out of the in-flight state, reads `ci` and saves
it (`commit_save_au`).

**The backend's meta keys.** The batch lock's invariant `batchLockInv` holds the batch
transaction's meta keys `TM mm` (the backend's resource: `metaWriter`'s view), half of a ghost
mirror of them, and `pend`. The read view (what `ReadTx` reads) is only ever read in the boot
window (`bootWinSt`: nothing in flight, `ci` 0 or the loaded index), and then the stored meta keys
are `γ.m0`, the meta keys the backend was opened with (`bootView`: a read returns `m0`): the only
writers of the keys since the open are the commits' hooks, storing `ci`'s pair, which is nothing
(`ci` 0) or the loaded `γ.m0` again (2026-12-02: until then `readView`, which needed the keys
unwritten, `written` false, and so did not survive the commits of a restart's boot window).

**One protocol, several backends** (D22 receiver epochs, S7f, 2026-10-23; `notes/decisions.md`,
"D22 receiver epochs, S7f carried out"). The names split: the logical ones (`ci`, `st`, `fz`, and
`cur`, `reg`) are the server's for good, the physical ones (`ApplyPhys`: `mt`, `wr`, `pend`, `m0`)
a backend's. The invariant reads only the logical names (`consInv (γ.withPh π) = consInv γ`); the
current backend's physical names are a ghost variable `cur`, half the invariant's, half the apply
thread's (`curOwn`, in `applyThread` and `freezeY`), so every step of the apply thread is at the
current backend's names, and the registry `reg` (a monotone list) holds every backend's names the
protocol has had, the current last. `applySnapshot`'s swap (`ci_swap_au`, at `ci.SetBackend`'s
store of 0) retires the current names: their mirror's invariant half joins `retiredInv`, bounded by
`ciEff`, which never decreases; the old backend's batch lock keeps its registration (`applyRegd`, in
`batchLockInv`), so the commit of its `Close`, which runs the server's hooks (one hooks object for
every backend), still goes through `commit_save_au` (its retired case). The protocol's allocation
for the boot backend: `consInv_alloc`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex


/-- The protocol invariant's namespace. -/
abbrev applyN : Namespace := nroot.@"apply"

/-- The apply thread's state: the consistent index `k`, processed-through `p`, the last entry
with writes in the buffer `eff`, and whether an entry's writes are in flight. -/
structure ApplyState where
  k : w64
  p : w64
  eff : w64
  pending : Bool
deriving DecidableEq

instance ApplyState.countable : Pos.Countable ApplyState :=
  .ofInjective (fun s => Pos.Countable.encode (s.k, s.p, s.eff, s.pending))
    (by rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h; have h := Pos.encode_inj h; simp_all)

-- (D67 layer 4) for the placeholder names of `ApplyPhys.bn` (moved here from `InvApplier.lean`)
deriving instance Inhabited for backend.BNames

/-- **The protocol's physical names** (D22 receiver epochs, S7f, 2026-10-23): those of one
backend, which `applySnapshot`'s swap replaces: the stored index's mirror `mt`, the read view's
`wr`, the batch lock's token `pend`, and the meta keys the backend was opened with `m0`. -/
structure ApplyPhys where
  /-- `ghostVar w64`: the batch transaction's stored meta index, half the batch lock's, half the
  invariant's (the current backend's in `consInvAt`, a retired one's in `retiredInv`) -/
  mt : GName
  /-- `ghostVar Bool`: a commit has stored meta keys since the backend was opened -/
  wr : GName
  /-- `token`: the batch lock's; the invariant's while an entry's writes are in flight -/
  pend : GName
  /-- the meta keys the backend was opened with -/
  m0 : MetaCI
  /-- (D22 receiver epochs, S8b, 2026-10-24) the backend's write-back tokens' name (`γB.wb`):
  a hook of this backend, while it is a future one, refutes the fresh payment rights deposited
  for it (`fut_resolve`); read by nothing else -/
  bwb : GName
  /-- (S8b) the backend's open token's name (`γB.opn`), likewise -/
  bopn : GName
  /-- (2026-11-29, the meta-read fix) the backend's close right's name (`γB.cls`): with `bopn`, the
  names of the backend's open token (`backend.bOpen`), so that a `Close` of the backend finds the
  open share of the apply thread's meta reader (`applyMeta`) at its own names -/
  bcls : GName
  /-- (keepfix (c)) the raft-term key the backend was opened with (`metaRaftTermOf` of its data) -/
  rk0 : Option (w64 × w64)
  /-- (claim tie step 4, ledger 2026-12-08) `dghostVar w64`: the claim number of the backend's claim key
  (`claimNum`), half the batch lock's (`metaTMR`), half the apply thread's (`apply.claimHalf`, through `E.γck`) -/
  ck : GName
  /-- (I-L, the fold, ledger 2026-12-12) `monoNatAuthOwn`: the backend's I-L counter (the length of the committed
  prefix its batch lock's rest view is the image of), allocated where the backend's names are, at its opened stored
  index (`uint.nat m0.1`, `lsOwn`); half the batch lock's (`srvPr`), half the apply protocol's link (`consLk`'s boot
  part, then the server link's live part, `ilLk`) -/
  ls : GName
  /-- (I-L, ledger 2026-12-12 "the batch lock's floor as a fixed row of `metaTMR`") `monoNatAuthOwn`: the lock
  generation's floor of the stored index (`srvLockQ`), allocated where the backend's names are, at its opened stored
  index (`srvLockQ_alloc`); the whole authority in the batch lock's resource (`metaTMR`), moved up by every save -/
  q : GName
  /-- (I-L; D67 step 2, ledger 02e20d94b30) `ghostVar` of the backend's committed hook keys (`γB.hkc`): half
  `readTx.mu`'s (the backend's), half the protocol's (`hkcP`: `consInvAt`/`consFrozen` for the current backend,
  `retiredInv` for a retired one, the futures' entry for an announced one), moved together at every commit by the
  server's law (`srvHkcLaw`) -/
  hkc : GName
  /-- (I-L; D67 layer 4, ledger 472857eec67) the backend's names (`futPhys` sets them): the names the apply thread's meta
  reader (`applyMeta`) and the post-lock hook's lent read are at -/
  bn : backend.BNames
  /-- (I-L; D67 layer 4) the backend's table, hook budget and batch limit (`mvcc.KBReal`'s `BT`, `hookMax`, `limit`), which
  determine its parameters (`ApplyPhys.bP`); set with the names at the open (`(bootBT, 4, lim)` at the boot, the old
  backend's at a snapshot's swap) -/
  bp : GMap GoString w64 × Nat × w64
  /-- (I-CU; W68, ledger 2026-12-13) the raft term's history cell of the consistent index the backend's hooks save
  (`CINames.rs` of the protocol's `ci`, set at every construction, kept by `futPhys`): the tagged raft-term rows
  (`metaTMR`, `metaRkOk`) and the committed keys' row (`hkcP`) carry its shot -/
  rs : GName

instance ApplyPhys.countable : Pos.Countable ApplyPhys :=
  .ofInjective
    (fun π => Pos.Countable.encode (π.mt, π.wr, π.pend, π.m0, π.bwb, π.bopn, π.bcls, π.rk0, π.ck, π.ls, π.q, π.hkc,
      π.bn, π.bp, π.rs))
    (by rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩ ⟨a', b', c', d', e', f', g', h', i', j', k', l', m', n', o'⟩ hh;
        have hh := Pos.encode_inj hh; simp_all)

/-- (I-L; D67 layer 4, ledger 472857eec67) **The parameters of the physical names' backend** (`mvcc.KBReal.P` at the
recorded table, hook budget and limit; the location, store name and compaction flag do not enter `KBReal.P`). -/
def ApplyPhys.bP (π : ApplyPhys) : backend.BParams :=
  mvcc.KBReal.P ⟨π.bn, π.bp.1, π.bp.2.1, π.bp.2.2, null, π.mt, false⟩

/-- The ghost names of the protocol: the logical ones (`ci`, `st`, `fz`, `cur`, `reg`), fixed for
the server's life, and the current backend's physical ones (`ph`; D22 receiver epochs, S7f,
2026-10-23: until then all of them fixed, so the protocol was of one backend). -/
structure ApplyNames where
  /-- the consistent index's -/
  ci : CINames
  /-- `ghostVar ApplyState`: half the invariant's, half the apply thread's -/
  st : GName
  /-- `token`: the invariant's out of the stored-index window, the window's holder's in it
  (`consFrozen`; D22 the stored-index window, 2026-10-23) -/
  fz : GName
  /-- `ghostVar ApplyPhys` (S7f): the current backend's physical names, half the invariant's, half
  the apply thread's (`curOwn`, in `applyThread` or `freezeY`) -/
  cur : GName
  /-- `monoList ApplyPhys` (S7f): every backend's physical names the protocol has had, the
  current one last (the invariant's authority); a batch lock holds the index of its own
  (`applyRegd`), so its commits find their mirror whether its backend is current or retired -/
  reg : GName
  /-- `monoList (ApplyPhys × GName)` (D22 receiver epochs, S8b, 2026-10-24): every backend
  announced before it became current (`applySnapshot`'s new backend, from its open to
  `ci.SetBackend`), with a claim token's name; the invariant's authority, and per entry either its
  registration (its names in the registry, the claim token deposited) or its fresh payment rights
  (`futStash`); a future backend's batch lock holds its entry's index (`applyFut`) -/
  fut : GName
  /-- (bootstrap restart S4-A, 2026-12-02) `dghostVar Bool`: the boot window's flag, half the
  invariant's and half the booting thread's (`bootTok`) at `false` while the server boots; `true`,
  discarded, once the boot ended (`bootEnded`) -/
  bt : GName
  /-- (S4-A) `monoNat`: how many of the registry's first entries are dead (retired with their batch
  lock's half of the stored index's mirror in the invariant, so that no hook of theirs runs again:
  `bootRest`); the invariant's authority, `bootIdx`'s lower bound -/
  dn : GName
  /-- the physical names these names are at (the current backend's for the apply thread) -/
  ph : ApplyPhys
  /-- (I-R; D67 layers 4b+3c, ledger 11ae0cb3d21) the mode of the meta reads without `RLock`: `true` when the batch
  lock holder lends them its read of the shared read transaction (`metaBL`, `hookSpec`); the server's `rdOfAu`
  (admin requests excluded). Outside `ph`: fixed across snapshot replacement (`withPh` keeps it). -/
  rd : Bool

/-- The stored index's mirror of the names' backend. -/
abbrev ApplyNames.mt (γ : ApplyNames) : GName := γ.ph.mt
/-- The read view's `written` flag of the names' backend. -/
abbrev ApplyNames.wr (γ : ApplyNames) : GName := γ.ph.wr
/-- The batch lock's token of the names' backend. -/
abbrev ApplyNames.pend (γ : ApplyNames) : GName := γ.ph.pend
/-- The meta keys the names' backend was opened with. -/
abbrev ApplyNames.m0 (γ : ApplyNames) : MetaCI := γ.ph.m0
abbrev ApplyNames.rk0 (γ : ApplyNames) : Option (w64 × w64) := γ.ph.rk0

/-- **The names `γ` at the physical names `π`** (S7f): `γ`'s logical names. -/
abbrev ApplyNames.withPh (γ : ApplyNames) (π : ApplyPhys) : ApplyNames :=
  ⟨γ.ci, γ.st, γ.fz, γ.cur, γ.reg, γ.fut, γ.bt, γ.dn, π, γ.rd⟩

/-- The consistent index as an index of the backend: while `ci` is 0 (unloaded) the stored
meta index, which then is still the one the backend was opened with; else `ci`. -/
def ciEff (γ : ApplyNames) (k : w64) : w64 := if k = W64 0 then γ.m0.1 else k

/-- The protocol's relation, out of the in-flight state: no entry above `ci` has writes in
the buffer, and every entry at or below it has been processed. -/
def stOk (γ : ApplyNames) (s : ApplyState) : Prop :=
  uint.Z s.eff ≤ uint.Z (ciEff γ s.k) ∧ uint.Z (ciEff γ s.k) ≤ uint.Z s.p

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The invariant's part that depends on whether an entry's writes are in flight: if so,
the batch lock's token is here, `ci` is the entry `p + 1` and nothing above `p` has writes in
the buffer; if not, `stOk`. -/
def flightInv (γ : ApplyNames) (s : ApplyState) : IProp GF :=
  match s.pending with
  | true => iprop(token γ.pend ∗ ⌜s.k = s.p + 1⌝ ∗ ⌜uint.Z s.eff ≤ uint.Z s.p⌝ ∗
      ⌜uint.Z s.p < uint.Z s.k⌝)
  | false => iprop(⌜stOk γ s⌝)

instance flightInv_timeless (γ : ApplyNames) (s : ApplyState) :
    Timeless (flightInv (GF := GF) γ s) := by
  unfold flightInv; split <;> infer_instance

/-- **The meta keys written** (persistent; J8a-4, 2026-11-01, `notes/decisions.md`, "J8a-4"): a
commit stored a consistent index at the names `γ` since their backend was opened, or the names were
retired. Once written, for good: `γ.wr`'s `true` is discarded, so no step makes the keys unwritten
again. -/
def wrDone (γ : ApplyNames) : IProp GF := dghostVar γ.wr DFrac.discard true

instance wrDone_persistent (γ : ApplyNames) : Persistent (wrDone (GF := GF) γ) := by
  unfold wrDone; infer_instance

instance wrDone_timeless (γ : ApplyNames) : Timeless (wrDone (GF := GF) γ) := by
  unfold wrDone; infer_instance

/-- The invariant's record of whether the meta keys have been written since the backend was opened
(J8a-4, 2026-11-01): unwritten, `γ.wr` whole at `false`; written, `wrDone` (until then a
`ghostVar γ.wr 1 w`, which any opener of the invariant could set back to `false`). -/
def wrOwn (γ : ApplyNames) (w : Bool) : IProp GF :=
  match w with
  | true => wrDone γ
  | false => dghostVar γ.wr (DFrac.own 1) false

theorem wrOwn_true (γ : ApplyNames) : wrOwn (GF := GF) γ true = wrDone γ := rfl

theorem wrOwn_false (γ : ApplyNames) :
    wrOwn (GF := GF) γ false = dghostVar γ.wr (DFrac.own 1) false := rfl

instance wrOwn_timeless (γ : ApplyNames) (w : Bool) : Timeless (wrOwn (GF := GF) γ w) := by
  cases w
  · rw [wrOwn_false]; infer_instance
  · rw [wrOwn_true]; infer_instance

/-- The record set to written. -/
theorem wrOwn_done (γ : ApplyNames) (w : Bool) : ⊢ wrOwn (GF := GF) γ w ==∗ wrDone γ := by
  cases w
  · rw [wrOwn_false]
    iintro H
    imod dghostVar_update true $$ H with H
    unfold wrDone
    iapply dghostVar_persist $$ H
  · rw [wrOwn_true]
    iintro H
    imodintro
    iexact H

/-- The record set to written if `b`: written if it was or if `b`; written if `b`. -/
theorem wrOwn_or (γ : ApplyNames) (w b : Bool) :
    ⊢ wrOwn (GF := GF) γ w ==∗ wrOwn γ (w || b) ∗ (⌜b = false⌝ ∨ wrDone γ) := by
  cases b
  · rw [Bool.or_false]
    iintro H
    imodintro
    iframe H
    ileft
    ipureintro; rfl
  · rw [Bool.or_true, wrOwn_true]
    iintro H
    imod wrOwn_done γ w $$ H with #H
    imodintro
    isplitr
    · iexact H
    iright
    iexact H

/-- A meta key's stored value for `x`: absent for 0, else its big-endian encoding. (D67 step 2: moved here from
`CindexBackend`, for `hkMetaIs`.) -/
def encMeta (x : w64) : Option GoString := if x = W64 0 then none else some (u64Be x)

/-- (I-L; D67 step 2, ledger 02e20d94b30) **The hook keys `d` hold the meta pair `c`**: its index and term keys are
`encMeta c.*`. -/
def hkMetaIs (d : GMap (GoString × GoString) GoString) (c : MetaCI) : Prop :=
  d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName, go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes) = encMeta c.1 ∧
    d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName, go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes) = encMeta c.2

/-- (I-L; D67 step 2, ledger 02e20d94b30) **The protocol's fact of a backend's committed hook keys `d`**, at its
stored-index mirror `mi` (stage- and state-free): their pair `c` lies between the opened index and the mirror, and
at the opened index it is the opened pair. In the boot window the mirror is the opened index (`mi_win`), so the
committed pair is the opened one (`hkcOk_win`). Kept by a commit (the server's law, `srvHkcLaw`: the committed pair
is the batch lock's stored one, whose index is the mirror) and by a growing mirror (`hkcOk_mono`). -/
def hkcOk (m0 : MetaCI) (mi : w64) (d : GMap (GoString × GoString) GoString) : Prop :=
  ∃ c : MetaCI, hkMetaIs d c ∧ uint.Z m0.1 ≤ uint.Z c.1 ∧ uint.Z c.1 ≤ uint.Z mi ∧ (c.1 = m0.1 → c.2 = m0.2)

theorem hkcOk_mono {m0 : MetaCI} {mi mi' : w64} {d : GMap (GoString × GoString) GoString}
    (h : hkcOk m0 mi d) (hle : uint.Z mi ≤ uint.Z mi') : hkcOk m0 mi' d := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  exact ⟨c, h1, h2, by omega, h4⟩

/-- In the window (mirror at the opened index) the committed pair is the opened one. -/
theorem hkcOk_win {m0 : MetaCI} {d : GMap (GoString × GoString) GoString} (h : hkcOk m0 m0.1 d) :
    hkMetaIs d m0 := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hc1 : c.1 = m0.1 := word.unsigned_inj (by omega)
  have hc : c = m0 := Prod.ext hc1 (h4 hc1)
  exact hc ▸ h1

/-- The empty hook keys hold the pair `(0, 0)`: the placeholder's (`consInv_allocR` at `m0 = (0, 0)`). -/
theorem hkcOk_empty : hkcOk ((W64 0, W64 0) : MetaCI) (W64 0) (∅ : GMap (GoString × GoString) GoString) := by
  refine ⟨(W64 0, W64 0), ⟨?_, ?_⟩, Int.le_refl _, Int.le_refl _, fun _ => rfl⟩ <;>
    (unfold encMeta; simp only [↓reduceIte]; rfl)

/-- (I-CU; W68) **The raft-term key of hook keys `d`**, decoded as `schema.UnsafeReadConsistentIndexRaftTerm` does
(`metaRaftTermOf` on the keys). -/
def hkRk (d : GMap (GoString × GoString) GoString) : Option (w64 × w64) :=
  match d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
      go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes) with
  | some v => if v.length = 16 then some (beToU64 (v.take 8), beToU64 (v.drop 8)) else none
  | none => none

/-- (I-CU; W68) The empty hook keys hold no raft-term key. -/
theorem hkRk_empty : hkRk (∅ : GMap (GoString × GoString) GoString) = none := by
  unfold hkRk; rfl

/-- (I-CU; W68, ledger 2026-12-13) **The committed keys' raft-term row**: the raft-term key of `d` is the one the
backend `π` was opened with, or the history cell of `π`'s consistent index is shot (its raft term has been
non-zero). A hook writes the key only at a non-zero raft term (`UnsafeSave`'s `rsP`), so while the cell is pending
the key is the opened one. -/
def hkcRt (π : ApplyPhys) (d : GMap (GoString × GoString) GoString) : IProp GF :=
  iprop(⌜hkRk d = π.rk0⌝ ∨ rsSet π.rs)

instance hkcRt_persistent (π : ApplyPhys) (d : GMap (GoString × GoString) GoString) :
    Persistent (hkcRt (GF := GF) π d) := by unfold hkcRt; infer_instance
instance hkcRt_timeless (π : ApplyPhys) (d : GMap (GoString × GoString) GoString) :
    Timeless (hkcRt (GF := GF) π d) := by unfold hkcRt; infer_instance

/-- (I-CU; W68) The pending cell pins the committed keys' raft-term key to the opened one. -/
theorem hkcRt_pend (π : ApplyPhys) (d : GMap (GoString × GoString) GoString) :
    rsPend (GF := GF) π.rs ∗ hkcRt π d ⊢ rsPend π.rs ∗ ⌜hkRk d = π.rk0⌝ := by
  iintro ⟨Hp, #Hr⟩
  iunfold hkcRt at Hr
  icases Hr with (%H | #Hs)
  · iframe Hp; ipureintro; exact H
  · iexfalso; iapply rs_pend_set π.rs $$ [$Hp $Hs]

/-- (I-L; D67 step 2, ledger 02e20d94b30) **The protocol's half of the backend `π`'s committed hook keys**, at its
stored-index mirror `mi`, with the fact (`hkcOk`). In `consInvAt`/`consFrozen` (the current backend, at the
mirror's invariant value) and in a future backend's entry (at its opened index). (I-CU; W68) And their raft-term
row (`hkcRt`). -/
def hkcP (π : ApplyPhys) (mi : w64) : IProp GF :=
  iprop(∃ d : GMap (GoString × GoString) GoString, ghostVar π.hkc (1 : Qp).half d ∗ ⌜hkcOk π.m0 mi d⌝ ∗
    hkcRt π d)

instance hkcP_timeless (π : ApplyPhys) (mi : w64) : Timeless (hkcP (GF := GF) π mi) := by
  unfold hkcP; infer_instance

theorem hkcP_mono (π : ApplyPhys) (mi mi' : w64) (hle : uint.Z mi ≤ uint.Z mi') :
    hkcP (GF := GF) π mi ⊢ hkcP π mi' := by
  unfold hkcP
  iintro ⟨%d, Hd, %Hok, #Hrr⟩
  iexists d
  iframe Hd Hrr
  ipureintro; exact hkcOk_mono Hok hle

/-- The protocol invariant's state out of the stored-index window: the consistent index (the
client's half of its mirror), the protocol's state, the stored meta index `mi` and whether it has
been written since the backend was opened (`wrOwn`): a non-zero `ci` is not below the stored index;
while `ci` is 0 the stored index is the initial one (2026-12-02: until then "the keys unwritten",
`w = false`, which a reset of `ci` to 0 after commits, `recoverSnapshot`'s same-backend
`ci.SetBackend`, could not re-establish; the stored index is what `ciEff` needs, and a commit at
`ci = 0` stores nothing); the stored index is never below the initial one (commits store a `ci` not
below it: what makes the reset from the loaded index possible, `ci_reset_au`); the window's token. -/
def consInvAt (γ : ApplyNames) (s : ApplyState) (mi : w64) (w : Bool) : IProp GF :=
  iprop(ciIdx γ.ci s.k ∗ ghostVar γ.st (1 : Qp).half s ∗ ghostVar γ.mt (1 : Qp).half mi ∗
    wrOwn γ w ∗
    ⌜s.k ≠ W64 0 → uint.Z mi ≤ uint.Z s.k⌝ ∗
    ⌜s.k = W64 0 → mi = γ.m0.1⌝ ∗ ⌜uint.Z γ.m0.1 ≤ uint.Z mi⌝ ∗ flightInv γ s ∗ token γ.fz ∗
    -- (I-L; D67 step 2) the protocol's half of the committed hook keys, and a written index not 0
    hkcP γ.ph mi ∗ ⌜w = true → mi ≠ W64 0⌝)

/-- **The protocol frozen in the stored-index window** (D22 the stored-index window, 2026-10-23;
`notes/decisions.md`, "D22 the stored-index window carried out"): a commit stored the apply
thread's consistent index `s.k` (nothing in flight: `commit_freeze_au`), the apply thread
deposited a quarter of the protocol's state here and holds the other quarter, a quarter of the
stored index's mirror and the token `γ.fz` (`freezeY`). While frozen no step of the apply thread can
run (it holds no half of the state), so `ci` stays `s.k`, which every commit stores again. The
stored index is `ciEff γ s.k`: `s.k`, or, with `ci` 0 (2026-11-02, the merged snapshot's window
after a restart: `UnsafeSave` stores nothing), the initial `γ.m0.1`; the keys unwritten only with
`ci` 0; the stored index not below the initial one (as `consInvAt`'s). -/
def consFrozen (γ : ApplyNames) (s : ApplyState) (mi : w64) (w : Bool) : IProp GF :=
  iprop(ciIdx γ.ci s.k ∗ ghostVar γ.st (1 : Qp).half s ∗ ghostVar γ.st (1 : Qp).half.half s ∗
    ghostVar γ.mt (1 : Qp).half.half mi ∗ wrOwn γ w ∗
    ⌜mi = ciEff γ s.k ∧ uint.Z γ.m0.1 ≤ uint.Z mi ∧ (w = false → s.k = W64 0) ∧
      s.pending = false ∧ stOk γ s⌝ ∗
    -- (I-L; D67 step 2) as `consInvAt`'s
    hkcP γ.ph mi ∗ ⌜w = true → mi ≠ W64 0⌝)

instance consFrozen_timeless (γ : ApplyNames) (s : ApplyState) (mi : w64) (w : Bool) :
    Timeless (consFrozen (GF := GF) γ s mi w) := by
  unfold consFrozen; infer_instance

/-- **The retired backends' mirrors** (D22 receiver epochs, S7f, 2026-10-23): for every backend
`applySnapshot` replaced, the invariant's half of its stored index's mirror, at most `c` (the
current consistent index as an index, `ciEff`): an old backend's batch lock (its `Close` commits
through the server's hooks, one hooks object for every backend) stores whatever `ci` holds, which,
when not 0, is not below its stored index (`commit_save_au`'s retired case); (J8a-4, 2026-11-01)
its meta keys written (`wrDone`, set at the swap: `ci_swap_au`), so that its commits may store a
term and no read view of it is left; (bootstrap restart S4-A, 2026-12-02) the mirror not below the
index the backend was opened with (as `consInvAt`'s: commits store a `ci` not below it). -/
def retiredInv (l : List ApplyPhys) (c : w64) : IProp GF :=
  iprop([∗list] π ∈ l, ∃ mr : w64, ghostVar π.mt (1 : Qp).half mr ∗
    ⌜uint.Z mr ≤ uint.Z c ∧ uint.Z π.m0.1 ≤ uint.Z mr⌝ ∗ dghostVar π.wr DFrac.discard true ∗
    -- (I-L; D67 step 2) the protocol's half of the committed hook keys (no fact: no read is at retired names)
    ∃ d : GMap (GoString × GoString) GoString, ghostVar π.hkc (1 : Qp).half d)

instance retiredInv_timeless (l : List ApplyPhys) (c : w64) :
    Timeless (retiredInv (GF := GF) l c) := by
  unfold retiredInv; infer_instance

/-- The retired mirrors' bound only grows. -/
theorem retiredInv_mono (l : List ApplyPhys) (c c' : w64) (h : uint.Z c ≤ uint.Z c') :
    retiredInv (GF := GF) l c ⊢ retiredInv l c' := by
  unfold retiredInv
  apply BigSepL.bigSepL_mono_of_forall
  intro _ π
  iintro ⟨%mr, Hm, %Hr, #Hd, Hh⟩
  iexists mr
  iframe Hm Hd Hh
  ipureintro; omega

/-- **A future backend's deposit** (D22 receiver epochs, S8b, 2026-10-24): the fresh payment rights
of a backend whose write-back and open names are `π`'s: every write-back token and the clients'
half of the open ghost (D22 S8d, 2026-10-26: until then all of `backend.bFresh`, whose close right
`γB.cls` the deposit does not name, so its depositor keeps it: `ci_announce`). While they are here
no commit runs that backend's hooks (`backend.hook_fresh_false`). -/
def futStash (π : ApplyPhys) : IProp GF :=
  iprop(ownToks π.bwb backend.wbInit ∗ dghostVar π.bopn (DFrac.own (1 : Qp).half) false)

/-- **The announced backends** (S8b) against the registry's list `L`: the authority of the futures'
list `M`, each entry registered (its names in `L`, its claim token here) or still future (its
deposit). -/
def futInv (γ : ApplyNames) (L : List ApplyPhys) : IProp GF :=
  iprop(∃ M : List (ApplyPhys × GName), monoListAuthOwn γ.fut 1 M ∗
    [∗list] e ∈ M, ((⌜e.1 ∈ L⌝ ∗ token e.2) ∨ (futStash e.1 ∗ hkcP e.1 e.1.m0.1)))

instance futInv_timeless (γ : ApplyNames) (L : List ApplyPhys) :
    Timeless (futInv (GF := GF) γ L) := by
  unfold futInv futStash hkcP; infer_instance

/-- The announced backends against a longer registry. -/
theorem futInv_mono (γ : ApplyNames) (L L' : List ApplyPhys) (h : ∀ π, π ∈ L → π ∈ L') :
    futInv (GF := GF) γ L ⊢ futInv γ L' := by
  unfold futInv
  iintro ⟨%M, Ha, HM⟩
  iexists M
  iframe Ha
  iapply BigSepL.bigSepL_mono_of_forall (by
    intro _ _
    iintro (⟨%Hm, Ht⟩ | Hs)
    · ileft; iframe Ht; ipureintro; exact h _ Hm
    · iright; iexact Hs) $$ HM

/-- Setting a list's element to itself. -/
theorem futList_set_self {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.set i x = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hi

/-- **The dead backends' mirror halves** (bootstrap restart S4-A, 2026-12-02): for each of the
physical names `l`, the batch lock's half of its stored index's mirror, given to the invariant at a
boot swap (`ci_swap_bootR`), from the closed backend's lock resource (or the never-opened
placeholder's): with the retired entry's own half the mirror is whole here, so no batch lock of
those names, which holds a half, exists again (`ghostVar_three_halves`). -/
def deadInv (l : List ApplyPhys) : IProp GF :=
  iprop([∗list] π ∈ l, ∃ v : w64, ghostVar π.mt (1 : Qp).half v)

instance deadInv_timeless (l : List ApplyPhys) : Timeless (deadInv (GF := GF) l) := by
  unfold deadInv; infer_instance

/-- (S4-A) The registry's entries in order of the index their backend was opened with. -/
def regSorted (L : List ApplyPhys) : Prop :=
  L.Pairwise (fun a b => uint.Z a.m0.1 ≤ uint.Z b.m0.1)

/-- **The boot window's part of the registry** (bootstrap restart S4-A, 2026-12-02): the registry
`l ++ [γ.ph]` sorted by the opened index; the first `nd` retired entries dead (`deadInv`; `nd`
the authority of `γ.dn`); and either the boot is on (the invariant's half of `γ.bt` at `false`, the
booting thread holding the other, `bootTok`) and every retired entry is dead, or it ended
(`γ.bt`'s `true`, discarded: `bootEnded`). So an index loaded during the boot from the current
backend is that backend's opened one with every earlier entry dead (`bootIdx`, `boot_mint`), which a
hook saving it at raft term 0 needs (`regd_bootIdx`). -/
def bootRest (γ : ApplyNames) (l : List ApplyPhys) : IProp GF :=
  iprop(⌜regSorted (l ++ [γ.ph])⌝ ∗ ∃ nd : Nat, monoNatAuthOwn γ.dn 1 nd ∗ ⌜nd ≤ l.length⌝ ∗
    deadInv (l.take nd) ∗
    ((dghostVar γ.bt (DFrac.own (1 : Qp).half) false ∗ ⌜nd = l.length⌝) ∨
      dghostVar γ.bt DFrac.discard true))

instance bootRest_timeless (γ : ApplyNames) (l : List ApplyPhys) :
    Timeless (bootRest (GF := GF) γ l) := by
  unfold bootRest; infer_instance

/-- **The booting thread's token** (S4-A): the other half of the boot flag, at `false`. -/
def bootTok (γ : ApplyNames) : IProp GF := dghostVar γ.bt (DFrac.own (1 : Qp).half) false

instance bootTok_timeless (γ : ApplyNames) : Timeless (bootTok (GF := GF) γ) := by
  unfold bootTok; infer_instance

/-- **The boot ended** (S4-A; persistent): the boot flag's `true`, discarded. -/
def bootEnded (γ : ApplyNames) : IProp GF := dghostVar γ.bt DFrac.discard true

instance bootEnded_persistent (γ : ApplyNames) : Persistent (bootEnded (GF := GF) γ) := by
  unfold bootEnded; infer_instance

instance bootEnded_timeless (γ : ApplyNames) : Timeless (bootEnded (GF := GF) γ) := by
  unfold bootEnded; infer_instance

/-- **An index loaded during the boot** (bootstrap restart S4-A, 2026-12-02; persistent): `k` is the
opened index of an entry `π` of the registry `greg` every earlier entry `L` of which is dead (`γ.dn`
at least `L`'s length). Minted while booting from the current backend's names (`boot_mint`); what
the server's pair predicate (`srvCIP`) asks of an index loaded at raft term 0. -/
def bootIdx (greg gdn : GName) (k : w64) : IProp GF :=
  iprop(∃ (L : List ApplyPhys) (π : ApplyPhys), monoListLbOwn greg (L ++ [π]) ∗
    monoNatLbOwn gdn L.length ∗ ⌜π.m0.1 = k⌝)

instance bootIdx_persistent (greg gdn : GName) (k : w64) :
    Persistent (bootIdx (GF := GF) greg gdn k) := by
  unfold bootIdx; infer_instance

/-- **The protocol's registry and retired backends** at the names `γ` (S7f): the authority of the
registry (the retired backends' physical names `l`, then the current `γ.ph`) and the retired
mirrors (`retiredInv`, at most `c`); (S8b) the announced backends against the registry
(`futInv`); (bootstrap restart S4-A, 2026-12-02) the boot window's part (`bootRest`). -/
def consRest (γ : ApplyNames) (l : List ApplyPhys) (c : w64) : IProp GF :=
  iprop(monoListAuthOwn γ.reg 1 (l ++ [γ.ph]) ∗ retiredInv l c ∗ futInv γ (l ++ [γ.ph]) ∗
    bootRest γ l)

instance consRest_timeless (γ : ApplyNames) (l : List ApplyPhys) (c : w64) :
    Timeless (consRest (GF := GF) γ l c) := by
  unfold consRest; infer_instance

/-- **The protocol's image row, bundled with its timelessness** (T10 step 3, 2026-11-26): the row
`IR eff p` that `consInv γ Rw` keeps at the protocol's `(eff, p)`. Bundled so that `Rw` unifies from
`inv applyN (consInv γ Rw)` and no `Timeless` instance goal is left at a call (the unbundled row's
instance argument could not be synthesized while the row was a metavariable). `TRow.triv`: no row. -/
structure TRow (GF : BundledGFunctors) where
  IR : w64 → w64 → IProp GF
  tl : ∀ a b, Timeless (IR a b)

instance TRow.timeless (Rw : TRow GF) (a b : w64) : Timeless (Rw.IR a b) := Rw.tl a b

/-- No row. -/
abbrev TRow.triv : TRow GF := ⟨fun _ _ => iprop(True), fun _ _ => inferInstance⟩

/-- **The caller's link, bundled with its timelessness** (d6 §13.10, the boot posts restated, with
review (c2)'s D1 fix, 2026-12-05): a state-free boot part `B` and a live part `IL π s` at the protocol's
state `s` and the current backend's physical names `π` (I-L, the fold, ledger 2026-12-12: the server's link holds
the current backend's counter `π.ls`), which `consInv γ Rw Lk` keeps as `consLk γ Lk s` (at `γ.ph`). `bootstrap` takes the boot part from its
caller and puts it into the invariant it allocates; the caller (the server) later swaps it for the live
part. `TLink.triv`: no link. -/
structure TLink (GF : BundledGFunctors) where
  B : IProp GF
  IL : ApplyPhys → ApplyState → IProp GF
  tlB : Timeless B
  tl : ∀ π s, Timeless (IL π s)

instance TLink.timelessB (Lk : TLink GF) : Timeless Lk.B := Lk.tlB

instance TLink.timeless (Lk : TLink GF) (π : ApplyPhys) (s : ApplyState) : Timeless (Lk.IL π s) := Lk.tl π s

/-- No link. -/
abbrev TLink.triv : TLink GF := ⟨iprop(True), fun _ _ => iprop(True), inferInstance, fun _ _ => inferInstance⟩

/-- (I-L, the fold, ledger 2026-12-12) **A backend's counter at its opened stored index**, the half that is not the
batch lock's: what the link's boot part holds of the current backend (`consLk`), and what a swap brings in for the new
one (`ci_swap_auG`). Every backend's counter is allocated, both halves, at `uint.nat π.m0.1` (`lsOwn_alloc`). -/
def lsOwn (π : ApplyPhys) : IProp GF := monoNatAuthOwn π.ls (1 : Qp).half (uint.nat π.m0.1)

instance lsOwn_timeless (π : ApplyPhys) : Timeless (lsOwn (GF := GF) π) := by
  unfold lsOwn monoNatAuthOwn; infer_instance

/-- (I-L) **The server's batch-lock floor at the stored index `a`**: the authority of the lock generation's floor `γq`
at `a` (`metaTMR`'s fixed row at `π.q`; `kbIcLaw_floor` reads it). -/
def srvLockQ (γq : GName) (a : w64) : IProp GF := monoNatAuthOwn γq 1 (uint.nat a)

instance srvLockQ_timeless (γq : GName) (a : w64) : Timeless (srvLockQ (GF := GF) γq a) := by
  unfold srvLockQ monoNatAuthOwn; infer_instance

/-- (I-L) **The floor moves up with every save** (`metaTMR_after_save`). -/
theorem srvLockQ_hQ (γq : GName) :
    ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ srvLockQ (GF := GF) γq a ==∗ srvLockQ γq b) := by
  iintro !> %a %b %hab Ha
  unfold srvLockQ
  imod mono_nat_own_update (uint.nat b) (by word) $$ Ha with ⟨Ha, -⟩
  imodintro
  iexact Ha

/-- (I-L) **A lock generation's floor, allocated at the stored index `a` it opens at**: the row, and the lower bound the
data payload keeps (`kbIcLaw_floor`'s `hKB`). -/
theorem srvLockQ_alloc (a : w64) :
    ⊢ |==> ∃ γq : GName, srvLockQ (GF := GF) γq a ∗ monoNatLbOwn γq (uint.nat a) := by
  unfold srvLockQ
  iapply mono_nat_own_alloc

/-- (I-L) The row's lower bound at its index. -/
theorem srvLockQ_lb (γq : GName) (a : w64) :
    srvLockQ (GF := GF) γq a ⊢ srvLockQ γq a ∗ monoNatLbOwn γq (uint.nat a) := by
  unfold srvLockQ
  iintro Ha
  ihave #Hlb := monoNatLbOwn_get γq 1 (uint.nat a) $$ Ha
  iframe Ha Hlb

/-- (I-L) **Allocating a backend's counter** at the stored index `n`, both halves. -/
theorem lsOwn_alloc (n : Nat) :
    ⊢ |==> ∃ γls : GName, monoNatAuthOwn (GF := GF) γls (1 : Qp).half n ∗ monoNatAuthOwn γls (1 : Qp).half n := by
  imod mono_nat_own_alloc (GF := GF) n with ⟨%γls, Hn, -⟩
  have hsplit := (monoNatAuthOwn_fractional (GF := GF) γls n).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hsplit
  icases hsplit.1 $$ Hn with ⟨Hn1, Hn2⟩
  imodintro
  iexists γls
  iframe Hn1 Hn2

/-- **The link's part of the protocol invariant at the state `s`** (d6 §13.10, D1, with the `bootEnded`
guard): the boot part, or the boot ended and the live part at `s`. The guard is what lets the boot's own
state moves keep the link: the booting thread holds `bootTok γ`, which refutes `bootEnded γ`, so during
the boot the link is in its boot part, which no state names (`consLk_move`). (I-L, the fold, ledger 2026-12-12)
Both parts are at the current backend's names `γ.ph`: the boot part holds its counter's half at its opened stored
index (`lsOwn`), the live part the link's own (`Lk.IL γ.ph s`). (I-L, lead 10, ledger 2026-12-12 "the boot disjunct
at the stored index") In the boot part nothing is processed past the opened stored index: `s.p = γ.ph.m0.1` (the
allocation's state, and the boot's swaps', is `⟨0, m0, 0, false⟩`; the boot moves only `k`), so a commit in the boot
part stores the opened index (`commitLkW`). A step that processes an entry refutes the boot part (`lkStep_of_IL`). -/
def consLk (γ : ApplyNames) (Lk : TLink GF) (s : ApplyState) : IProp GF :=
  iprop((Lk.B ∗ lsOwn γ.ph ∗ ⌜s.p = γ.ph.m0.1⌝) ∨ (bootEnded γ ∗ Lk.IL γ.ph s))

instance consLk_timeless (γ : ApplyNames) (Lk : TLink GF) (s : ApplyState) :
    Timeless (consLk (GF := GF) γ Lk s) := by
  unfold consLk; infer_instance

/-- The boot's end is of the logical names. -/
theorem bootEnded_withPh (γ : ApplyNames) (π : ApplyPhys) :
    bootEnded (GF := GF) (γ.withPh π) = bootEnded γ := rfl

/-- The boot's end, at other physical names. -/
theorem bootEnded_toPh (γ : ApplyNames) (π : ApplyPhys) :
    bootEnded (GF := GF) γ ⊢ bootEnded (γ.withPh π) := by
  iintro H
  iunfold bootEnded
  iunfold bootEnded at H
  iexact H

/-- No link, after the boot: the link's part holds. -/
theorem consLk_triv (γ : ApplyNames) (s : ApplyState) : bootEnded (GF := GF) γ ⊢ consLk γ TLink.triv s := by
  iintro #He
  iunfold consLk
  iright
  iframe He

/-- No link: the link's part moves to any state that keeps `p` (its boot part names only `p`). -/
theorem consLk_triv_move (γ : ApplyNames) (s s' : ApplyState) (hp : s'.p = s.p) :
    consLk (GF := GF) γ TLink.triv s ⊢ consLk γ TLink.triv s' := by
  iunfold consLk
  iintro (⟨HB, Hl, %Hp⟩ | ⟨#He, -⟩)
  · ileft; iframe HB Hl; ipureintro; rw [hp]; exact Hp
  · iright; iframe He

/-- **The boot's state moves keep the link** (d6 §13.10, D1): the booting thread's token refutes the
live part's guard, so the link is in its boot part, at every state with the same `p`. -/
theorem consLk_move (γ : ApplyNames) (Lk : TLink GF) (s s' : ApplyState) (hp : s'.p = s.p) :
    bootTok (GF := GF) γ ∗ consLk γ Lk s ⊢ bootTok γ ∗ consLk γ Lk s' := by
  iunfold consLk
  iintro ⟨Ht, (⟨HB, Hl, %Hp⟩ | ⟨He, -⟩)⟩
  · iframe Ht
    ileft
    iframe HB Hl
    ipureintro; rw [hp]; exact Hp
  · iexfalso
    iunfold bootTok at Ht
    iunfold bootEnded at He
    icases dghostVar_agree γ.bt false _ true _ $$ Ht He with %H
    exact absurd H (by decide)

/-- **The boot's swap moves the link to the new backend** (I-L, the fold): the booting thread's token refutes the
live part, and the boot part's counter half is the new backend's (`lsOwn π'`), the old one's dropped. -/
theorem consLk_move_swap (γ : ApplyNames) (Lk : TLink GF) (π' : ApplyPhys) (s s' : ApplyState)
    (hp : s'.p = π'.m0.1) :
    bootTok (GF := GF) γ ∗ lsOwn π' ∗ consLk γ Lk s ⊢ bootTok γ ∗ consLk (γ.withPh π') Lk s' := by
  iintro ⟨Ht, Hls, HL⟩
  icases consLk_move γ Lk s s rfl $$ [$Ht $HL] with ⟨Ht, HL⟩
  iunfold consLk at HL
  iunfold consLk
  icases HL with (⟨HB, -⟩ | ⟨He, -⟩)
  · iframe Ht; ileft; iframe HB Hls; ipureintro; exact hp
  · iexfalso
    iunfold bootTok at Ht
    iunfold bootEnded at He
    icases dghostVar_agree γ.bt false _ true _ $$ Ht He with %H
    exact absurd H (by decide)

/-- **A mover of the link** (d6 §13.10): a resource `M` with which the protocol's state may move
without changing the link's part: the booting thread's token (`lkMove_boot`), or nothing for the
trivial link (`lkMove_triv`). What the steps shared by the boot and the apply thread take
(`ci_load_store_au`). -/
def lkMove (γ : ApplyNames) (Lk : TLink GF) (M : IProp GF) : Prop :=
  ∀ s s' : ApplyState, s'.p = s.p → M ∗ consLk γ Lk s ⊢ M ∗ consLk γ Lk s'

theorem lkMove_triv (γ : ApplyNames) : lkMove (GF := GF) γ TLink.triv iprop(True) := by
  intro s s' hp
  iintro ⟨Ht, HL⟩
  iframe Ht
  iapply consLk_triv_move γ s s' hp $$ HL

theorem lkMove_boot (γ : ApplyNames) (Lk : TLink GF) : lkMove (GF := GF) γ Lk (bootTok γ) :=
  fun s s' hp => consLk_move γ Lk s s' hp

/-- **A mover of the link's index only** (d6 §13.10.7's open item, built in §13.12): a resource `M` with
which the protocol's consistent index `k` may change, the rest of the state kept, without changing the
link's part. Narrower than `lkMove` (every move), which the server's link does not satisfy: its live part
reads the state's `eff`, `p` and `pending` (`srvLink`), not `k`. What the steps that change only `k`, shared
by the boot and the apply thread, take (`ci_load_store_au`, `wp_ci_getAt`). -/
def lkMoveK (γ : ApplyNames) (Lk : TLink GF) (M : IProp GF) : Prop :=
  ∀ (s : ApplyState) (k : w64), M ∗ consLk γ Lk s ⊢ M ∗ consLk γ Lk { s with k := k }

theorem lkMoveK_of_lkMove {γ : ApplyNames} {Lk : TLink GF} {M : IProp GF} (h : lkMove γ Lk M) :
    lkMoveK γ Lk M :=
  fun s k => h s { s with k := k } rfl

theorem lkMoveK_triv (γ : ApplyNames) : lkMoveK (GF := GF) γ TLink.triv iprop(True) :=
  lkMoveK_of_lkMove (lkMove_triv γ)

theorem lkMoveK_boot (γ : ApplyNames) (Lk : TLink GF) : lkMoveK (GF := GF) γ Lk (bootTok γ) :=
  lkMoveK_of_lkMove (lkMove_boot γ Lk)

/-- **A link that does not read the consistent index** moves with any `k`, with nothing (`M := True`). -/
theorem lkMoveK_of_IL (γ : ApplyNames) (Lk : TLink GF)
    (h : ∀ (π : ApplyPhys) (s : ApplyState) (k : w64), Lk.IL π s ⊢ Lk.IL π { s with k := k }) :
    lkMoveK (GF := GF) γ Lk iprop(True) := by
  intro s k
  iintro ⟨Ht, HL⟩
  iframe Ht
  iunfold consLk at HL
  iunfold consLk
  icases HL with (⟨HB, Hl, %Hp⟩ | ⟨He, HI⟩)
  · ileft; iframe HB Hl; ipureintro; exact Hp
  · iright
    iframe He
    iapply h γ.ph s k
    iexact HI

/-- **A step of the link** (d6 §13.12): with the resource `R`, the protocol's state may move from `s` to
`s'` keeping the link's part. The apply thread's steps take one at their own states (`hook_set_au`,
`writes_doneR`, `skip_doneR`, `ci_advance_au`): the trivial link's holds by default (`lkStep_triv`), the
server's by the link's own facts (`SrvLink.lean`). (d6 §13.12.5) An update: the server's link moves its counter
of `s.p` along. -/
abbrev lkStep (γ : ApplyNames) (Lk : TLink GF) (R : IProp GF) (s s' : ApplyState) : Prop :=
  R ∗ consLk γ Lk s ⊢ |==> consLk γ Lk s'

theorem lkStep_triv (γ : ApplyNames) (R : IProp GF) (s s' : ApplyState) (hp : s'.p = s.p := by rfl) :
    lkStep (GF := GF) γ TLink.triv R s s' := by
  iintro ⟨-, HL⟩
  imodintro
  iapply consLk_triv_move γ s s' hp $$ HL

/-- **A step of the live part alone gives a step of the link**: the boot part is kept as it is, if the step keeps
`p`; a step that processes an entry (moves `p`) refutes the boot part with its resource (`hB`). -/
theorem lkStep_of_IL (γ : ApplyNames) (Lk : TLink GF) (R : IProp GF) (s s' : ApplyState)
    (hB : s'.p = s.p ∨ (R ∗ Lk.B ⊢ False))
    (h : R ∗ Lk.IL γ.ph s ⊢ |==> Lk.IL γ.ph s') :
    lkStep (GF := GF) γ Lk R s s' := by
  iintro ⟨HR, HL⟩
  iunfold consLk at HL
  iunfold consLk
  icases HL with (⟨HB, Hl, %Hp⟩ | ⟨He, HI⟩)
  · rcases hB with hp | hf
    · imodintro; ileft; iframe HB Hl; ipureintro; rw [hp]; exact Hp
    · iexfalso; iapply hf $$ [$HR $HB]
  · imod h $$ [$HR $HI] with HI
    imodintro
    iright
    iframe He HI

/-- The protocol invariant: the current backend's physical names `π` (half of `γ.cur`), the
protocol at them out of the stored-index window (`consInvAt`) or frozen in it (`consFrozen`), the
registry and the retired backends' mirrors (`consRest`; D22 receiver epochs, S7f, 2026-10-23:
until then of one backend, all names fixed). Only `γ`'s logical names are read: `consInv
(γ.withPh π) = consInv γ`. (d6 §13.10, 2026-12-05) And the caller's link `Lk` at the state
(`consLk`). -/
def consInv (γ : ApplyNames) (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv) : IProp GF :=
  iprop(∃ (π : ApplyPhys) (l : List ApplyPhys) (s : ApplyState) (mi : w64) (w : Bool),
    ghostVar γ.cur (1 : Qp).half π ∗
    (consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w) ∗
    consRest (γ.withPh π) l (ciEff (γ.withPh π) s.k) ∗ □ Rw.IR s.eff s.p ∗ consLk (γ.withPh π) Lk s)

/- (T10 session 8) The protocol's image row `Rw`, read at the state's `(eff, p)`; timeless (the row
`∃ A, srvRLogLb A ∗ ⌜…⌝` is). -/
variable {Rw : TRow GF}

instance consInv_timeless (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF) :
    Timeless (consInv (GF := GF) γ Rw Lk) := by
  have hT' : ∀ a b, Timeless (iprop(□ Rw.IR a b) : IProp GF) := fun a b => inferInstance
  have hA : ∀ γ' s mi w, Timeless (consInvAt (GF := GF) γ' s mi w) := fun γ' s mi w => by
    unfold consInvAt; infer_instance
  unfold consInv; infer_instance

theorem consInv_withPh (γ : ApplyNames) (π : ApplyPhys) {Lk : TLink GF} :
    consInv (GF := GF) (γ.withPh π) Rw Lk = consInv γ Rw Lk := rfl

/-- The apply thread's (or the window's holder's) half of the current physical names: `γ.ph`
(S7f). -/
def curOwn (γ : ApplyNames) : IProp GF :=
  ghostVar γ.cur (1 : Qp).half γ.ph

instance curOwn_timeless (γ : ApplyNames) : Timeless (curOwn (GF := GF) γ) := by
  unfold curOwn; infer_instance

/-- The apply thread's half: the protocol's state is `s`, at the current backend's physical names
`γ.ph` (`curOwn`, S7f). -/
def applyThread (γ : ApplyNames) (s : ApplyState) : IProp GF :=
  iprop(ghostVar γ.st (1 : Qp).half s ∗ curOwn γ)

/-- **Split apply-thread ownership** at arbitrary fraction `q` of `γ.cur` (state half stays `1/2`;
plain `applyThread` stays unchanged at `1/2`, coinciding definitionally at `q = 1/2` via `applyThreadQ_half`). -/
def applyThreadQ (γ : ApplyNames) (q : Qp) (s : ApplyState) : IProp GF :=
  iprop(ghostVar γ.st (1 : Qp).half s ∗ ghostVar γ.cur q γ.ph)

instance applyThreadQ_timeless (γ : ApplyNames) (q : Qp) (s : ApplyState) :
    Timeless (applyThreadQ (GF := GF) γ q s) := by
  unfold applyThreadQ; infer_instance

theorem applyThreadQ_half (γ : ApplyNames) (s : ApplyState) :
    applyThread (GF := GF) γ s ⊣⊢ applyThreadQ γ (1 : Qp).half s :=
  .rfl

/-- Optional split apply-thread ownership: `none` reduces definitionally to plain `applyThread`
(preserving syntactic `iframe` matching on all existing callers), while `some q` is `applyThreadQ γ q`. -/
abbrev applyThreadOpt (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) : IProp GF :=
  match qo with
  | none => applyThread γ s
  | some q => applyThreadQ γ q s

theorem applyThreadOpt_eq_Q (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) :
    applyThreadOpt (GF := GF) γ qo s = applyThreadQ γ (qo.getD (1 : Qp).half) s := by
  cases qo <;> rfl

/-- **A batch lock's registration** (persistent; S7f): the physical names `γ.ph` are in the
protocol's registry. -/
def applyRegd (γ : ApplyNames) : IProp GF :=
  iprop(∃ i : Nat, monoListIdxOwn γ.reg i γ.ph)

instance applyRegd_persistent (γ : ApplyNames) : Persistent (applyRegd (GF := GF) γ) := by
  unfold applyRegd; infer_instance

instance applyRegd_timeless (γ : ApplyNames) : Timeless (applyRegd (GF := GF) γ) := by
  unfold applyRegd monoListIdxOwn monoListLbOwn; infer_instance

/-- **A batch lock's announcement** (persistent; D22 receiver epochs, S8b, 2026-10-24): the
physical names `γ.ph` are an entry of the announced backends (with some claim token). -/
def applyFut (γ : ApplyNames) : IProp GF :=
  iprop(∃ (j : Nat) (γc : GName), monoListIdxOwn γ.fut j (γ.ph, γc))

instance applyFut_persistent (γ : ApplyNames) : Persistent (applyFut (GF := GF) γ) := by
  unfold applyFut; infer_instance

/-- **What a batch lock knows of its names** (persistent; S8b): registered, or announced (a future
backend's: `fut_resolve` turns it into the registration in a hook, or refutes the hook). -/
def applyRegdF (γ : ApplyNames) : IProp GF :=
  iprop((applyRegd γ ∨ applyFut γ) ∗
    -- (I-CU; W68, ledger 2026-12-13) the names' history cell is the protocol's consistent index's (`rfl` at every
    -- construction: the names are allocated with `rs := γci.rs`, and `futPhys` keeps it)
    ⌜γ.ph.rs = γ.ci.rs⌝)

instance applyRegdF_persistent (γ : ApplyNames) : Persistent (applyRegdF (GF := GF) γ) := by
  unfold applyRegdF; infer_instance

/-- (I-CU; W68) A batch lock's names carry the consistent index's history cell. -/
theorem applyRegdF_rs (γ : ApplyNames) : applyRegdF (GF := GF) γ ⊢ ⌜γ.ph.rs = γ.ci.rs⌝ := by
  iintro H; iunfold applyRegdF at H; icases H with ⟨-, %h⟩; ipureintro; exact h

/-- The protocol's parts at `γ.withPh γ.ph` are at `γ`. -/
theorem consParts_ph (γ : ApplyNames) (l : List ApplyPhys) (s : ApplyState) (mi : w64) (w : Bool) :
    ((consInvAt (GF := GF) (γ.withPh γ.ph) s mi w ∨ consFrozen (γ.withPh γ.ph) s mi w) ∗
      consRest (γ.withPh γ.ph) l (ciEff (γ.withPh γ.ph) s.k)) ⊢
      (consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗ consRest γ l (ciEff γ s.k) := .rfl

/-- The protocol's parts at `γ` are at `γ.withPh γ.ph`. -/
theorem consParts_ph' (γ : ApplyNames) (l : List ApplyPhys) (s : ApplyState) (mi : w64)
    (w : Bool) :
    ((consInvAt (GF := GF) γ s mi w ∨ consFrozen γ s mi w) ∗ consRest γ l (ciEff γ s.k)) ⊢
      (consInvAt (γ.withPh γ.ph) s mi w ∨ consFrozen (γ.withPh γ.ph) s mi w) ∗
        consRest (γ.withPh γ.ph) l (ciEff (γ.withPh γ.ph) s.k) := .rfl

/-- **Opening the invariant with the apply thread's part of the current names** (S7f): the
current names are `γ.ph`; the invariant's half of them comes out with the protocol at `γ`. -/
theorem consInv_open (γ : ApplyNames) (Lk : TLink GF := TLink.triv) :
    consInv (GF := GF) γ Rw Lk ∗ curOwn γ ⊢ curOwn γ ∗ curOwn γ ∗
      ∃ (l : List ApplyPhys) (s : ApplyState) (mi : w64) (w : Bool),
        (consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗ consRest γ l (ciEff γ s.k) ∗
        □ Rw.IR s.eff s.p ∗ consLk γ Lk s := by
  iintro ⟨Hi, Hc⟩
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hc', Hi, Hr, #Hir, HL⟩
  iunfold curOwn at Hc
  icombine Hc Hc' gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  icases consParts_ph γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
  iunfold curOwn
  iframe Hc Hc'
  iexists l, s, mi, w
  iframe Hi Hr Hir HL

/-- Opening `consInv` with ANY fraction `q` of `γ.cur` (agreement only, never mutates `γ.cur`). -/
theorem consInv_openQ (γ : ApplyNames) (q : Qp) (Lk : TLink GF := TLink.triv) :
    consInv (GF := GF) γ Rw Lk ∗ ghostVar γ.cur q γ.ph ⊢
      ghostVar γ.cur q γ.ph ∗ curOwn γ ∗
      ∃ (l : List ApplyPhys) (s : ApplyState) (mi : w64) (w : Bool),
        (consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗ consRest γ l (ciEff γ s.k) ∗
        □ Rw.IR s.eff s.p ∗ consLk γ Lk s := by
  iintro ⟨Hi, Hc⟩
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hc', Hi, Hr, #Hir, HL⟩
  icombine Hc Hc' gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  icases consParts_ph γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
  iunfold curOwn
  iframe Hc Hc'
  iexists l, s, mi, w
  iframe Hi Hr Hir HL

/-- **Closing the invariant** at the current names `γ.ph` (S7f), the protocol from `s` to `s'`,
whose consistent index as an index (`ciEff`) has not decreased (the retired mirrors' bound), with
(T10 session 8) the image row at `s'`'s `(eff, p) = (e, p)`. -/
theorem consInv_close (γ : ApplyNames) (l : List ApplyPhys) (s s' : ApplyState) (mi : w64)
    (w : Bool) (hle : uint.Z (ciEff γ s.k) ≤ uint.Z (ciEff γ s'.k)) (e p : w64)
    (hep : s'.eff = e ∧ s'.p = p) (Lk : TLink GF := TLink.triv) :
    curOwn (GF := GF) γ ∗ consRest γ l (ciEff γ s.k) ∗ □ Rw.IR e p ∗ consLk γ Lk s' ∗
      (consInvAt γ s' mi w ∨ consFrozen γ s' mi w) ⊢ consInv γ Rw Lk := by
  obtain ⟨rfl, rfl⟩ := hep
  iintro ⟨Hc, Hr, #Hir, HL, Hi⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hr, Hf, Hbr⟩
  ihave Hr := retiredInv_mono l _ _ hle $$ Hr
  icases consParts_ph' γ l s' mi w $$ [$Hi Ha Hr Hf Hbr] with ⟨Hi, Hr⟩
  · iunfold consRest
    iframe Ha Hr Hf Hbr
  iunfold consInv
  iexists γ.ph, l, s', mi, w
  iunfold curOwn at Hc
  iframe Hc Hi Hr Hir HL

/-- The frozen invariant holds three quarters of the protocol's state: the apply thread,
holding its half, is not frozen. -/
theorem frozen_thread_false (γ : ApplyNames) (s s' : ApplyState) (mi : w64) (w : Bool) :
    consFrozen (GF := GF) γ s mi w ∗ ghostVar γ.st (1 : Qp).half s' ⊢ False := by
  unfold consFrozen
  iintro ⟨⟨-, Hs, Hq, -⟩, Hst⟩
  icombine Hs Hst gives %Hv
  obtain ⟨-, rfl⟩ := Hv
  ihave Hfull := (ghostVar_split_half γ.st 1 s).2 $$ [Hs Hst]
  · iframe
  icombine Hfull Hq gives %Hv
  exfalso
  exact Qp_one_add_not_le _ Hv.1

/-- The batch transaction lock's invariant, for the backend's meta-keys resource `TM`: the
keys, the lock's half of the stored index's mirror, the token `pend`, and (S7f) the registration
of the backend's physical names (`applyRegd`), so that its commits find their mirror once the
backend is retired; (D22 receiver epochs, S8b, 2026-10-24) or their announcement (`applyFut`):
`applySnapshot`'s new backend's lock is made at its open, before its names are registered. -/
def batchLockInv (γ : ApplyNames) (TM : MetaCI → IProp GF) : IProp GF :=
  iprop(∃ mm : MetaCI, ghostVar γ.mt (1 : Qp).half mm.1 ∗ TM mm ∗ token γ.pend ∗ applyRegdF γ ∗
    (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ))

/-- The batch lock's stored term after a commit's `UnsafeSave` of `k` (`metaAfterSave`): the
term is the initial one, or the keys are written; a save of `k ≠ 0` writes them. -/
theorem termOk_after_save (γ : ApplyNames) (mm : MetaCI) (k t : w64) :
    (⌜mm.2 = γ.m0.2⌝ ∨ wrDone (GF := GF) γ) ⊢ (⌜k = W64 0⌝ ∨ wrDone γ) -∗
      (⌜(metaAfterSave mm k t).2 = γ.m0.2⌝ ∨ wrDone γ) := by
  iintro #Ht (%hk | #Hd)
  · unfold metaAfterSave; rw [if_pos hk]; iexact Ht
  · iright; iexact Hd

/-- The protocol's state out of the window: `ci` and the stored index, as an index (`ciEff`), at
least the stored index. -/
theorem consInvAt_mi (γ : ApplyNames) (s : ApplyState) (mi : w64)
    (Hmk : s.k ≠ W64 0 → uint.Z mi ≤ uint.Z s.k) (Hk0 : s.k = W64 0 → mi = γ.m0.1) :
    uint.Z mi ≤ uint.Z (ciEff γ s.k) := by
  unfold ciEff
  by_cases hk : s.k = W64 0
  · have := Hk0 hk; subst this; simp [hk]
  · simp only [hk, ↓reduceIte]; exact Hmk hk
/-- A registry index of the authority, the authority kept. -/
theorem reg_lookup (γr : GName) (l : List ApplyPhys) (i : Nat) (π : ApplyPhys) :
    monoListAuthOwn (GF := GF) γr 1 l ∗ monoListIdxOwn γr i π ⊢
      ⌜l[i]? = some π⌝ ∗ (monoListAuthOwn γr 1 l ∗ monoListIdxOwn γr i π) :=
  persistent_entails_right (by
    iintro ⟨Ha, Hi⟩
    iapply mono_list_auth_idx_lookup γr 1 l i π $$ Ha Hi)

/-- The consistent index out of the protocol (in or out of the window), and back. -/
theorem consCore_ci (γ : ApplyNames) (s : ApplyState) (mi : w64) (w : Bool) :
    (consInvAt (GF := GF) γ s mi w ∨ consFrozen γ s mi w) ⊢
      ciIdx γ.ci s.k ∗ (ciIdx γ.ci s.k -∗ (consInvAt γ s mi w ∨ consFrozen γ s mi w)) := by
  iintro (Hi | Hi)
  · iunfold consInvAt at Hi
    icases Hi with ⟨Hk, Hrest⟩
    iframe Hk
    iintro Hk
    ileft
    iunfold consInvAt
    iframe
  · iunfold consFrozen at Hi
    icases Hi with ⟨Hk, Hrest⟩
    iframe Hk
    iintro Hk
    iright
    iunfold consFrozen
    iframe

/-- `ciEff` past a larger index `i`: `i` itself (not 0). -/
theorem ciEff_le_of_lt (γ : ApplyNames) (k i : w64) (h : uint.Z (ciEff γ k) < uint.Z i) :
    uint.Z (ciEff γ k) ≤ uint.Z (ciEff γ i) := by
  have hi0 : i ≠ W64 0 := by
    intro h0; rw [h0] at h; have : (0 : Int) ≤ uint.Z (ciEff γ k) := by word
    simp at h
  unfold ciEff at h ⊢
  rw [if_neg hi0]
  omega

/-- Loading `ci` (0) as the stored index `γ.m0.1` leaves `ciEff`. -/
theorem ciEff_load_le (γ : ApplyNames) (k : w64) (hk : k = W64 0) :
    uint.Z (ciEff γ k) ≤ uint.Z (ciEff γ γ.m0.1) := by
  unfold ciEff
  rw [if_pos hk]
  split <;> exact Int.le_refl _

/-! ## The protocol's steps -/

/-- The post-lock hook's store `ci := i`, for the entry `i = p + 1` being applied, under the
batch lock (whose token `pend` it deposits in the invariant): the entry's writes are now in
flight. The update `SetConsistentIndex` takes. (d6 round (B) B2) The link's step takes a resource `R` and gives it back
(the server's: the apply thread's half of the lend flag, `lkStepR_srvLink_hook`). -/
theorem hook_set_auR (γ : ApplyNames) (s : ApplyState) (i : w64) (Φ : IProp GF)
    (hpend : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (R : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R ∗ consLk γ Lk { s with k := i, pending := true })) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ token γ.pend -∗ R -∗
      (applyThread γ { s with k := i, pending := true } -∗ R -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Htok HR HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hpend]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := i, pending := true } $$ Hst Hs with ⟨Hst, Hs⟩
  imod hL $$ [$HR $HL] with ⟨HR, HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Htok Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with k := i, pending := true }) mi w (ciEff_le_of_lt γ s.k i (by have := Hok.2; omega)) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe Hk Hs Hm Hw
    iunfold flightInv
    dsimp only
    iframe Htok
    unfold stOk ciEff at Hok
    ipureintro
    refine ⟨fun _ => ?_, fun h => ?_, Hw0, hi, ?_, hlt⟩
    · by_cases hk : s.k = W64 0
      · have := Hk0 hk; subst this; simp only [hk, ↓reduceIte] at Hok; omega
      · have := Hmk hk; simp only [hk, ↓reduceIte] at Hok; omega
    · exfalso; subst hi; rw [h] at hlt; simp at hlt
    · split at Hok <;> omega
  imodintro
  iapply HΦ $$ [Hcu Hst] HR
  iunfold applyThread
  iframe Hcu
  iexact Hst

/-- `hook_set_auR` with a link step that needs nothing. -/
theorem hook_set_au (γ : ApplyNames) (s : ApplyState) (i : w64) (Φ : IProp GF)
    (hpend : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) s { s with k := i, pending := true } := by exact lkStep_triv _ _ _ _) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ token γ.pend -∗
      (applyThread γ { s with k := i, pending := true } -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Htok HΦ
  iapply hook_set_auR γ s i Φ hpend hi hlt Lk iprop(True) (by
    iintro ⟨Ht, HL⟩
    imod hL $$ [$Ht $HL] with HL
    imodintro; iframe HL) $$ Hinv Hst Htok [] [HΦ]
  · itrivial
  iintro Hst -
  iapply HΦ $$ Hst

/-- Reading `ci` (the fast path of `ConsistentIndex`/`UnsafeConsistentIndex`): it is the
apply thread's `k`. -/
theorem ci_read_au (γ : ApplyNames) (s : ApplyState) (Ψ : w64 → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ (applyThread γ s -∗ Ψ s.k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hst HΨ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hrel Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s (s) mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    ipureintro
    exact ⟨Hmk, Hk0, Hw0⟩
  imodintro
  iapply HΨ
  iunfold applyThread
  iframe Hcu
  iexact Hst

/-- What `UnsafeReadConsistentIndex` returns for stored meta keys `m`. -/
def loadedMeta (m : MetaCI) : MetaCI := if m.1 = W64 0 then (W64 0, W64 0) else m

theorem loadedMeta_fst (m : MetaCI) : (loadedMeta m).1 = m.1 := by
  unfold loadedMeta; split <;> simp_all

/-- **The boot window's states** (2026-12-02): nothing in flight, and the consistent index unloaded
(`0`) or loaded with the meta keys the backend was opened with (`γ.m0.1`). `consInv_alloc`'s and
`ci_swap_au`'s states, the load's (`stLoaded`), a restart's `bootOkR` state `⟨γ.m0.1, γ.m0.1, 0, false⟩`
and `ci_reset_au`'s are in it; the apply thread's first step (`hook_set_au`, `ci_advance_au`) leaves
it. -/
def bootWinSt (γ : ApplyNames) (s : ApplyState) : Prop :=
  s.pending = false ∧ (s.k = W64 0 ∨ s.k = γ.m0.1)

/-- In the window the consistent index, as an index, is the stored one the backend was opened with. -/
theorem bootWinSt_ciEff {γ : ApplyNames} {s : ApplyState} (h : bootWinSt γ s) :
    ciEff γ s.k = γ.m0.1 := by
  unfold ciEff
  rcases h.2 with h0 | h1
  · rw [if_pos h0]
  · by_cases h0 : s.k = W64 0
    · rw [if_pos h0]
    · rw [if_neg h0]; exact h1

/-- A restart's loaded state (`bootOkR`'s `Hthr`) is in the window. -/
theorem bootWinSt_restart (γ : ApplyNames) :
    bootWinSt γ ⟨γ.m0.1, γ.m0.1, W64 0, false⟩ := ⟨rfl, Or.inr rfl⟩

/-- A state at `0` with nothing in flight (`consInv_alloc`'s, `ci_swap_au`'s, `ci_reset_au`'s) is in
the window. -/
theorem bootWinSt_zero (γ : ApplyNames) (p e : w64) :
    bootWinSt γ ⟨W64 0, p, e, false⟩ := ⟨rfl, Or.inl rfl⟩

/-- **The boot window's view** of the meta keys at the names `γ` (2026-12-02; the read view the
backend's `ReadTx` contract, `metaReadTx`, is stated at: `applyMetaAt`, `bootMetaAt`): the
invariant's halves of the protocol's state, at a window state, and of the current names, `γ.ph`
(lent by a reader at its linearization point: `read_boot_au`); the keys read are the ones the
backend was opened with. No `γ.wr` is read, so it survives any number of commits (until 2026-12-02
the view was `readView`, `γ.wr`'s whole `false`, gone at the first commit that stored the keys).
(I-L; D67 lead 6, ledger 2eac123972d, the backend-side `hkc` loan) It also lends the protocol's half of the
committed hook keys (`consInvAt`'s `hkcP`), holding `m`: a reader of the backend at these names borrows it at its
linearization point, where it agrees with the reader's quarter (`rtHeld_hkc`/`rtHeldBL_hkc`, through the tie
`γ.ph.hkc = γB.hkc`), and gives it back (`MetaViewBackend.lean`). -/
def bootView (γ : ApplyNames) (m : MetaCI) : IProp GF :=
  iprop((∃ s : ApplyState, ghostVar γ.st (1 : Qp).half s ∗ curOwn γ ∗ ⌜bootWinSt γ s ∧ m = γ.m0⌝) ∗
    ∃ d : GMap (GoString × GoString) GoString, ghostVar γ.ph.hkc (1 : Qp).half d ∗ ⌜hkMetaIs d m⌝ ∗
      hkcRt γ.ph d)

/-- In the window the stored index (`consInvAt`'s `mi`) is the opened one. (Moved here from `MetaSnapProto.lean`,
for `read_boot_au`.) -/
theorem mi_win {γ : ApplyNames} {s : ApplyState} {mi : w64}
    (Hmk : s.k ≠ W64 0 → uint.Z mi ≤ uint.Z s.k) (Hk0 : s.k = W64 0 → mi = γ.m0.1)
    (Hw0 : uint.Z γ.m0.1 ≤ uint.Z mi) (hs : bootWinSt γ s) : mi = γ.m0.1 := by
  by_cases hk : s.k = W64 0
  · exact Hk0 hk
  · rcases hs.2 with h | h
    · exact absurd h hk
    · have := Hmk hk; rw [h] at this; apply word.unsigned_inj; omega

/-- **One read of the boot view** by the holder of the apply thread's half at a window state `s`: it
reads `γ.m0`, whatever commits stored since the open (no `wr` is read). -/
theorem read_boot_au (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) (Ψ : MetaCI → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ (applyThread γ s -∗ Ψ γ.m0) -∗
      readAU (⊤ \ ↑applyN) (bootView γ) Ψ := by
  iintro #Hinv Hst HΨ
  unfold readAU
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hmi : mi = γ.m0.1 := mi_win Hmk Hk0 Hw0 hs
  -- the loan: the protocol's half of the committed hook keys, at the opened pair in the window
  iunfold hkcP at Hhc
  icases Hhc with ⟨%d, Hd, %Hok, #Hrr⟩
  rw [hmi] at Hok
  imodintro
  iexists γ.m0
  isplitl [Hs Hci Hd]
  · iunfold bootView
    isplitl [Hs Hci]
    · iexists s
      iframe Hs Hci
      ipureintro; exact ⟨hs, rfl⟩
    iexists d
    iframe Hd Hrr
    ipureintro; exact hkcOk_win Hok
  iintro Hv
  iunfold bootView at Hv
  icases Hv with ⟨⟨%s1, Hs, Hci, %Hs1⟩, %d', Hd', %Hm', #Hrr'⟩
  icombine Hst Hs gives %Heq'
  obtain ⟨_, rfl⟩ := Heq'
  -- the return
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hrel Hfzt Hd'] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hk Hs Hm Hw Hrel Hfzt
    isplitr; · ipureintro; exact Hmk
    isplitr; · ipureintro; exact Hk0
    isplitr; · ipureintro; exact Hw0
    isplitl [Hd']
    · iunfold hkcP
      iexists d'
      iframe Hd' Hrr'
      ipureintro
      rw [hmi]
      exact ⟨γ.m0, Hm', Int.le_refl _, Int.le_refl _, fun _ => rfl⟩
    ipureintro; exact Hwm
  imodintro
  iapply HΨ
  iunfold applyThread
  iframe Hcu
  iexact Hst

/-- **The two reads of `UnsafeReadConsistentIndex` at the boot view** (a window state; the slow path
of `ConsistentIndex`/`UnsafeConsistentIndex`): they return `loadedMeta γ.m0`, the pair the load
stores. -/
theorem read_ci_boot_au (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) (Ψ : MetaCI → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ (applyThread γ s -∗ Ψ (loadedMeta γ.m0)) -∗
      readCIAU (⊤ \ ↑applyN) (bootView γ) Ψ := by
  iintro #Hinv Hst HΨ
  unfold readCIAU
  iapply read_boot_au (Lk := Lk) γ s hs $$ Hinv Hst
  iintro Hst
  unfold loadedMeta
  by_cases h0 : γ.m0.1 = W64 0
  · simp only [h0, ↓reduceIte]
    iapply HΨ $$ Hst
  · simp only [h0, ↓reduceIte]
    iapply read_boot_au (Lk := Lk) γ s hs $$ Hinv Hst
    iintro Hst
    iapply HΨ $$ Hst

/-- The store that ends the slow path of `ConsistentIndex`/`UnsafeConsistentIndex`: `ci`
becomes the stored index `γ.m0.1` (still 0 if absent): `ciEff` unchanged. -/
theorem ci_load_store_au (γ : ApplyNames) (s : ApplyState) (hk : s.k = W64 0)
    (hp : s.pending = false) (Φ : IProp GF) (Lk : TLink GF := TLink.triv)
    (M : IProp GF := iprop(True)) (hM : lkMoveK γ Lk M := by exact lkMoveK_triv _) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ M -∗
      (applyThread γ { s with k := γ.m0.1 } -∗ M -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci γ.m0.1 ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Hbt HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hmi : mi = γ.m0.1 := Hk0 hk
  subst hmi
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := γ.m0.1 } $$ Hst Hs with ⟨Hst, Hs⟩
  icases hM _ γ.m0.1 $$ [$Hbt $HL] with ⟨Hbt, HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with k := γ.m0.1 }) γ.m0.1 w (ciEff_load_le γ s.k hk) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    unfold stOk ciEff at Hok ⊢
    simp only [hk, ↓reduceIte] at Hok
    refine ⟨fun _ => Int.le_refl _, fun _ => rfl, Int.le_refl _, ?_⟩
    split <;> simp_all
  imodintro
  iapply HΦ $$ [Hst Hcu] Hbt
  iunfold applyThread
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- **The consistent index reset to 0 in the boot window** (2026-12-02; for `recoverSnapshot`'s
same-backend `ci.SetBackend(be)`, its store of `ci = 0`, `consistentIndex.SetBackend.spec`'s update):
the apply thread at a window state `s` (`ci` 0 or the loaded `γ.m0.1`, nothing in flight) sets `ci`
to 0 at the same backend's names; `ciEff` stays `γ.m0.1`, and the stored index is `γ.m0.1` (the
commits since the load stored it, and no commit stores below the initial index). -/
theorem ci_reset_au (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) (Φ : IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ bootTok γ -∗
      (applyThread γ { s with k := W64 0 } -∗ bootTok γ -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Hbt HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hp : s.pending = false := hs.1
  have hmi : mi = γ.m0.1 := by
    by_cases h0 : s.k = W64 0
    · exact Hk0 h0
    · have h1 : s.k = γ.m0.1 := hs.2.resolve_left h0
      have := Hmk h0
      rw [h1] at this
      exact uint_Z_inj.mp (by omega)
  subst hmi
  have hce : ciEff γ s.k = γ.m0.1 := bootWinSt_ciEff hs
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := W64 0 } $$ Hst Hs with ⟨Hst, Hs⟩
  icases consLk_move γ Lk s { s with k := W64 0 } rfl $$ [$Hbt $HL] with ⟨Hbt, HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with k := W64 0 }) γ.m0.1 w
      (by rw [hce]; unfold ciEff; simp) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    unfold stOk at Hok ⊢
    rw [hce] at Hok
    refine ⟨fun h => absurd rfl h, fun _ => rfl, Int.le_refl _, ?_⟩
    unfold ciEff
    simpa using Hok
  imodintro
  iapply HΦ $$ [Hst Hcu] Hbt
  iunfold applyThread
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- An entry's writes, under the batch lock, after the post-lock hook: the entry `k` is
processed and is the last with writes in the buffer; the lock's token comes back. -/
theorem writes_doneR (γ : ApplyNames) (s : ApplyState) (hp : s.pending = true)
    (Lk : TLink GF) (R R' : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R' ∗ consLk γ Lk { k := s.k, p := s.k, eff := s.k, pending := false })) :
    inv applyN (consInv γ Rw Lk) ⊢ □ Rw.IR s.k s.k -∗ R -∗ applyThread γ s ={⊤}=∗
      applyThread γ { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ R' := by
  iintro #Hinv #Hir' HR Hst
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with ⟨Htok, %Hkp, %Hep, %Hlt⟩
  imod ghostVar_update_halves { k := s.k, p := s.k, eff := s.k, pending := false } $$ Hst Hs
    with ⟨Hst, Hs⟩
  imod hL $$ [$HR $HL] with ⟨HR', HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ k := s.k, p := s.k, eff := s.k, pending := false }) mi w (Int.le_refl _) s.k s.k ⟨rfl, rfl⟩
    iframe Hci Hr Hir'
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    have hk0 : s.k ≠ W64 0 := by intro h; rw [h] at Hlt; simp at Hlt
    refine ⟨Hmk, Hk0, Hw0, ?_⟩
    unfold stOk ciEff
    simp only [hk0, ↓reduceIte]
    omega
  imodintro
  iframe Htok HR'
  iunfold applyThread
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- The next entry to process, processed with no writes (the applier's outcome without the
batch lock, or code that applies nothing): it is processed. Sound only where no write has
happened, which is what the callers' contracts and code establish. With a caller's resource `R` for the
link's step (d6 §13.5's Q3, option (a), 2026-12-06: the server re-links its mirror to the committed prefix
ending at `i`, `lkStep_srvLink_skipId`, with `R` the skipped entry's "KV step is the identity" fact; `True`
at the trivial link). -/
theorem skip_doneR (γ : ApplyNames) (s : ApplyState) (i : w64) (hp : s.pending = false)
    (_hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (Lk : TLink GF)
    (R : IProp GF) (hL : lkStep γ Lk R s { s with p := i }) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (□ Rw.IR s.eff s.p -∗ □ Rw.IR s.eff i) -∗ R -∗
      applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } := by
  iintro #Hinv Hrow HR Hst
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  ihave #Hir' := Hrow $$ Hir
  icases Hrel with %Hok
  imod ghostVar_update_halves { s with p := i } $$ Hst Hs with ⟨Hst, Hs⟩
  imod hL $$ [$HR $HL] with HL
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with p := i }) mi w (Int.le_refl _) s.eff i ⟨rfl, rfl⟩
    iframe Hci Hr Hir'
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    refine ⟨Hmk, Hk0, Hw0, ?_⟩
    unfold stOk at Hok ⊢
    dsimp only
    omega
  imodintro
  iunfold applyThread
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- `ci := i` outside the batch lock, for a processed entry `i` above `ci` (the deferred
update of `applyEntryNormal`, after an entry with no writes). -/
theorem ci_advance_au (γ : ApplyNames) (s : ApplyState) (i : w64) (hp : s.pending = false)
    (hle : uint.Z i ≤ uint.Z s.p) (hlt : uint.Z (ciEff γ s.k) < uint.Z i) (Φ : IProp GF)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) s { s with k := i } := by exact lkStep_triv _ _ _ _) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ (applyThread γ { s with k := i } -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := i } $$ Hst Hs with ⟨Hst, Hs⟩
  have hmi : uint.Z mi ≤ uint.Z (ciEff γ s.k) := by
    unfold ciEff
    by_cases hk : s.k = W64 0
    · have := Hk0 hk; subst this; simp [hk]
    · have := Hmk hk; simp only [hk, ↓reduceIte]; exact this
  have hi0 : i ≠ W64 0 := by intro h; rw [h] at hlt; simp at hlt
  ihave Ht0 : (iprop(True) : IProp GF) $$ []
  · itrivial
  imod hL $$ [$Ht0 $HL] with HL
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with k := i }) mi w (ciEff_le_of_lt γ s.k i hlt) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    refine ⟨fun _ => by omega, fun h => absurd h hi0, Hw0, ?_⟩
    unfold stOk at Hok ⊢
    unfold ciEff
    simp only [hi0, ↓reduceIte]
    omega
  imodintro
  iapply HΦ
  iunfold applyThread
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- What a commit persists is consistent: no entry above the saved index `m` has writes in
the buffer, and every entry at or below it has been processed. -/
def commitOk (s : ApplyState) (m : w64) : Prop :=
  uint.Z s.eff ≤ uint.Z m ∧ uint.Z m ≤ uint.Z s.p

/-- A commit's `UnsafeSave`, holding the batch lock of the backend of the names `γ` (its token, its
half of the stored index's mirror `mm.1`, its registration `applyRegd`): it reads `ci = k`, which
is not below the stored index, and stores `k` if it is not 0; the mirror follows. If `γ`'s backend
is the current one, what the commit persists is consistent (`commitOk` of the protocol's state);
if it is a retired one (D22 receiver epochs, S7f, 2026-10-23: an old backend's `Close`, which
commits through the server's hooks, one hooks object for every backend), its mirror's other half is
the invariant's `retiredInv`, at most `ciEff`, and the protocol's state is not its concern
(`commitOk` of a state made of the stored index). -/
theorem commit_save_auR (γ : ApplyNames) (mm : MetaCI) (Ψ : w64 → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗ applyRegd γ -∗
      (∀ (k : w64) (s : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hml Htok #Hreg HΨ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  by_cases hπ : π = γ.ph
  rotate_left
  · -- retired (S7f): the mirror's other half is the registry's entry of `γ.ph`
    iunfold consRest at Hr
    icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
    iunfold applyRegd at Hreg
    icases Hreg with ⟨%i, #Hidx⟩
    icases reg_lookup γ.reg (l ++ [π]) i γ.ph $$ [$Ha $Hidx] with ⟨%Hli, Ha, -⟩
    have hmem : γ.ph ∈ l := by
      have h1 := List.mem_of_getElem? Hli
      rw [List.mem_append, List.mem_singleton] at h1
      exact h1.resolve_right (fun h => hπ h.symm)
    iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc hmem) $$ Hret with ⟨⟨%mr, Hmr, %Hmr2, #Hwd, Hhkr⟩, Hret⟩
    obtain ⟨Hmr, Hm0r⟩ := Hmr2
    icombine Hml Hmr gives %Heq
    obtain ⟨_, hmr⟩ := Heq
    subst hmr
    icases consCore_ci (γ.withPh π) s mi w $$ Hi with ⟨Hk, Hi⟩
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists s.k
    iframe Hk
    iintro Hk
    imod Hmask with -
    imod ghostVar_update_halves (if s.k = W64 0 then mm.1 else s.k) $$ Hml Hmr with ⟨Hml, Hmr⟩
    ihave Hi := Hi $$ Hk
    have hbound : uint.Z (if s.k = W64 0 then mm.1 else s.k) ≤
        uint.Z (ciEff (γ.withPh π) s.k) := by
      by_cases hk : s.k = W64 0
      · rw [if_pos hk]; exact Hmr
      · rw [if_neg hk]; unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    imod Hclose $$ [HL Hci Hi Ha Hret Hmr Hfut Hbr Hhkr] with -
    · inext
      iunfold consInv
      iexists π, l, s, mi, w
      iframe Hci Hi Hir HL
      iunfold consRest
      iframe Ha Hfut Hbr
      iunfold retiredInv
      iapply Hret
      iexists (if s.k = W64 0 then mm.1 else s.k)
      iframe Hmr Hwd Hhkr
      ipureintro
      refine ⟨hbound, ?_⟩
      by_cases hk : s.k = W64 0
      · rw [if_pos hk]; exact Hm0r
      · rw [if_neg hk]; unfold ciEff at Hmr; rw [if_neg hk] at Hmr; omega
    imodintro
    have hmono : s.k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z s.k := fun hk => by
      unfold ciEff at Hmr; rw [if_neg hk] at Hmr; exact Hmr
    have hsave : commitOk ⟨W64 0, (if s.k = W64 0 then mm.1 else s.k),
        (if s.k = W64 0 then mm.1 else s.k), false⟩ (if s.k = W64 0 then mm.1 else s.k) :=
      ⟨Int.le_refl _, Int.le_refl _⟩
    ihave #Hrow : iprop(□ Rw.IR (if s.k = W64 0 then mm.1 else s.k) (if s.k = W64 0 then mm.1 else s.k) ∨
        ⌜W64 0 = W64 0 ∧ (if s.k = W64 0 then mm.1 else s.k) = (if s.k = W64 0 then mm.1 else s.k)⌝) $$ []
    · iright; ipureintro; exact ⟨rfl, rfl⟩
    iapply HΨ $$ %s.k %_ %hmono %hsave Hml Htok Hrow []
    iright
    iunfold wrDone
    iexact Hwd
  subst hπ
  icases consParts_ph γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · -- frozen (the stored-index window): `ci` is the stored index, which the commit stores again
    iunfold consFrozen at Hfz
    icases Hfz with ⟨Hk, Hs, Hsq, Hm, Hw, %Hf, Hhc, %Hwm⟩
    obtain ⟨hmi, hw1, hw2, hps, Hok⟩ := Hf
    icombine Hml Hm gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    ihave Hwd : (⌜s.k = W64 0⌝ ∨ wrDone γ) ∗ wrOwn γ w $$ [Hw]
    · cases w
      · iframe Hw; ileft; ipureintro; exact hw2 rfl
      · rw [wrOwn_true]
        icases Hw with #Hw
        iframe Hw
    icases Hwd with ⟨#Hwd, Hw⟩
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists s.k
    iframe Hk
    iintro Hk
    imod Hmask with -
    imod Hclose $$ [HL Hci Hr Hk Hs Hsq Hm Hw Hhc] with -
    · inext
      iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
      iunfold curOwn
      iframe Hci Hr Hir HL
      iright
      iunfold consFrozen
      iframe Hk Hm Hw Hhc
      isplitl [Hs]
      · iexact Hs
      isplitl [Hsq]
      · iexact Hsq
      ipureintro
      exact ⟨⟨hmi, hw1, hw2, hps, Hok⟩, Hwm⟩
    imodintro
    have hif : (if s.k = W64 0 then mm.1 else s.k) = ciEff γ s.k := by
      by_cases hk : s.k = W64 0
      · rw [if_pos hk, hmm, hmi]
      · rw [if_neg hk]; unfold ciEff; rw [if_neg hk]
    have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
      rw [hif]; exact Hok
    have hmono : s.k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z s.k := fun hk => by
      rw [hmm, hmi]; unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    ihave Hml : ghostVar γ.mt (1 : Qp).half (if s.k = W64 0 then mm.1 else s.k) $$ [Hml]
    · rw [hif, ← hmi, ← hmm]
      iexact Hml
    ihave #Hrow : iprop(□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) $$ []
    · ileft; iexact Hir
    iapply HΨ $$ %s.k %s %hmono %hsave Hml Htok Hrow []
    iexact Hwd
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hml Hm gives %Heq
  obtain ⟨_, hmi⟩ := Heq
  subst hmi
  -- the commit holds `pend`, so no entry's writes are in flight
  iunfold flightInv at Hrel
  cases hps : s.pending
  case true =>
    icases Hrel with ⟨Htok', -⟩
    iexfalso
    iapply token_exclusive $$ Htok Htok'
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves (if s.k = W64 0 then mm.1 else s.k) $$ Hml Hm with ⟨Hml, Hm⟩
  imod wrOwn_or γ w (decide (s.k ≠ W64 0)) $$ Hw with ⟨Hw, #Hwd⟩
  have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
    unfold commitOk
    unfold stOk ciEff at Hok
    by_cases hk : s.k = W64 0
    · have := Hk0 hk; simp only [hk, ↓reduceIte] at Hok ⊢; rw [this]; exact Hok
    · simp only [hk, ↓reduceIte] at Hok ⊢; exact Hok
  -- (D67 step 2) the protocol's half's fact follows the mirror up; a written index is not 0
  have hle' : uint.Z mm.1 ≤ uint.Z (if s.k = W64 0 then mm.1 else s.k) := by
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]; exact Int.le_refl _
    · rw [if_neg hk]; exact Hmk hk
  ihave Hhc := hkcP_mono γ.ph _ _ hle' $$ Hhc
  have hwm' : (w || decide (s.k ≠ W64 0)) = true → (if s.k = W64 0 then mm.1 else s.k) ≠ W64 0 := by
    intro hw
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]
      have hw1 : w = true := by simpa [hk] using hw
      exact Hwm hw1
    · rw [if_neg hk]; exact hk
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s (if s.k = W64 0 then mm.1 else s.k) (w || decide (s.k ≠ W64 0))
      (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iunfold curOwn
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hfzt Hhc
    iframe
    iunfold flightInv
    rw [hps]
    ipureintro
    refine ⟨fun hk => ?_, fun hk => ?_, ?_, Hok, hwm'⟩
    · rw [ite_eq_right (fun h => absurd h hk)]; exact Int.le_refl _
    · rw [ite_eq_left hk]; exact Hk0 hk
    · by_cases hk : s.k = W64 0
      · rw [ite_eq_left hk]; exact Hw0
      · rw [ite_eq_right (fun h => absurd h hk)]; have := Hmk hk; omega
  imodintro
  ihave #Hrow : iprop(□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) $$ []
  · ileft; iexact Hir
  iapply HΨ $$ %s.k %s %Hmk %hsave Hml Htok Hrow []
  icases Hwd with (%hd | #Hd)
  · ileft; ipureintro; simpa using hd
  · iright; iexact Hd

/-- `commit_save_auR` forgetting the image row (generic over the row since T10 session 10). -/
theorem commit_save_au (γ : ApplyNames) (mm : MetaCI) (Ψ : w64 → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗
      applyRegd γ -∗
      (∀ (k : w64) (s : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hml Htok #Hreg HΨ
  iapply commit_save_auR (Lk := Lk) (Rw := Rw) γ mm Ψ $$ Hinv Hml Htok Hreg
  iintro %k %s %h1 %h2 Hm Ht - Hw
  iapply HΨ $$ %k %s %h1 %h2 Hm Ht Hw

/-- What the apply thread holds in the stored-index window opened at its state `s` (D22 the
stored-index window, 2026-10-23): a quarter of its state, a quarter of the stored index's mirror
(at `ciEff γ s.k`) and the window's token. -/
def freezeY (γ : ApplyNames) (s : ApplyState) : IProp GF :=
  iprop(ghostVar γ.st (1 : Qp).half.half s ∗ ghostVar γ.mt (1 : Qp).half.half (ciEff γ s.k) ∗
    token γ.fz ∗
    curOwn γ)

/-- Split-share stored-index window resource (`freezeY` at arbitrary fraction `q` of `γ.cur`). -/
def freezeYQ (γ : ApplyNames) (q : Qp) (s : ApplyState) : IProp GF :=
  iprop(ghostVar γ.st (1 : Qp).half.half s ∗ ghostVar γ.mt (1 : Qp).half.half (ciEff γ s.k) ∗
    token γ.fz ∗
    ghostVar γ.cur q γ.ph)

theorem freezeYQ_half (γ : ApplyNames) (s : ApplyState) :
    freezeY (GF := GF) γ s ⊣⊢ freezeYQ γ (1 : Qp).half s :=
  .rfl

/-- Optional split-share stored-index window resource: `none` reduces definitionally to `freezeY`. -/
abbrev freezeYOpt (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) : IProp GF :=
  match qo with
  | none => freezeY γ s
  | some q => freezeYQ γ q s

theorem freezeYOpt_eq_Q (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) :
    freezeYOpt (GF := GF) γ qo s = freezeYQ γ (qo.getD (1 : Qp).half) s := by
  cases qo <;> rfl

/-- **The stored-index window opened at arbitrary fraction `q` of `γ.cur`** (`commit_freeze_au` over
`applyThreadQ` / `freezeYQ`, using read-only `consInv_openQ`). -/
theorem commit_freeze_auQ (γ : ApplyNames) (q : Qp) (mm : MetaCI) (s : ApplyState) (Ψ : w64 → IProp GF)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗
      applyThreadQ γ q s -∗
      (∀ (k : w64) (s' : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s' (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗ freezeYQ γ q s -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hml Htok Hst HΨ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  icombine Hml Hm gives %Heq
  obtain ⟨_, hmi⟩ := Heq
  subst hmi
  iunfold flightInv at Hrel
  rw [hps]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  have hif : (if s.k = W64 0 then mm.1 else s.k) = ciEff γ s.k := by
    unfold ciEff
    by_cases hk : s.k = W64 0
    · rw [if_pos hk, if_pos hk]; exact Hk0 hk
    · rw [if_neg hk, if_neg hk]
  have hlow : uint.Z γ.m0.1 ≤ uint.Z (ciEff γ s.k) := by
    rw [← hif]
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]; exact Hw0
    · rw [if_neg hk]; have := Hmk hk; omega
  have hw' : (w || decide (s.k ≠ W64 0)) = false → s.k = W64 0 := by
    by_cases hk : s.k = W64 0
    · exact fun _ => hk
    · have hd : decide (s.k ≠ W64 0) = true := decide_eq_true hk
      rw [hd, Bool.or_true]; exact fun h => Bool.noConfusion h
  have hle' : uint.Z mm.1 ≤ uint.Z (ciEff γ s.k) := by
    rw [← hif]
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]; exact Int.le_refl _
    · rw [if_neg hk]; exact Hmk hk
  ihave Hhc := hkcP_mono γ.ph _ _ hle' $$ Hhc
  have hwm' : (w || decide (s.k ≠ W64 0)) = true → ciEff γ s.k ≠ W64 0 := by
    intro hw
    rw [← hif]
    by_cases hk : s.k = W64 0
    · rw [if_pos hk]
      have hw1 : w = true := by simpa [hk] using hw
      exact Hwm hw1
    · rw [if_neg hk]; exact hk
  imod ghostVar_update_halves (ciEff γ s.k) $$ Hml Hm with ⟨Hml, Hm⟩
  imod wrOwn_or γ w (decide (s.k ≠ W64 0)) $$ Hw with ⟨Hw, Hwd⟩
  icases (ghostVar_split_half γ.mt (1 : Qp).half (ciEff γ s.k)).1 $$ Hm with ⟨Hm, Hmq⟩
  icases (ghostVar_split_half γ.st (1 : Qp).half s).1 $$ Hst with ⟨Hsq, Hsq'⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hsq Hm Hw Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s (ciEff γ s.k) (w || decide (s.k ≠ W64 0)) (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    iright
    iunfold consFrozen
    iframe Hk Hm Hw Hhc
    isplitl [Hs]
    · iexact Hs
    isplitl [Hsq]
    · iexact Hsq
    ipureintro
    exact ⟨⟨rfl, hlow, hw', hps, Hok⟩, hwm'⟩
  imodintro
  have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
    rw [hif]
    exact Hok
  ihave Hml : ghostVar γ.mt (1 : Qp).half (if s.k = W64 0 then mm.1 else s.k) $$ [Hml]
  · rw [hif]
    iexact Hml
  iapply HΨ $$ %s.k %s %(Hmk) %hsave Hml Htok [Hwd] [Hsq' Hmq Hfzt Hcu]
  · icases Hwd with (%hd | #Hd)
    · ileft; ipureintro; simpa using hd
    · iright; iexact Hd
  unfold freezeYQ
  iframe

theorem commit_freeze_auOpt (γ : ApplyNames) (qo : Option Qp) (mm : MetaCI) (s : ApplyState) (Ψ : w64 → IProp GF)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗
      applyThreadOpt γ qo s -∗
      (∀ (k : w64) (s' : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s' (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗ freezeYOpt γ qo s -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  rw [applyThreadOpt_eq_Q, freezeYOpt_eq_Q]
  exact commit_freeze_auQ (Rw := Rw) γ (qo.getD (1 : Qp).half) mm s Ψ hps Lk

/-- **The stored-index window opened** (D22 the stored-index window, 2026-10-23; `notes/decisions.md`,
"D22 the stored-index window carried out"): a commit's `UnsafeSave` as in `commit_save_au`, at the
request of the apply thread at `s` (`ci = s.k`; nothing in flight), which gives its state:
the commit stores `s.k` (nothing with `ci` 0, 2026-11-02) and the protocol is frozen
(`consFrozen`); the apply thread gets `freezeY γ s`. -/
theorem commit_freeze_au (γ : ApplyNames) (mm : MetaCI) (s : ApplyState) (Ψ : w64 → IProp GF)
    (hps : s.pending = false) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗
      applyThread γ s -∗
      (∀ (k : w64) (s' : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s' (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗ freezeY γ s -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) :=
  commit_freeze_auOpt (Rw := Rw) γ none mm s Ψ hps Lk

/-- **The stored-index window closed at arbitrary fraction `q` of `γ.cur`** (`unfreeze` over `freezeYQ` / `applyThreadQ`). -/
theorem unfreezeQ (γ : ApplyNames) (q : Qp) (s : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ freezeYQ γ q s ={⊤}=∗ applyThreadQ γ q s := by
  iintro #Hinv HY
  iunfold freezeYQ at HY
  icases HY with ⟨Hsq, Hmq, Htok, Hcu⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  · iunfold consInvAt at Hi
    icases Hi with ⟨-, -, -, -, -, -, -, -, Hfzt, -, -⟩
    iexfalso
    iapply token_exclusive $$ Htok Hfzt
  iunfold consFrozen at Hfz
  icases Hfz with ⟨Hk, Hs, Hsq0, Hm, Hw, %Hf, Hhc, %Hwm⟩
  obtain ⟨hmi, hw1, -, hps, Hok⟩ := Hf
  icombine Hsq Hsq0 gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  subst hmi
  ihave Hst := (ghostVar_split_half γ.st (1 : Qp).half s).2 $$ [$Hsq $Hsq0]
  ihave Hmh := (ghostVar_split_half γ.mt (1 : Qp).half (ciEff γ s.k)).2 $$ [$Hmq $Hm]
  imod Hclose $$ [HL Hci Hr Hk Hs Hmh Htok Hw Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s (ciEff γ s.k) w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe
    iunfold flightInv
    rw [hps]
    ipureintro
    refine ⟨fun hk => ?_, fun h => ?_, hw1, Hok, Hwm⟩
    · unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    · unfold ciEff; rw [if_pos h]
  imodintro
  iunfold applyThreadQ
  iframe Hcu
  iexact Hst

theorem unfreezeOpt (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ freezeYOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo s := by
  rw [freezeYOpt_eq_Q, applyThreadOpt_eq_Q]
  exact unfreezeQ (Rw := Rw) γ (qo.getD (1 : Qp).half) s Lk

/-- **The stored-index window closed** (D22 the stored-index window, 2026-10-23): the holder's
`freezeY γ s` gives the apply thread its state `s` back, the protocol out of the window. -/
theorem unfreeze (γ : ApplyNames) (s : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ freezeY γ s ={⊤}=∗ applyThread γ s :=
  unfreezeOpt (Rw := Rw) γ none s Lk

/-! ## The backend's swap (D22 receiver epochs, S7f; the future status, S8b) -/

/-- A list index of an authority, the authority kept. -/
theorem fut_lookup (γr : GName) (l : List (ApplyPhys × GName)) (i : Nat) (e : ApplyPhys × GName) :
    monoListAuthOwn (GF := GF) γr 1 l ∗ monoListIdxOwn γr i e ⊢
      ⌜l[i]? = some e⌝ ∗ (monoListAuthOwn γr 1 l ∗ monoListIdxOwn γr i e) :=
  persistent_entails_right (by
    iintro ⟨Ha, Hi⟩
    iapply mono_list_auth_idx_lookup γr 1 l i e $$ Ha Hi)

/-- A member of the registry's authority is registered (its index, persistent). -/
theorem regd_of_mem (γr : GName) (L : List ApplyPhys) (π : ApplyPhys) (h : π ∈ L) :
    monoListAuthOwn (GF := GF) γr 1 L ⊢ monoListAuthOwn γr 1 L ∗ ∃ i : Nat, monoListIdxOwn γr i π := by
  iintro Ha
  ihave #Hlb := monoListLbOwn_get γr 1 L $$ Ha
  iframe Ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  iexists i
  iunfold monoListIdxOwn
  iexists L
  iframe Hlb
  ipureintro
  exact List.getElem?_eq_getElem hi

/-- **The apply thread's names are registered** at arbitrary fraction `q` of `γ.cur` (`applyThreadQ`). -/
theorem applyRegd_of_threadQ (γ : ApplyNames) (q : Qp) (s : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q s ∗ applyRegd γ := by
  iintro #Hinv Hst
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  icases regd_of_mem γ.reg (l ++ [γ.ph]) γ.ph (by simp) $$ Ha with ⟨Ha, %i, #Hidx⟩
  imod Hclose $$ [HL Hci Hi Ha Hret Hfut Hbr] with -
  · inext
    iunfold consInv
    iexists γ.ph, l, s0, mi, w
    iunfold curOwn at Hci
    iframe Hci Hi Hir HL
    iunfold consRest
    iframe Ha Hret Hfut Hbr
  imodintro
  iunfold applyThreadQ
  iframe Hst Hcu
  iunfold applyRegd
  iexists i
  iexact Hidx

theorem applyRegd_of_threadOpt (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo s ∗ applyRegd γ := by
  rw [applyThreadOpt_eq_Q]
  exact applyRegd_of_threadQ (Rw := Rw) γ (qo.getD (1 : Qp).half) s Lk

/-- **The apply thread's names are registered** (persistent; D22 receiver epochs, S8b, 2026-10-24):
its part of the current names says they are the invariant's current ones, the registry's last. -/
theorem applyRegd_of_thread (γ : ApplyNames) (s : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThread γ s ={⊤}=∗ applyThread γ s ∗ applyRegd γ :=
  applyRegd_of_threadOpt (Rw := Rw) γ none s Lk

/-- **A future backend's hook resolved** (D22 receiver epochs, S8b, 2026-10-24): in a hook of the
backend `γB` (its batch lock held in state `st`, its commit paid, `payIn`), whose names `γ.ph` were
announced (`applyFut`) and carry `γB`'s write-back and open names: either they have been
registered since (the swap ran: `applyRegd`, from the registry's authority), or they are still
future, and then the deposited payment rights refute the commit (`backend.hook_bFresh_false`). -/
theorem fut_resolve [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (b : Loc)
    (st : backend.BSess) (stop : Bool) (m u : Nat) (hwb : γB.wb = γ.ph.bwb)
    (hopn : γB.opn = γ.ph.bopn) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyFut γ -∗ backend.batchLocked γB P b st -∗
      backend.payIn γB st stop m u -∗
      |={⊤}=> applyRegd γ ∗ backend.batchLocked γB P b st ∗ backend.payIn γB st stop m u := by
  iintro #Hinv #Hfut Hl Hpay
  iunfold applyFut at Hfut
  icases Hfut with ⟨%j, %γc, #Hidx⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold futInv at Hfut
  icases Hfut with ⟨%M, HaM, HM⟩
  icases fut_lookup γ.fut M j (γ.ph, γc) $$ [$HaM $Hidx] with ⟨%HMj, HaM, -⟩
  icases (BigSepL.bigSepL_lookup_acc HMj).1 $$ HM with ⟨He, HMb⟩
  icases He with (⟨%Hmem, Htc⟩ | Hst)
  · icases regd_of_mem γ.reg (l ++ [π]) γ.ph Hmem $$ Ha with ⟨Ha, %i, #Hreg⟩
    ihave HM := HMb $$ %(γ.ph, γc) [Htc]
    · ileft; iframe Htc; ipureintro; exact Hmem
    imod Hclose $$ [HL Hci Hi Ha Hret HaM HM Hbr] with -
    · inext
      iunfold consInv
      iexists π, l, s, mi, w
      iframe Hci Hi Hir HL
      iunfold consRest
      iframe Ha Hret Hbr
      iunfold futInv
      iexists M
      iframe HaM
      rw [futList_set_self HMj]
      iexact HM
    imodintro
    iframe Hl Hpay
    iunfold applyRegd
    iexists i
    iexact Hreg
  · iunfold futStash at Hst
    icases Hst with ⟨⟨Htoks, Hop⟩, -⟩
    iexfalso
    rw [← hwb, ← hopn]
    iapply backend.hook_fresh_false γB P b st stop m u $$ [$Hl $Hpay $Htoks $Hop]

/-- **A backend announced** (D22 receiver epochs, S8b, 2026-10-24), in the open's batch-lock step
(`backend.New`'s, `OpenSnapshotBackend`'s `openPre`): the new backend's physical names `π` (fresh
batch-lock token, one half of its fresh mirror at the meta keys `mm` the backend holds, `TM mm`)
and its fresh payment rights (`bFresh` of a backend with `π`'s write-back and open names), which
join the announced list with a fresh claim token: the new backend's lock resource
`batchLockInv (γ.withPh π) TM` (its names announced, `applyFut`) and the claim (its token and its
entry's index), which `ci_swap_au` takes when it registers the names. -/
theorem ci_announce (γ : ApplyNames) (π : ApplyPhys) (γB : backend.BNames) (TM : MetaCI → IProp GF)
    (mm : MetaCI) (hwb : γB.wb = π.bwb) (hopn : γB.opn = π.bopn) (htm : mm.2 = π.m0.2)
    (hrs : π.rs = γ.ci.rs) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ backend.bFresh γB -∗ token π.pend -∗
      ghostVar π.mt (1 : Qp).half mm.1 -∗ TM mm -∗
      -- (I-L; D67 step 2) the protocol's half of the new backend's committed hook keys, at its opened index
      hkcP π π.m0.1 -∗
      |={⊤}=> batchLockInv (γ.withPh π) TM ∗ ghostVar γB.cls 1 () ∗
        ∃ (j : Nat) (γc : GName), token γc ∗ monoListIdxOwn γ.fut j (π, γc) := by
  iintro #Hinv Hfr Hpend Hmt HTM Hhc
  iunfold backend.bFresh at Hfr
  iunfold backend.bOpen at Hfr
  icases Hfr with ⟨Htoks, Hop, Hcls⟩
  ihave Hfr : iprop(futStash (GF := GF) π ∗ hkcP π π.m0.1) $$ [Htoks Hop Hhc]
  · iunfold futStash; rw [← hwb, ← hopn]; iframe Htoks Hop Hhc
  imod token_alloc with ⟨%γc, Htc⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π0, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold futInv at Hfut
  icases Hfut with ⟨%M, HaM, HM⟩
  imod monoListAuthOwn_update_app [(π, γc)] $$ HaM with ⟨HaM, #Hlb⟩
  ihave #Hidx := monoListIdxOwn_get M.length (π, γc) (by simp) $$ Hlb
  imod Hclose $$ [HL Hci Hi Ha Hret HaM HM Hfr Hbr] with -
  · inext
    iunfold consInv
    iexists π0, l, s, mi, w
    iframe Hci Hi Hir HL
    iunfold consRest
    iframe Ha Hret Hbr
    iunfold futInv
    iexists M ++ [(π, γc)]
    iframe HaM
    iapply BigSepL.bigSepL_snoc.2
    iframe HM
    iright
    iexact Hfr
  imodintro
  iframe Hcls
  isplitl [Hpend Hmt HTM]
  · iunfold batchLockInv
    iexists mm
    iframe Hmt HTM Hpend
    isplit
    · iunfold applyRegdF
      isplitl
      · iright
        iunfold applyFut
        iexists M.length, γc
        iexact Hidx
      ipureintro; exact hrs
    ileft
    ipureintro; exact htm
  iexists M.length, γc
  iframe Htc Hidx

/-- (S4-A) The registry stays sorted when an entry not below its last is appended. -/
theorem regSorted_snoc {L : List ApplyPhys} {a b : ApplyPhys} (h : regSorted (L ++ [a]))
    (hab : uint.Z a.m0.1 ≤ uint.Z b.m0.1) : regSorted ((L ++ [a]) ++ [b]) := by
  unfold regSorted at h ⊢
  refine List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  rw [List.mem_singleton] at hy
  subst hy
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · have := (List.pairwise_append.1 h).2.2 x hx a (List.mem_singleton_self a)
    omega
  · exact hab

/-- (S4-A) The ended boot flag refutes the booting thread's token. -/
theorem bootTok_ended_false (γ : ApplyNames) :
    bootTok (GF := GF) γ ∗ dghostVar γ.bt DFrac.discard true ⊢ False := by
  unfold bootTok
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γ.bt false _ true _ $$ H1 H2 with %H
  exact absurd H (by decide)

/-- (S4-A) The ended boot flag refutes the invariant's half at `false`. -/
theorem bootHalf_ended_false (γ : ApplyNames) :
    dghostVar (GF := GF) γ.bt (DFrac.own (1 : Qp).half) false ∗ bootEnded γ ⊢ False := by
  unfold bootEnded
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γ.bt false _ true _ $$ H1 H2 with %H
  exact absurd H (by decide)

/-- **The backend's swap** (D22 receiver epochs, S7f, 2026-10-23; restated for the future status in
S8b, 2026-10-24; `notes/decisions.md`, "D22 receiver epochs, S7f carried out" and "S8 carried
out"), at the linearization point of `ci.SetBackend(newbe)` in `applySnapshot` (its store of
`ci = 0`: `consistentIndex.SetBackend.spec`'s update): the apply thread, at `s` out of the window,
moves the protocol to the announced backend's physical names `π'` (their claim, `ci_announce`'s;
the invariant's half of its mirror at the meta keys it was opened with `π'.m0`, its read view's
`π'.wr`, whole, unwritten), at the state `s'` (`ci = 0`, nothing in flight, `stOk`); the old
backend's names are retired: their mirror's invariant half joins `retiredInv`, at most the new
`ciEff` (`π'.m0.1`, which must not be below the old one: `hle`), so the old backend's commits (its
`Close`) still go through `commit_save_au`. The new names are registered (the claim's entry turns
registered, its token deposited) and the apply thread gets its state at them, their registration
and the new backend's payment rights back (`futStash`).
(bootstrap restart S4-A, 2026-12-02) Two kinds, by `bt`: out of the boot (`bt = false`: the boot
ended, `bootEnded`; `applySnapshot`'s), or in the boot (`bt = true`: the booting thread's token,
given back, and the old backend's batch-lock half of its mirror, which makes the old names dead,
`deadInv`; the boot's `ci.SetBackend`s, after the old backend's `Close` or, for the never-opened
placeholder, at once). -/
theorem ci_swap_auG_E (E : CoPset) (hE : (↑applyN : CoPset) ⊆ E)
    (bt : Bool) (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat)
    (γc : GName) (Φ : IProp GF)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hpb : bt = true → s'.p = π'.m0.1)
    (Lk : TLink GF := TLink.triv) (X : IProp GF := iprop(True)) :
    inv applyN (consInv γ Rw Lk) ⊢ □ Rw.IR s'.eff s'.p -∗ applyThread γ s -∗
      ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (if bt then iprop(bootTok γ ∗ ∃ x : w64, ghostVar γ.mt (1 : Qp).half x) else bootEnded γ) -∗
      (if bt then iprop(True) else iprop(lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X)) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗
        (if bt then bootTok γ else X) -∗ Φ) -∗
      |={E, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, E}=∗ Φ) := by
  iintro #Hinv #Hir' Hst Hm1 Hwr' Hls' Htc #Hjdx HB HLs HΦ
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, -, Hfzt, Hhco, -⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hmi : uint.Z mi ≤ uint.Z (ciEff γ s.k) := consInvAt_mi γ s mi Hmk Hk0
  have hw0 : uint.Z γ.ph.m0.1 ≤ uint.Z mi := Hw0
  have hlast : uint.Z γ.ph.m0.1 ≤ uint.Z π'.m0.1 := by omega
  -- (J8a-4) the old backend's meta keys count as written: no read view of it is left
  imod wrOwn_done γ w $$ Hw with #Hwd
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold futInv at Hfut
  icases Hfut with ⟨%M, HaM, HM⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨%Hsort, %nd, Hdn, %Hnd, Hdead, Hflag⟩
  -- (S4-A) the boot's part at the longer registry
  ihave Hbr' : iprop(|==> (bootRest (GF := GF) (γ.withPh π') (l ++ [γ.ph]) ∗
      (if bt then bootTok γ else X) ∗ consLk (γ.withPh π') Lk s')) $$ [Hdn Hdead Hflag HB HL HLs Hls']
  · iunfold bootRest
    cases bt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hflag with (⟨Hh, -⟩ | #Hend)
      · iexfalso; iapply bootHalf_ended_false γ $$ [$Hh $HB]
      imod HLs $$ Hls' HL with ⟨HLs, HX⟩
      imodintro
      isplitl [Hdn Hdead]
      · isplitr
        · ipureintro; exact regSorted_snoc Hsort hlast
        iexists nd
        iframe Hdn
        isplitr
        · ipureintro; simp only [List.length_append, List.length_singleton]; omega
        rw [List.take_append_of_le_length Hnd]
        iframe Hdead
        iright
        iexact Hend
      iframe HLs HX
    | true =>
      simp only [↓reduceIte]
      icases HB with ⟨Htok, %x, Hx⟩
      icases consLk_move_swap γ Lk π' _ s' (hpb rfl) $$ [$Htok $Hls' $HL] with ⟨Htok, HL⟩
      icases Hflag with (⟨Hh, %Hnl⟩ | #Hend)
      rotate_left
      · iexfalso; iapply bootTok_ended_false γ $$ [$Htok $Hend]
      imod mono_nat_own_update (nd + 1) (by omega) $$ Hdn with ⟨Hdn, -⟩
      imodintro
      iframe Htok HL
      isplitr
      · ipureintro; exact regSorted_snoc Hsort hlast
      iexists nd + 1
      iframe Hdn
      isplitr
      · ipureintro; simp only [List.length_append, List.length_singleton]; omega
      have htk : (l ++ [γ.ph]).take (nd + 1) = l.take nd ++ [γ.ph] := by
        subst Hnl
        rw [List.take_of_length_le (by simp), List.take_of_length_le (Nat.le_refl _)]
      rw [htk]
      isplitl [Hdead Hx]
      · iunfold deadInv
        iunfold deadInv at Hdead
        iapply BigSepL.bigSepL_snoc.2
        iframe Hdead
        iexists x
        iexact Hx
      ileft
      iframe Hh
      ipureintro; simp only [List.length_append, List.length_singleton]; omega
  imod Hbr' with ⟨Hbr', HBt, HL⟩
  icases fut_lookup γ.fut M j (π', γc) $$ [$HaM $Hjdx] with ⟨%HMj, HaM, -⟩
  have hsub : ∀ π, π ∈ l ++ [γ.ph] → π ∈ (l ++ [γ.ph]) ++ [π'] := fun π h =>
    List.mem_append_left _ h
  ihave HM : [∗list] e ∈ M, ((⌜e.1 ∈ (l ++ [γ.ph]) ++ [π']⌝ ∗ token e.2) ∨ (futStash e.1 ∗ hkcP e.1 e.1.m0.1)) $$ [HM]
  · iapply BigSepL.bigSepL_mono_of_forall (by
      intro _ _
      iintro (⟨%Hm, Ht⟩ | Hs)
      · ileft; iframe Ht; ipureintro; exact hsub _ Hm
      · iright; iexact Hs) $$ HM
  icases (BigSepL.bigSepL_lookup_acc HMj).1 $$ HM with ⟨He, HMb⟩
  icases He with (⟨-, Htc'⟩ | ⟨Hstash, Hhcn⟩)
  · iexfalso; iapply token_exclusive $$ Htc Htc'
  ihave HM := HMb $$ %(π', γc) [Htc]
  · ileft; iframe Htc; ipureintro; simp
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves s' $$ Hst Hs with ⟨Hst, Hs⟩
  iunfold curOwn at Hcu Hci
  imod ghostVar_update_halves π' $$ Hcu Hci with ⟨Hcu, Hci⟩
  imod monoListAuthOwn_update_app [π'] $$ Ha with ⟨Ha, #Hlb⟩
  ihave #Hidx := monoListIdxOwn_get (l ++ [γ.ph]).length π' (by simp) $$ Hlb
  ihave Hret := retiredInv_mono l _ π'.m0.1 hle $$ Hret
  imod Hclose $$ [HL Hci Hk Hs Hm1 Hwr' Hfzt Ha Hret Hm HaM HM Hbr' Hhco Hhcn] with -
  · inext
    iunfold consInv
    iexists π', l ++ [γ.ph], s', π'.m0.1, false
    iframe Hci Hir' HL
    isplitl [Hk Hs Hm1 Hwr' Hfzt Hhcn]
    · ileft
      iunfold consInvAt
      rw [hk', wrOwn_false]
      iframe Hk Hs Hm1 Hwr' Hfzt Hhcn
      iunfold flightInv
      rw [hps']
      ipureintro
      exact ⟨fun h => absurd rfl h, fun _ => rfl, Int.le_refl _, hok, fun h => absurd h (by decide)⟩
    iunfold consRest
    iframe Ha
    isplitl [Hret Hm Hhco]
    · iunfold retiredInv
      iapply BigSepL.bigSepL_snoc.2
      rw [hk']
      have hc : ciEff (γ.withPh π') (W64 0) = π'.m0.1 := by unfold ciEff; rw [if_pos rfl]
      rw [hc]
      iunfold retiredInv at Hret
      iframe Hret
      iexists mi
      iframe Hm
      isplit
      · ipureintro
        exact ⟨by omega, hw0⟩
      iunfold wrDone at Hwd
      iframe Hwd
      iunfold hkcP at Hhco
      icases Hhco with ⟨%d, Hd, -, -⟩
      iexists d
      iexact Hd
    isplitl [HaM HM]
    · iunfold futInv
      iexists M
      iframe HaM
      rw [futList_set_self HMj]
      iexact HM
    iexact Hbr'
  imodintro
  iapply HΦ $$ [Hst Hcu] [] Hstash HBt
  · iunfold applyThread
    iunfold curOwn
    iframe Hst Hcu
  iunfold applyRegd
  iexists (l ++ [γ.ph]).length
  iexact Hidx

open Iris.Std in
/-- (I-L) The usual swap with only the consistent-index lock already open. -/
theorem ci_swap_auG (bt : Bool) (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat)
    (γc : GName) (Φ : IProp GF)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hpb : bt = true → s'.p = π'.m0.1)
    (Lk : TLink GF := TLink.triv) (X : IProp GF := iprop(True)) :
    inv applyN (consInv γ Rw Lk) ⊢ □ Rw.IR s'.eff s'.p -∗ applyThread γ s -∗
      ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (if bt then iprop(bootTok γ ∗ ∃ x : w64, ghostVar γ.mt (1 : Qp).half x) else bootEnded γ) -∗
      (if bt then iprop(True) else iprop(lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X)) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗
        (if bt then bootTok γ else X) -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  apply ci_swap_auG_E _ _ bt γ s s' π' j γc Φ hk' hps' hok hle hpb Lk X
  have h : (↑ciN : CoPset) ## ↑applyN := by
    unfold ciN applyN
    exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hc => h q ⟨hc, hq⟩⟩

/-- `ci_swap_auG` out of the boot (`applySnapshot`'s swap). -/
theorem ci_swap_auR (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (Φ : IProp GF)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) :
    inv applyN (consInv γ Rw) ⊢ □ Rw.IR s'.eff s'.p -∗ bootEnded γ -∗ applyThread γ s -∗
      ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv #Hir' #Hend Hst Hm1 Hwr' Hls' Htc #Hjdx HΦ
  iapply ci_swap_auG false γ s s' π' j γc Φ hk' hps' hok hle (fun h => absurd h (by decide)) $$ Hinv Hir' Hst Hm1 Hwr' Hls' Htc Hjdx
    [] [] [HΦ]
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hend
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; imodintro; isplitl; iapply consLk_triv (γ.withPh π') s'; iunfold bootEnded; iunfold bootEnded at Hend; iexact Hend; itrivial
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hst Hreg Hfs -
  iapply HΦ $$ Hst Hreg Hfs

/-- (d6 round (B) B2, gap (ii) in Go's order) `ci_swap_auG` out of the boot at any link: the caller's wand moves the
link from the old state to the new one and hands out `X` (the server's lends the link, `srvLink_lend`). -/
theorem ci_swap_auRL (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (Φ : IProp GF)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (Lk : TLink GF) (X : IProp GF) :
    inv applyN (consInv γ Rw Lk) ⊢ □ Rw.IR s'.eff s'.p -∗ bootEnded γ -∗ applyThread γ s -∗
      ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗ X -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv #Hir' #Hend Hst Hm1 Hwr' Hls' Htc #Hjdx HW HΦ
  iapply ci_swap_auG false γ s s' π' j γc Φ hk' hps' hok hle (fun h => absurd h (by decide)) Lk X $$ Hinv Hir' Hst Hm1 Hwr' Hls' Htc Hjdx
    [] [HW] [HΦ]
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hend
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HW
  simp only [Bool.false_eq_true, ↓reduceIte]
  iexact HΦ

/-- `ci_swap_auG` in the boot: the booting thread's token, given back, and the old names' batch-lock
mirror half, which makes them dead. -/
theorem ci_swap_bootR (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (Φ : IProp GF) (x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ □ Rw.IR s'.eff s'.p -∗ bootTok γ -∗ ghostVar γ.mt (1 : Qp).half x -∗
      applyThread γ s -∗ ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗ bootTok γ -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv #Hir' Htok Hx Hst Hm1 Hwr' Hls' Htc #Hjdx HΦ
  iapply ci_swap_auG (Lk := Lk) true γ s s' π' j γc Φ hk' hps' hok hle (fun _ => hp') $$ Hinv Hir' Hst Hm1 Hwr' Hls' Htc Hjdx
    [Htok Hx] [] [HΦ]
  · simp only [↓reduceIte]
    iframe Htok
    iexists x
    iexact Hx
  · simp only [↓reduceIte]; itrivial
  simp only [↓reduceIte]
  iexact HΦ

/-! ## The protocol's allocation -/

/-- **The protocol's allocation** (D22 receiver epochs, S7f, 2026-10-23; for whoever discharges
`bootstrap`'s contract, `InvBoot.lean`'s `bootOk`: its `inv applyN (consInv γA)`,
`applyThread γA ⟨0, 0, 0, false⟩` and the batch lock's `batchLockInv γA`, whose names exist before
the backend does): over a consistent index holding 0 (`NewConsistentIndex`'s), for a backend opened
at the meta keys `m0`, fresh names with the registry holding them alone; the apply thread at
`ci = 0`, processed through the stored index; the batch lock's half of the mirror, its token and
its registration. (bootstrap restart S4-A, 2026-12-02) The registry's and the dead count's names
are allocated before (`greg`, `gdn`: the server's pair predicate `srvCIP`, fixed at
`NewConsistentIndex`, names them), empty; the protocol starts in the boot, the booting thread's
token returned (`bootTok`). -/
theorem consInv_allocR (γci : CINames) (greg gdn : GName) (m0 : MetaCI) (bwb bopn bcls : GName)
    (Ms : CoPset) (rk0 : Option (w64 × w64) := none) (Lk : TLink GF := TLink.triv)
    -- (I-L; D67 step 2) the placeholder's committed hook keys, holding `m0`
    (d0 : GMap (GoString × GoString) GoString := ∅) (hd0 : hkcOk m0 m0.1 d0 := by exact hkcOk_empty)
    -- (I-CU; W68) the placeholder's raft-term key, the opened one
    (hrk : hkRk d0 = rk0 := by exact hkRk_empty)
    -- (I-R; D67 lead 8) the names' mode of the meta reads without `RLock`
    (rd : Bool := false) :
    ⊢ □ Rw.IR (W64 0) m0.1 -∗ ciIdx (GF := GF) γci (W64 0) -∗
      monoListAuthOwn greg 1 ([] : List ApplyPhys) -∗ monoNatAuthOwn gdn 1 0 -∗ Lk.B -∗
      |={Ms}=> ∃ γ : ApplyNames,
      ⌜γ.ci = γci ∧ γ.m0 = m0 ∧ γ.rk0 = rk0 ∧ γ.reg = greg ∧ γ.dn = gdn ∧ γ.rd = rd⌝ ∗
      inv applyN (consInv γ Rw Lk) ∗ applyThread γ ⟨W64 0, m0.1, W64 0, false⟩ ∗
      ghostVar γ.mt (1 : Qp).half m0.1 ∗ token γ.pend ∗ applyRegd γ ∗ bootTok γ := by
  iintro #Hir Hk Ha0 Hdn HB
  imod (ghostVar_alloc (GF := GF) (⟨W64 0, m0.1, W64 0, false⟩ : ApplyState)) with ⟨%γst, Hst⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmt, Hmt⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr, Hwr⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γbt, Hbt⟩
  imod token_alloc with ⟨%γpend, Hpend⟩
  imod token_alloc with ⟨%γfz, Hfz⟩
  -- (I-L, the fold) the placeholder backend's counter, at its stored index; the batch lock's half is dropped
  imod (lsOwn_alloc (GF := GF) (uint.nat m0.1)) with ⟨%γls, Hls, -⟩
  -- (I-L; D67 step 2) the placeholder's committed hook keys: the protocol's half kept, the other dropped
  imod (ghostVar_alloc (GF := GF) d0) with ⟨%γhkc, Hhkc⟩
  icases (ghostVar_split_half γhkc 1 d0).1 $$ Hhkc with ⟨Hhkc, -⟩
  ihave Hhkc : hkcP (GF := GF) (⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩ : ApplyPhys) m0.1 $$ [Hhkc]
  · iunfold hkcP; iexists d0; iframe Hhkc
    isplitr; · ipureintro; exact hd0
    iunfold hkcRt; ileft; ipureintro; exact hrk
  imod (ghostVar_alloc (GF := GF) (⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩ : ApplyPhys)) with ⟨%γcur, Hcur⟩
  imod (monoListAuthOwn_update (GF := GF) (γ := greg)
    [(⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩ : ApplyPhys)] (List.nil_prefix)) $$ Ha0
    with ⟨Ha, #Hlb⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List (ApplyPhys × GName))) with ⟨%γfut, Haf, -⟩
  ihave #Hidx := monoListIdxOwn_get (γ := greg) 0 (⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩ : ApplyPhys) rfl $$ Hlb
  icases (ghostVar_split_half γst 1 (⟨W64 0, m0.1, W64 0, false⟩ : ApplyState)).1 $$ Hst
    with ⟨Hst1, Hst2⟩
  icases (ghostVar_split_half γmt 1 m0.1).1 $$ Hmt with ⟨Hmt1, Hmt2⟩
  icases (ghostVar_split_half γcur 1 (⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩ : ApplyPhys)).1 $$ Hcur
    with ⟨Hcur1, Hcur2⟩
  ihave Hbt' : dghostVar γbt (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half) false $$ [Hbt]
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hbt
  icases dghostVar_split γbt false _ _ $$ Hbt' with ⟨Hbt1, Hbt2⟩
  iexists (⟨γci, γst, γfz, γcur, greg, γfut, γbt, gdn, ⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩, rd⟩ : ApplyNames)
  -- (d6 §13.10) the caller's link, in its boot part
  ihave HL : consLk (GF := GF)
      (⟨γci, γst, γfz, γcur, greg, γfut, γbt, gdn, ⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩, rd⟩ : ApplyNames) Lk
      (⟨W64 0, m0.1, W64 0, false⟩ : ApplyState) $$ [HB Hls]
  · iunfold consLk; ileft; iframe HB; iunfold lsOwn; iframe Hls; ipureintro; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitl [Hk Hst1 Hmt1 Hwr Hfz Hcur1 Ha Haf Hdn Hbt1 HL Hhkc]
  · iapply inv_alloc applyN Ms
    inext
    iunfold consInv
    iexists (⟨γmt, γwr, γpend, m0, bwb, bopn, bcls, rk0, bwb, γls, bwb, γhkc, default, ((∅ : GMap GoString w64), 0, W64 0), γci.rs⟩ : ApplyPhys), ([] : List ApplyPhys),
      (⟨W64 0, m0.1, W64 0, false⟩ : ApplyState), m0.1, false
    iframe Hcur1 Hir HL
    isplitl [Hk Hst1 Hmt1 Hwr Hfz Hhkc]
    · ileft
      iunfold consInvAt
      rw [wrOwn_false]
      iframe Hk Hst1 Hmt1 Hwr Hfz Hhkc
      iunfold flightInv
      ipureintro
      refine ⟨fun h => absurd rfl h, fun _ => rfl, Int.le_refl _, ?_, fun h => absurd h (by decide)⟩
      unfold stOk ciEff
      simp only [↓reduceIte]
      refine ⟨by word, Int.le_refl _⟩
    iunfold consRest
    rw [List.nil_append]
    iframe Ha
    isplitr
    · iunfold retiredInv
      iapply BigSepL.bigSepL_nil.2
      itrivial
    isplitl [Haf]
    · iunfold futInv
      iexists ([] : List (ApplyPhys × GName))
      iframe Haf
      iapply BigSepL.bigSepL_nil.2
      itrivial
    iunfold bootRest
    isplitr
    · ipureintro; unfold regSorted; simp
    iexists 0
    iframe Hdn
    isplitr
    · ipureintro; simp
    simp only [List.take_nil]
    isplitr
    · iunfold deadInv
      iapply BigSepL.bigSepL_nil.2
      itrivial
    ileft
    iframe Hbt1
    ipureintro; simp
  imodintro
  iunfold applyThread
  iunfold curOwn
  iframe Hst2 Hcur2 Hmt2 Hpend
  isplitr
  · iunfold applyRegd
    iexists 0
    iexact Hidx
  iunfold bootTok
  iexact Hbt2

/-- `ci_swap_auR` at the trivial image row. -/
theorem ci_swap_au (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (Φ : IProp GF)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) :
    inv applyN (consInv (GF := GF) γ) ⊢ bootEnded γ -∗ applyThread γ s -∗
      ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply ci_swap_auR (Rw := TRow.triv) γ s s' π' j γc Φ hk' hps' hok hle $$ Hinv Ht

/-- `consInv_allocR` at the trivial image row. -/
theorem consInv_alloc (γci : CINames) (greg gdn : GName) (m0 : MetaCI) (bwb bopn bcls : GName)
    (Ms : CoPset) (rk0 : Option (w64 × w64) := none) (Lk : TLink GF := TLink.triv)
    (d0 : GMap (GoString × GoString) GoString := ∅) (hd0 : hkcOk m0 m0.1 d0 := by exact hkcOk_empty)
    -- (I-CU; W68) the placeholder's raft-term key, the opened one
    (hrk : hkRk d0 = rk0 := by exact hkRk_empty)
    (rd : Bool := false) :
    ciIdx (GF := GF) γci (W64 0) ⊢ monoListAuthOwn greg 1 ([] : List ApplyPhys) -∗
      monoNatAuthOwn gdn 1 0 -∗ Lk.B -∗ |={Ms}=> ∃ γ : ApplyNames,
      ⌜γ.ci = γci ∧ γ.m0 = m0 ∧ γ.rk0 = rk0 ∧ γ.reg = greg ∧ γ.dn = gdn ∧ γ.rd = rd⌝ ∗
      inv applyN (consInv γ TRow.triv Lk) ∗ applyThread γ ⟨W64 0, m0.1, W64 0, false⟩ ∗
      ghostVar γ.mt (1 : Qp).half m0.1 ∗ token γ.pend ∗ applyRegd γ ∗ bootTok γ := by
  iintro Hk Ha Hd HB
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply consInv_allocR (Lk := Lk) (Rw := TRow.triv) γci greg gdn m0 bwb bopn bcls Ms rk0 d0 hd0 hrk rd $$ Ht Hk Ha Hd HB

/-! ## The boot window (bootstrap restart S4-A, 2026-12-02) -/

/-- Three halves of a ghost variable do not exist. -/
theorem ghostVar_three_halves (g : GName) (a b c : w64) :
    ghostVar (GF := GF) g (1 : Qp).half a ∗ ghostVar g (1 : Qp).half b ∗
      ghostVar g (1 : Qp).half c ⊢ False := by
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %H12
  obtain ⟨-, rfl⟩ := H12
  ihave Hfull := (ghostVar_split_half g 1 _).2 $$ [H1 H2]
  · iframe
  icombine Hfull H3 gives %Hv
  exfalso
  exact Qp_one_add_not_le _ Hv.1

/-- A registry lower bound is a prefix of the authority, both kept. -/
theorem reg_lb (γr : GName) (l l' : List ApplyPhys) :
    monoListAuthOwn (GF := GF) γr 1 l ∗ monoListLbOwn γr l' ⊢
      ⌜l' <+: l⌝ ∗ (monoListAuthOwn γr 1 l ∗ monoListLbOwn γr l') :=
  persistent_entails_right (by
    iintro ⟨Ha, Hl⟩
    icases mono_list_auth_lb_valid γr 1 l l' $$ Ha Hl with %H
    ipureintro; exact H.2)

/-- A lower bound of the dead count is below the authority, both kept. -/
theorem dn_lb (g : GName) (n m : Nat) :
    monoNatAuthOwn (GF := GF) g 1 n ∗ monoNatLbOwn g m ⊢
      ⌜m ≤ n⌝ ∗ (monoNatAuthOwn g 1 n ∗ monoNatLbOwn g m) :=
  persistent_entails_right (by
    iintro ⟨Ha, Hl⟩
    icases monoNatLbOwn_valid g 1 n m $$ Ha Hl with %H
    ipureintro; exact H.2)

/-- In a sorted registry `R` with the prefix `L ++ [π']`, an entry `a` at `i` is in `L`, or its opened
index is not below `π'`'s. -/
theorem boot_pos {R L : List ApplyPhys} {π' a : ApplyPhys} {i : Nat}
    (hpre : L ++ [π'] <+: R) (hi : R[i]? = some a) (hs : regSorted R) :
    i < L.length ∨ uint.Z π'.m0.1 ≤ uint.Z a.m0.1 := by
  by_cases h : i < L.length
  · exact Or.inl h
  right
  obtain ⟨t, rfl⟩ := hpre
  have hL : ((L ++ [π']) ++ t)[L.length]? = some π' := by simp
  rcases Nat.lt_or_ge L.length i with hlt | hge
  · obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hL1, hL2⟩ := List.getElem?_eq_some_iff.1 hL
    have := List.pairwise_iff_getElem.1 hs L.length i hL1 hi1 hlt
    rw [hL2] at this
    exact this
  · have : i = L.length := by omega
    subst this
    rw [hL] at hi
    cases hi
    exact Int.le_refl _

/-- The current names' stored-index mirror is not below the index their backend was opened with. -/
theorem consCore_mt_ge (γ : ApplyNames) (s : ApplyState) (mi : w64) (w : Bool) (x : w64) :
    (consInvAt (GF := GF) γ s mi w ∨ consFrozen γ s mi w) ∗ ghostVar γ.mt (1 : Qp).half x ⊢
      ⌜uint.Z γ.m0.1 ≤ uint.Z x⌝ := by
  iintro ⟨(Hi | Hi), Hm⟩
  · iunfold consInvAt at Hi
    icases Hi with ⟨-, -, Hm', -, -, -, %Hw0, -, -⟩
    icombine Hm Hm' gives %Heq
    obtain ⟨_, rfl⟩ := Heq
    ipureintro; exact Hw0
  · iunfold consFrozen at Hi
    icases Hi with ⟨-, -, -, Hm', -, %Hf, -⟩
    icombine Hm Hm' gives %Heq
    obtain ⟨_, rfl⟩ := Heq
    ipureintro; exact Hf.2.1

/-- **A registered batch lock's mirror is not below its opened index** (S4-A): its other half is the
current names' (`consInvAt`, `consFrozen`) or a retired entry's (`retiredInv`), both bounded so. -/
theorem regd_mt_ge (γ : ApplyNames) (x : w64) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyRegd γ -∗ ghostVar γ.mt (1 : Qp).half x ={⊤}=∗
      ghostVar γ.mt (1 : Qp).half x ∗ ⌜uint.Z γ.m0.1 ≤ uint.Z x⌝ := by
  iintro #Hinv #Hreg Hml
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  by_cases hπ : π = γ.ph
  · subst hπ
    icases persistent_entails_right (consCore_mt_ge (γ.withPh γ.ph) s mi w x) $$ [$Hi $Hml]
      with ⟨%Hge, Hi, Hml⟩
    imod Hclose $$ [HL Hci Hi Hr] with -
    · inext
      iunfold consInv
      iexists γ.ph, l, s, mi, w
      iframe Hci Hi Hr Hir HL
    imodintro
    iframe Hml
    ipureintro; exact Hge
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold applyRegd at Hreg
  icases Hreg with ⟨%i, #Hidx⟩
  icases reg_lookup γ.reg (l ++ [π]) i γ.ph $$ [$Ha $Hidx] with ⟨%Hli, Ha, -⟩
  have hmem : γ.ph ∈ l := by
    have h1 := List.mem_of_getElem? Hli
    rw [List.mem_append, List.mem_singleton] at h1
    exact h1.resolve_right (fun h => hπ h.symm)
  iunfold retiredInv at Hret
  icases (BigSepL.bigSepL_mem_acc hmem) $$ Hret with ⟨⟨%mr, Hmr, %Hmr2, #Hwd, Hhkr⟩, Hret⟩
  icombine Hml Hmr gives %Heq
  obtain ⟨_, hmr⟩ := Heq
  subst hmr
  imod Hclose $$ [HL Hci Hi Ha Hret Hmr Hfut Hbr Hhkr] with -
  · inext
    iunfold consInv
    iexists π, l, s, mi, w
    iframe Hci Hi Hir HL
    iunfold consRest
    iframe Ha Hfut Hbr
    iunfold retiredInv
    iapply Hret
    iexists x
    iframe Hmr Hwd Hhkr
    ipureintro; exact Hmr2
  imodintro
  iframe Hml
  ipureintro; exact Hmr2.2

/-- **An index loaded during the boot, against a registered batch lock** (S4-A): for the names `γ` of
a batch lock (its mirror half held), an index `k` with `bootIdx` is at most `γ`'s opened index:
`γ`'s entry comes after `bootIdx`'s entry `π` (the registry sorted), or is it, or is before it, and
then dead: its mirror is whole in the invariant, which the lock's half refutes. -/
theorem regd_bootIdx (γ : ApplyNames) (x k : w64) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyRegd γ -∗ ghostVar γ.mt (1 : Qp).half x -∗
      bootIdx γ.reg γ.dn k ={⊤}=∗ ghostVar γ.mt (1 : Qp).half x ∗ ⌜uint.Z k ≤ uint.Z γ.m0.1⌝ := by
  iintro #Hinv #Hreg Hml #Hbi
  iunfold bootIdx at Hbi
  icases Hbi with ⟨%L, %π', #HlbR, #HlbN, %Hk⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨%Hsort, %nd, Hdn, %Hnd, Hdead, Hflag⟩
  iunfold applyRegd at Hreg
  icases Hreg with ⟨%i, #Hidx⟩
  icases reg_lookup γ.reg (l ++ [π]) i γ.ph $$ [$Ha $Hidx] with ⟨%Hli, Ha, -⟩
  icases reg_lb γ.reg (l ++ [π]) (L ++ [π']) $$ [$Ha $HlbR] with ⟨%Hpre, Ha, -⟩
  icases dn_lb γ.dn nd L.length $$ [$Hdn $HlbN] with ⟨%HnL, Hdn, -⟩
  rcases boot_pos Hpre Hli Hsort with hlt | hge
  · -- before `π`: dead
    have hi_l : i < l.length := by omega
    have hget : l[i]? = some γ.ph := by
      rw [List.getElem?_append_left hi_l] at Hli; exact Hli
    have hmem : γ.ph ∈ l := List.mem_of_getElem? hget
    have hgetd : (l.take nd)[i]? = some γ.ph := by
      rw [List.getElem?_take_of_lt (by omega)]; exact hget
    have hmemd : γ.ph ∈ l.take nd := List.mem_of_getElem? hgetd
    iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc hmem) $$ Hret with ⟨⟨%mr, Hmr, -⟩, -⟩
    iunfold deadInv at Hdead
    icases (BigSepL.bigSepL_mem_acc hmemd) $$ Hdead with ⟨⟨%v, Hv⟩, -⟩
    iexfalso
    iapply ghostVar_three_halves γ.ph.mt x mr v $$ [$Hml $Hmr $Hv]
  imod Hclose $$ [HL Hci Hi Ha Hret Hfut Hdn Hdead Hflag] with -
  · inext
    iunfold consInv
    iexists π, l, s, mi, w
    iframe Hci Hi Hir HL
    iunfold consRest
    iframe Ha Hret Hfut
    iunfold bootRest
    isplitr
    · ipureintro; exact Hsort
    iexists nd
    iframe Hdn Hdead Hflag
    ipureintro; exact Hnd
  imodintro
  iframe Hml
  ipureintro
  rw [← Hk]
  exact hge

/-- **The boot's index minted** (S4-A): while booting, the current names' opened index is a
`bootIdx` (every retired entry is dead). -/
theorem boot_mint (γ : ApplyNames) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ bootTok γ -∗ curOwn γ ={⊤}=∗
      bootTok γ ∗ curOwn γ ∗ bootIdx γ.reg γ.dn γ.m0.1 := by
  iintro #Hinv Htok Hcu
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨%Hsort, %nd, Hdn, %Hnd, Hdead, Hflag⟩
  icases Hflag with (⟨Hh, %Hnl⟩ | #Hend)
  rotate_left
  · iexfalso; iapply bootTok_ended_false γ $$ [$Htok $Hend]
  ihave #Hlb := monoListLbOwn_get γ.reg 1 (l ++ [γ.ph]) $$ Ha
  ihave #Hnlb := monoNatLbOwn_get γ.dn 1 nd $$ Hdn
  imod Hclose $$ [HL Hci Hi Ha Hret Hfut Hdn Hdead Hh] with -
  · inext
    iunfold consInv
    iexists γ.ph, l, s0, mi, w
    iunfold curOwn at Hci
    iframe Hci Hi Hir HL
    iunfold consRest
    iframe Ha Hret Hfut
    iunfold bootRest
    isplitr
    · ipureintro; exact Hsort
    iexists nd
    iframe Hdn Hdead
    isplitr
    · ipureintro; exact Hnd
    ileft
    iframe Hh
    ipureintro; exact Hnl
  imodintro
  iframe Htok Hcu
  iunfold bootIdx
  iexists l, γ.ph
  rw [← Hnl]
  iframe Hlb Hnlb
  ipureintro; rfl

/-- **The boot ended** (S4-A): the booting thread's token turns the flag to `true`, discarded. -/
theorem boot_end (γ : ApplyNames) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ bootTok γ ={⊤}=∗ bootEnded γ := by
  iintro #Hinv Htok
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨%Hsort, %nd, Hdn, %Hnd, Hdead, Hflag⟩
  icases Hflag with (⟨Hh, -⟩ | #Hend)
  rotate_left
  · iexfalso; iapply bootTok_ended_false γ $$ [$Htok $Hend]
  iunfold bootTok at Htok
  imod dghostVar_update_halves true γ.bt false false $$ Htok Hh with ⟨Htok, -⟩
  imod dghostVar_persist γ.bt (1 : Qp).half true $$ Htok with #Hend
  imod Hclose $$ [HL Hci Hi Ha Hret Hfut Hdn Hdead] with -
  · inext
    iunfold consInv
    iexists π, l, s, mi, w
    iframe Hci Hi Hir HL
    iunfold consRest
    iframe Ha Hret Hfut
    iunfold bootRest
    isplitr
    · ipureintro; exact Hsort
    iexists nd
    iframe Hdn Hdead
    isplitr
    · ipureintro; exact Hnd
    iright
    iexact Hend
  imodintro
  iunfold bootEnded
  iexact Hend

end defs

end EtcdGrove
end Perennial
