/-
The etcd server as its apply thread uses it: the shared vocabulary of the specs of
`applyEntryNormal`, `apply`, `applyEntries` and the applier's contract. Lean-first (no Rocq
counterpart); the protocol is `InvApply.lean`, the hook `InvServer.lean`.

**The applier.** `apply.Apply` (the `UberApplier`'s dispatch, through mvcc, the lessor, auth,
...) and `applyConfChange` (the cluster's membership) write the backend's batch transaction.
What the protocol needs of them is their contract (`Spec/.../apply/Apply.lean`,
`Spec/.../EtcdServer__applyConfChange.lean`): an entry's writes happen in one critical section
of the batch lock, which runs the post-lock hook first, or not at all. Since the apply package's
unit 3 (2026-10-12) the applier is the apply package's (`apply.applierFor ua E apply.KChan.triv`, a definition,
`apply/InvUber.lean`; `apply.Apply` proved): its environment `E` (the store, its ghost names,
the batch lock's invariant `E.P` and hook `E.f`) is a parameter of `isServer`, whose fields pin
`E.P = batchLockInv γ TM` and `E.f` the server's hook. The apply thread owns the applier's KV
state (`srvApplyKV s E x`: the uber-applier's current chain and the KV's committed log, at the
server's `uberApply`).

**What a batch does to the KV** (pure): one normal entry by `entryStep` (no data: nothing;
else its request decoded, `apply.applyStep`), a batch by `entriesStep c` (each normal entry
applied with `v3` iff it is above the consistent index `c` the batch starts at; a conf change
leaves the KV), under the entries' shapes (`logShape`), each normal entry `entryOk` at the state
it meets (`entryOk_of_shape`, at the apply thread's small log, `srvApplyKV_small`; until D19c's
move, 2026-10-18, `entriesOk c`: `entryOk` at every state a run of the batch reaches it in).

**The server** (`isServer s γ ci TM E`, persistent): the fields the apply thread reads, their
values and contracts. `uberApply` is replaced by `applySnapshot` (not translated), on the
apply thread; here it is read-only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommittedCompact

public import Proof.go_etcd_io.etcd.pkg.v3.idutil.Lemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftpb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Wait
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthApplyRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCfgView
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Perennial.Proof.errors
public import Proof.go_etcd_io.etcd.pkg.v3.notify.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.InvHooks
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieChan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api (mvccW MvccReachable)

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev srvLgAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"lg" s
abbrev srvWAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"w" s
abbrev srvUberApplyAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"uberApply" s
abbrev srvBemuAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"bemu" s
abbrev srvBeAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"be" s
abbrev srvLessorAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"lessor" s
abbrev srvFirstCommitAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"firstCommitInTerm" s
abbrev srvAlarmStoreAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"alarmStore" s
abbrev srvClusterAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"cluster" s
abbrev srvCfgAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"Cfg" s
abbrev srvQuotaAddr (s : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"QuotaBackendBytes" (srvCfgAddr s)
abbrev srvTermAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"term" s
abbrev srvLgMuAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"lgMu" s
abbrev srvMemberIDAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"memberID" s
abbrev srvLeadAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"lead" s
abbrev cfgElectionTicksAddr (c : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"ElectionTicks" c
abbrev cfgTickMsAddr (c : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"TickMs" c

abbrev epReplayConfAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"replayConf" ep
abbrev epConfStateAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"confState" ep
abbrev epAppliedTAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"appliedt" ep
abbrev epAppliedIAddr (ep : Loc) : Loc := structFieldRef etcdProgress go!"appliedi" ep

abbrev taEntriesAddr (ta : Loc) : Loc := structFieldRef toApply go!"entries" ta
abbrev taRaftAdvancedCAddr (ta : Loc) : Loc := structFieldRef toApply go!"raftAdvancedC" ta

end addrs

/-- A batch of committed entries as raft hands them to the apply thread: consecutive indices
from `f0` (not 0), with no overflow past the last; each a normal entry or a (v1) conf change
(etcd proposes no others: `apply` panics on any other type). -/
def entriesFrom [GooseExts] (f0 : w64) (ms : List EntryModel) : Prop :=
  0 < uint.Z f0 ∧ uint.Z f0 + ms.length < 2 ^ 64 ∧
  ∀ (n : Nat) (m : EntryModel), ms[n]? = some m →
    uint.Z m.index = uint.Z f0 + n ∧
      (m.typ = W32 0 ∨ (m.typ = W32 1 ∧ isConfChangeEncoding m.data))

/-- The apply thread's relation between the protocol's state `st` and the applied index `a`
(`ep.appliedi`): out of flight, and processed through the larger of `ci` and `a`. It holds
when the server starts (the applied index is the snapshot's, at most the stored consistent
index, through which the backend holds everything) and `applyEntries` keeps it. -/
def loopOk (γ : ApplyNames) (st : ApplyState) (a : w64) : Prop :=
  st.pending = false ∧ uint.Z st.p = max (uint.Z (ciEff γ st.k)) (uint.Z a)
  -- (AR-9, 2026-12-02, the coordinator's decision, #50) no `stLoaded γ st = st` conjunct (keepfix's,
  -- until then: the consistent index loaded, `0` only if the backend's stored index is `0`), which a
  -- restart whose backend came from the WAL's snapshot (`recoverSnapshot`'s recovery without a backend
  -- file: Go loads nothing before the apply loop) does not meet; the apply thread holds instead the
  -- load's supply (`ciLoadSup`) beside it

/-- (AR-9) **`loopOk` as it was until AR-9** (with the state loaded): what a first start's apply
thread has (its consistent index loaded by `bootstrapBackend`'s log line), and what gives the load's
supply outright (`ciLoadSup_of_loaded`). -/
def loopOkL (γ : ApplyNames) (st : ApplyState) (a : w64) : Prop :=
  st.pending = false ∧ uint.Z st.p = max (uint.Z (ciEff γ st.k)) (uint.Z a) ∧
    -- (keepfix) the consistent index loaded: 0 only if the backend's stored index is 0
    stLoaded γ st = st

theorem loopOk_of_L {γ : ApplyNames} {st : ApplyState} {a : w64} (h : loopOkL γ st a) : loopOk γ st a :=
  ⟨h.1, h.2.1⟩

/-! ## What a batch of entries does to the KV (pure) -/

/-- **The premise on a normal entry** at the KV state `x` it meets: no data (`applyEntryNormal`
skips it), or its data decode (`irrDecode`: the proposer marshalled an `InternalRaftRequest`) to
a request with an id or a header (`irrId`: else `apply.Apply` panics; pre-3.0 entries), neither a
compaction nor empty (`dispatchOk`), and satisfying the txn package's premises at `x.log`
(`rqOk`: `apply.Apply.spec`'s), in a cluster that grants leases or not (`lg`; the lease-grant
stage's §2.8, 2026-11-03: `rqOk lg`, at `lg = false` what it was). -/
def entryOk [GooseExts] (lm : lease.Mode) (x : apply.ApplyKV) (m : EntryModel) : Prop :=
  m.data = [] ∨ ∃ rq, apply.irrDecode m.data = some rq ∧ (∃ id, apply.irrId rq = some id) ∧
    apply.rqOk lm x.log rq ∧ apply.dispatchOk x.chain.authOn rq

/-- **An entry's premise in a cluster that grants none is one in any.** -/
theorem entryOk_of_false [GooseExts] (lm : lease.Mode) (x : apply.ApplyKV) (m : EntryModel) (h : entryOk .none x m) :
    entryOk lm x m := by
  rcases h with h | ⟨rq, hdec, hid, hrq, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨rq, hdec, hid, apply.rqOk_of_false lm _ rq hrq, hd⟩

/-- **An entry's premise at a small log, from its shape** (D19c's move, 2026-10-18): the KV
invariant keeps every committed entry's shape (`entryShape`), and the apply thread's log is
small (`srvApplyKV_small`), so the size clauses hold there (`rqSmall_of_small`; S1b, 2026-11-17:
with the request's puts short, `entryPutsOk`, the KV invariant's). -/
theorem entryOk_of_shape [GooseExts] (lm : lease.Mode) (x : apply.ApplyKV) (m : EntryModel)
    (hs : entryShape lm m)
    (ht : m.typ = W32 0) (hl : x.log.length ≤ mvcc.logCh x.log + 2)
    (hc : mvcc.logCh x.log < 2 ^ 48) (hk : entryPutsOk m) : entryOk lm x m := by
  rcases hs.1 ht with hd | ⟨rq, hdec, hid, hsh⟩
  · exact Or.inl hd
  · by_cases hdn : m.data = []
    · exact Or.inl hdn
    exact Or.inr ⟨rq, hdec, hid,
      hsh.2 x.log (rqSmall_of_small x.log rq hl hc (entryPutsOk_fits hk ht hdn hdec)), hsh.1 _⟩

/-- **The apply thread's claims through a batch** after the applied log `A`: before the batch's entries `p`,
`srvClaimM` of `A ++ p` (`entriesStep`'s claims in `apply`'s, `applyEntries`' and `applyAll`'s specs). -/
def srvClaimsM [GooseExts] (γr : ReadNames) (A : List EntryModel) (p : List EntryModel) : w64 :=
  srvClaimM γr (A ++ p)

/-- **What `applyEntryNormal` does to the KV** with the normal entry `m` (`v3`: above `ci`) at the apply
thread's lease-primary claim `cl` (ledger 2026-12-07: `srvClaimM` of the applied log): no data, nothing
(`skipped`); else its decoded request through `apply.Apply` (`applyStepCl cl`: `applyStep`, but a claimed
revocation `cl` supersedes, skipped; without `v3`, or with claim `0`, `applyStep` at every claim,
`apply.applyStepCl_v3false`, `apply.applyStepCl_claim0`). -/
def entryStep (cl : w64) (m : EntryModel) (v3 : Bool) (x x' : apply.ApplyKV) (out : apply.ApplyOut) :
    Prop :=
  if m.data = [] then x' = x ∧ out = .skipped
  else ∃ rq id, apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id ∧
    apply.applyStepCl cl rq v3 x x' out

/-- Without `v3` the claim does not matter. -/
theorem entryStep_false_cl (cl cl' : w64) (m : EntryModel) (x x' : apply.ApplyKV) (out : apply.ApplyOut)
    (h : entryStep cl m false x x' out) : entryStep cl' m false x x' out := by
  unfold entryStep at h ⊢
  by_cases hn : m.data = []
  · rw [if_pos hn] at h ⊢; exact h
  · rw [if_neg hn] at h ⊢
    obtain ⟨rq, id, hd, hi, hs⟩ := h
    rw [apply.applyStepCl_v3false] at hs
    exact ⟨rq, id, hd, hi, by rw [apply.applyStepCl_v3false]; exact hs⟩

/-- The backend's outcome extends the log (2026-10-14, unit C2a). -/
theorem backendStep_prefix (rq : apply.IRRModel) (log : mvcc.Log) (o : apply.Outcome)
    (h : apply.backendStep rq log o) : log <+: o.logAfter log := by
  have hc : ∀ pend, log <+: mvcc.commitLog log pend := by
    intro pend; unfold mvcc.commitLog; split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _
  unfold apply.backendStep at h
  split at h
  · obtain ⟨op, -, h⟩ := h
    rcases h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩
    · exact List.prefix_refl _
    · exact List.prefix_refl _
    · exact List.prefix_append _ _
  · obtain ⟨op, -, rfl⟩ := h
    exact hc _
  · subst h; exact List.prefix_refl _
  · obtain ⟨t, -, h⟩ := h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact List.prefix_refl _
    · exact hc _
  · obtain ⟨pend, -, rfl⟩ := h
    exact hc _
  · subst h; exact List.prefix_refl _
  · exact h.elim
  · rcases h with rfl | rfl <;> exact List.prefix_refl _

/-- Through any chain, the outcome extends the log (2026-10-14, unit C2a). -/
theorem chainStep_prefix (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log)
    (o : apply.Outcome) (h : apply.chainStep apply.backendStep c rq log o) :
    log <+: o.logAfter log := by
  induction c generalizing o with
  | backend => exact backendStep_prefix rq log o h
  | corrupt c ih =>
    unfold apply.chainStep at h
    split at h
    · subst h; exact List.prefix_refl _
    · exact ih o h
  | capped c ih =>
    unfold apply.chainStep at h
    split at h
    · subst h; exact List.prefix_refl _
    · split at h
      · rcases h with rfl | h
        · exact List.prefix_refl _
        · exact ih o h
      · exact ih o h
  | auth _ c ih =>
    unfold apply.chainStep at h
    split at h
    · rcases h with ⟨-, rfl⟩ | h
      · exact List.prefix_refl _
      · exact ih o h
    · exact ih o h
  | quota c ih =>
    rcases h with h | ⟨-, l, h, rfl⟩
    · exact ih o h
    · exact ih (.applied l false) h

/-- `apply.Apply`'s step extends the KV's log (2026-10-14, unit C2a). -/
theorem applyStep_prefix (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (h : apply.applyStep rq v3 x x' out) : x.log <+: x'.log := by
  cases out with
  | skipped => obtain ⟨-, rfl⟩ := h; exact List.prefix_refl _
  | rejected => obtain ⟨-, rfl⟩ := h; exact List.prefix_refl _
  | dispatched o skip =>
    obtain ⟨-, hd, hl, -⟩ := h
    rw [hl]
    unfold apply.dispatchStep at hd
    split at hd
    · subst hd; exact List.prefix_refl _
    · split at hd
      · exact chainStep_prefix _ rq x.log o hd
      · rw [hd]; exact List.prefix_refl _

/-- `applyStep_prefix` at a claim: a skip keeps the log (ledger 2026-12-07). -/
theorem applyStepCl_prefix (cl : w64) (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (h : apply.applyStepCl cl rq v3 x x' out) : x.log <+: x'.log := by
  rcases apply.applyStepCl_or h with h | h
  · exact applyStep_prefix rq v3 x x' out h
  · rw [h]; exact List.prefix_refl _

/-- **What `apply` does to the KV with one entry** of a batch that starts at the consistent
index `c`, at the apply thread's lease-primary claim `cl` (ledger 2026-12-07): a normal entry by `entryStep`,
with `v3` iff it is above `c` (an entry at or below is replayed, `ApplyV2storeOnly`); a conf change leaves the
KV. -/
def batchStep (c cl : w64) (m : EntryModel) (x x' : apply.ApplyKV) : Prop :=
  if m.typ = W32 0 then ∃ out, entryStep cl m (decide (uint.Z c < uint.Z m.index)) x x' out
  else x' = x

/-- **What a batch does to the KV** from the consistent index `c`: the entries' `batchStep`s in
order (a relation: `applyStep` is), each at the apply thread's lease-primary claim `cf p` after the batch's
entries `p` before it (ledger 2026-12-07; the specs' `cf p` is `srvClaimM` of the applied log and `p`). -/
def entriesStep (c : w64) : (List EntryModel → w64) → List EntryModel → apply.ApplyKV → apply.ApplyKV → Prop
  | _, [], x, x' => x' = x
  | cf, m :: ms, x, x' => ∃ x1, batchStep c (cf []) m x x1 ∧ entriesStep c (fun p => cf (m :: p)) ms x1 x'

/-- The entries of a batch above the applied index `ai` (those `applyEntries` hands to
`apply`). -/
def unapplied (ai : w64) (ms : List EntryModel) : List EntryModel :=
  ms.filter (fun m => decide (uint.Z ai < uint.Z m.index))

theorem entriesStep_append (c : w64) (cf : List EntryModel → w64) (l : List EntryModel) (m : EntryModel)
    (x x1 x2 : apply.ApplyKV) (h1 : entriesStep c cf l x x1) (h2 : batchStep c (cf l) m x1 x2) :
    entriesStep c cf (l ++ [m]) x x2 := by
  induction l generalizing x cf with
  | nil => simp only [entriesStep] at h1; subst h1; exact ⟨x2, h2, rfl⟩
  | cons m' l ih =>
    obtain ⟨y, hy, hl⟩ := h1
    exact ⟨y, hy, ih (fun p => cf (m' :: p)) y hl h2⟩

theorem entriesStep_take_succ (c : w64) (cf : List EntryModel → w64) (ms : List EntryModel) (j : Nat)
    (m : EntryModel) (x xj x1 : apply.ApplyKV) (hm : ms[j]? = some m) (h1 : entriesStep c cf (ms.take j) x xj)
    (h2 : batchStep c (cf (ms.take j)) m xj x1) : entriesStep c cf (ms.take (j + 1)) x x1 := by
  rw [List.take_add_one, hm, Option.toList_some]
  exact entriesStep_append c cf _ m x xj x1 h1 h2

/-- The entries above `ai` of a batch whose indices count up from `b`: those from the offset
`ai + 1 - b` on. -/
theorem unapplied_eq_drop (ai : w64) (ms : List EntryModel) (b : Int)
    (h : ∀ (n : Nat) (m : EntryModel), ms[n]? = some m → uint.Z m.index = b + n) :
    unapplied ai ms = ms.drop (uint.Z ai + 1 - b).toNat := by
  induction ms generalizing b with
  | nil => simp [unapplied]
  | cons m ms ih =>
    have hm : uint.Z m.index = b := by simpa using h 0 m rfl
    have ht : ∀ (n : Nat) (m' : EntryModel), ms[n]? = some m' → uint.Z m'.index = (b + 1) + n := by
      intro n m' hn
      have := h (n + 1) m' (by simpa using hn)
      push_cast at this; omega
    have ih' := ih (b + 1) ht
    unfold unapplied at ih' ⊢
    by_cases hb : uint.Z ai < b
    · rw [List.filter_cons_of_pos (by simp [hm, hb]), ih']
      rw [show (uint.Z ai + 1 - b).toNat = 0 by omega, show (uint.Z ai + 1 - (b + 1)).toNat = 0 by omega]
      rfl
    · rw [List.filter_cons_of_neg (by simp [hm, hb]), ih']
      rw [show (uint.Z ai + 1 - b).toNat = (uint.Z ai + 1 - (b + 1)).toNat + 1 by omega]
      rfl

/-- **The trace of a batch**: the states a run of `entriesStep` passes through. -/
theorem entriesStep_trace (c : w64) (cf : List EntryModel → w64) (ms : List EntryModel) (x x' : apply.ApplyKV)
    (h : entriesStep c cf ms x x') :
    ∃ xs : List apply.ApplyKV, xs.length = ms.length + 1 ∧ xs[0]? = some x ∧
      xs[ms.length]? = some x' ∧
      ∀ (n : Nat) (m : EntryModel) (y y' : apply.ApplyKV), ms[n]? = some m →
        xs[n]? = some y → xs[n + 1]? = some y' → batchStep c (cf (ms.take n)) m y y' := by
  induction ms generalizing x cf with
  | nil => simp only [entriesStep] at h; subst h; exact ⟨[x'], rfl, rfl, rfl, by simp⟩
  | cons m ms ih =>
    obtain ⟨x1, h1, hr⟩ := h
    obtain ⟨xs, hl, h0, hL, hs⟩ := ih (fun p => cf (m :: p)) x1 hr
    refine ⟨x :: xs, by simp [hl], rfl, by simpa using hL, ?_⟩
    intro n m' y y' hm hy hy'
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hy
      simp only [Nat.zero_add, List.getElem?_cons_succ, h0, Option.some.injEq] at hy'
      subst hm hy hy'; exact h1
    | succ n =>
      simp only [List.getElem?_cons_succ] at hm hy hy'
      exact hs n m' y y' hm hy hy'

-- The server's atomics' invariants' namespace `srvN`: `InvRequest.lean` (2026-10-13).

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (AR-9, 2026-12-02, the coordinator's decision, #50) **The consistent index's load supply**
(persistent), beside `loopOk`: the apply thread's state loaded (`stLoaded γ st = st`: `0` only at a
stored index `0`), or what a load of the stored pair `γ.m0` stores at any raft term: the pair a
committed entry of the cluster `cl` (`srvCIPair`) and the stored index the boot index (`bootIdx`,
which `boot_mint` gives the boot's last backend). A restart whose backend `recoverSnapshot` made
from the WAL's snapshot, with no backend file, starts unloaded (`k = 0`; Go's first load is the
apply loop's), with the supply; every load (`wp_ci_get`) takes it (`ciLoadSup_get`) and leaves the
state loaded. -/
def ciLoadSup (cl : Cluster) (γ : ApplyNames) (st : ApplyState) : IProp GF :=
  iprop(⌜stLoaded γ st = st⌝ ∨ □ (srvCIPair cl γ.m0.1 γ.m0.2 ∗ bootIdx γ.reg γ.dn γ.m0.1))

instance ciLoadSup_persistent (cl : Cluster) (γ : ApplyNames) (st : ApplyState) :
    Persistent (ciLoadSup (GF := GF) cl γ st) := by
  unfold ciLoadSup; infer_instance

/-- A loaded state has the supply. -/
theorem ciLoadSup_of_loaded (cl : Cluster) (γ : ApplyNames) (st : ApplyState) (h : stLoaded γ st = st) :
    ⊢ ciLoadSup (GF := GF) cl γ st := by
  iunfold ciLoadSup; ileft; ipureintro; exact h

/-- The supply depends on the state's index only. -/
theorem ciLoadSup_k (cl : Cluster) (γ : ApplyNames) (st st' : ApplyState) (h : st'.k = st.k) :
    ciLoadSup (GF := GF) cl γ st ⊢ ciLoadSup cl γ st' := by
  iunfold ciLoadSup
  iintro (%hl | #Hs)
  · ileft; ipureintro
    unfold stLoaded at hl ⊢
    rw [h]
    by_cases hk : st.k = W64 0
    · rw [if_pos hk] at hl ⊢
      have h1 := congrArg ApplyState.k hl
      simp only at h1
      rcases st' with ⟨k', p', e', pd'⟩
      simp only at h
      show ApplyState.mk γ.m0.1 p' e' pd' = ApplyState.mk k' p' e' pd'
      rw [h1, h]
    · rw [if_neg hk]
  · iright; iexact Hs

/-- **A load's supply** (`ci_get_au`'s, at the pair predicate `srvCIP cl γ.reg γ.dn`, at any raft
term `rt`): from `ciLoadSup`. -/
theorem ciLoadSup_get (cl : Cluster) (γ : ApplyNames) (st : ApplyState) (rt : w64) :
    ciLoadSup (GF := GF) cl γ st ⊢
      ⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ.reg γ.dn γ.m0.1 γ.m0.2 rt := by
  iunfold ciLoadSup
  iintro (%hl | ⟨#Hp, #Hb⟩)
  · ileft; ipureintro; exact stLoaded_self_k0 γ st hl
  · iright; imodintro; iunfold srvCIP; iframe Hp; iright; iexact Hb

-- The server's wait: `waitInv` (`InvRequest.lean`, the registry's contract, in `srvFieldsAt`);
-- the apply thread's reader of it, `waitOk` (`apply/Wait.lean`, in `srvApplyKV`).

/-- The server's atomic `s.lead` (the leader's id, which raft's goroutine stores; the apply
thread loads it in `isLeader`). -/
def srvLeadWrite (s : Loc) : IProp GF :=
  iprop(inv srvN (∃ v : w64, sync.atomic.ownUint64 (srvLeadAddr s) (DFrac.own 1) v))

instance (s : Loc) : Persistent (srvLeadWrite (GF := GF) s) := by
  unfold srvLeadWrite; infer_instance

/-- A reader need not know which cluster and member the cell records. -/
def srvLeadInv (s : Loc) : IProp GF :=
  iprop(∃ cl id, leadCell (srvLeadAddr s) cl id)

theorem leadCell_read (s : Loc) (cl : Cluster) (id : w64) :
    leadCell (GF := GF) (srvLeadAddr s) cl id ⊢ srvLeadInv s := by
  iintro H; unfold srvLeadInv; iexists cl, id; iexact H

/-- Only unrestricted writers may store arbitrary values. The Ready loop
supplies the matching election witness when updating a guarded cell. -/
def srvLeadSet (s : Loc) (v : w64) : IProp GF :=
  iprop(srvLeadWrite s ∨ ∃ cl id, leadCell (srvLeadAddr s) cl id ∗ leadSeen cl id v)

instance srvLeadInv_persistent (s : Loc) : Persistent (srvLeadInv (GF := GF) s) := by
  unfold srvLeadInv; infer_instance

/-- A reader slot of the server's logger lock `s.lgMu` (a `*sync.RWMutex` that is only ever
read-locked, around reading `s.lg`, which never changes: its invariant is `True`): Perennial's
`RWMutex` admits a bounded number of readers, so `RLock` needs a token, which the apply thread
holds (`Logger`). Not persistent. -/
def srvLgReader (s : Loc) : IProp GF :=
  iprop(∃ mu : Loc, srvLgMuAddr s ↦□ mu ∗ sync.ownRWMutex mu (fun _ => iprop(True)))

/-- **The server's logger is a zap logger** (persistent; premise fixes 6): `s.lg`, which never
changes, holds a logger as zap's constructors build it (`zapLoggerOk`; `NewServer` stores
`cfg.Logger`). What the family axioms that log through `s.Logger()` ask of `s`. -/
def srvLoggerOk (s : Loc) : IProp GF := iprop(∃ lg : Loc, srvLgAddr s ↦□ lg ∗ zapLoggerOk lg)

instance srvLoggerOk_persistent (s : Loc) : Persistent (srvLoggerOk (GF := GF) s) := by
  unfold srvLoggerOk; infer_instance

/-- The values of the server's fields the apply thread reads, and the post-lock hook. -/
structure SrvFields where
  lg : Loc
  w : GoInterface
  lessor : GoInterface
  hook : val
  firstCommit : Loc
  alarmStore : Loc
  cluster : Loc
  quota : w64
  lgMu : Loc
  memberID : w64
  electionTicks : w64
  tickMs : w64

/-- **The chain's witness and permit are persistent and timeless** (strict M1, 2026-11-05: what
the store invariant's builders need of them, `srvApi.writer_facts`; the server's `kvNx`/`crevOk`
are). -/
def envWitOk (E : apply.AEnv GF) : Prop :=
  (∀ l, Persistent (E.Nx l)) ∧ (∀ l, Timeless (E.Nx l)) ∧ (∀ c, Persistent (E.Cp c)) ∧
    (∀ c, Timeless (E.Cp c))

/-- The server's KV invariants (persistent; 2026-10-14, unit T1): the KV invariant, raft's
committed log's; and (M2's apply side, item 19) the KV names' compaction mode and retention the
server's. (Strict M1, 2026-11-05: the draft's `srvKVInvsA` without its ties of `E.kv`, `E.Nx`
and `E.Cp`, which name the KV model, `KVStoreApi.lean`'s `srvKVInvsA` adds them: the
tie `E.γ.cok = γr.kv.cok` and mvcc's permit invariant `crevPermIs` gone, their role the store
invariant's; the KV certificates' invariant `kvCertInvOff` kept, the server's own ghost state, which
the apply thread's `kvApplied` still carries (`kvStoreInvG` at the chain's witness `E.Nx` and
permit `E.Cp`, boxed: its persistence is the API's `persistent.law`); the store's backend's mode
gone, the API's backend always compacting.) (2026-11-06, the coordinator's decision: the draft's
tie of the witness, `E.Nx = kvNx γr`, as `kvNxOff`, which `InvRequest` now has: a reader's
`readWit_fire` turns the store's `E.Nx l` into a committed raft log.) (The lease-grant stage, B1,
2026-11-02) The KV names' lease mode the
environment's (`γr.kv.lm = E.lm`, X7 option (iii)). (Auth-lease S4 item 7b F4, last conjunct) The lessor-window
tie (`srvApi.winTieRes`: the tie, its token the apply thread's `E.Wt`, and the lessor's reader invariant), its free
markers' fact "not both raft's no-snapshot mode and lease grants" (`clusterNoSnap → E.lg = false`: a free marker is
pushed by the snapshot path, and, in a cluster that grants no lease, at the start, the apply thread then never opening
a window, `E.lg = false → E.win = none` being the applier's). -/
def srvKVInvsOff (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(kvInvOff γr.raft γr.kv ∗ kvCertInvOff γr.raft γr.kv ∗ srvRaftLogInv γr.raft ∗
    □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗
    ⌜γr.kv.cret = E.cret ∧ envWitOk E ∧ E.Cp = kvCpAt γr⌝ ∗
    ⌜E.Nx = kvNxOff γr.raft γr.kv⌝ ∗ ⌜γr.kv.lm = E.lm⌝ ∗
    srvApi.winTieRes E (clusterNoSnap γr.raft.raft.cl → E.lg = false))

instance srvKVInvs_persistent (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvKVInvsOff (GF := GF) E γr) := by
  unfold srvKVInvsOff; infer_instance

/-- The server's two atomics the apply thread stores (read by other goroutines): the applied
index, in its invariant with the ghost applied index and the applied logs (`srvAppliedInv`, the
request path's unit 4b; any value until then), and the term. -/
def srvAtomics (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvAppliedInv s E γr ∗
    inv srvN (∃ v : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) v) ∗
    srvKVInvsOff E γr)

instance srvAtomics_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvAtomics (GF := GF) s E γr) := by
  unfold srvAtomics; infer_instance

/-- The entries `ents` are modelled by `ms` (persistent). -/
def entriesAt (ents : List Loc) (ms : List EntryModel) : IProp GF :=
  iprop(⌜ents.length = ms.length⌝ ∗
    □ (∀ (n : Nat) (e : Loc) (m : EntryModel), ⌜ents[n]? = some e⌝ -∗ ⌜ms[n]? = some m⌝ -∗
      entryAt e m))

/-- A suffix of entries is modelled by the suffix of the models. -/
theorem entriesAt_drop (ents : List Loc) (ms : List EntryModel) (k : Nat) :
    entriesAt (GF := GF) ents ms ⊢ entriesAt (ents.drop k) (ms.drop k) := by
  iunfold entriesAt
  iintro ⟨%Hl, #H⟩
  isplitr
  · ipureintro; simp [Hl]
  imodintro
  iintro %n %e %m %He %Hm
  rw [List.getElem?_drop] at He Hm
  iapply H $$ %(k + n) %e %m %He %Hm

instance entriesAt_persistent (ents : List Loc) (ms : List EntryModel) :
    Persistent (entriesAt (GF := GF) ents ms) := by
  unfold entriesAt; infer_instance

/-- (D22 S-h, 2026-10-20; S-0's amendment) **The applied term after a batch** `es` applied from the
term `at0`: unchanged if no entry was applied, else the last applied entry's (`applyEntries`
sets `ep.appliedt` only for a non-empty batch). -/
def termAfter (at0 : w64) (es : List EntryModel) (at' : w64) : Prop :=
  (es = [] ∧ at' = at0) ∨ es.getLast?.map EntryModel.term = some at'

/-- (D22 S-h) **`at'` is the last term of the applied log `A`**, if any (`applyRes`'s). -/
def lastTermIs (A : List EntryModel) (at' : w64) : Prop :=
  A = [] ∨ A.getLast?.map EntryModel.term = some at'

theorem lastTermIs_append {A es : List EntryModel} {t t' : w64} (h1 : lastTermIs A t)
    (h2 : termAfter t es t') : lastTermIs (A ++ es) t' := by
  unfold lastTermIs termAfter at *
  rcases h2 with ⟨rfl, rfl⟩ | h2
  · simpa using h1
  · right
    rw [List.getLast?_append]
    cases hl : es.getLast? with
    | none => rw [hl] at h2; simp at h2
    | some e => rw [hl] at h2; simpa using h2

-- `resultOk ar` (the server's, until the apply package's unit 3): `apply.resultErrOk`
-- (`apply/InvUber.lean`), the same definition, which `apply.Apply`'s spec returns.

/-- (D19i part 1) `ep.confState`: `nil`, or a `*pb.ConfState` read-only for good (raft's
`ApplyConfChange` answer, or the start snapshot's), as `CreateSnapshot` reads it (persistent); (S1b
of `notes/bbolt-integration-plan.md`, 2026-11-17) of at most `storage.csIdMax` ids, as the backend
hooks keep it (`SetConfState`'s premise: what bounds the bytes their save puts). -/
def epCsOk (cs : Loc) : IProp GF :=
  iprop(⌜cs = null⌝ ∨ ∃ c : ConfStateM, csPts cs DFrac.discard c false ∗
    ⌜storage.csIdCount c ≤ storage.csIdMax⌝)

/-- (S1b) **The voters' conf state lists the voters only**: as many ids as voters. -/
theorem csIdCount_simple (c : ConfStateM) (cfg : GSet w64)
    (h : confStateIs c (Membership.simple cfg)) : storage.csIdCount c = GMap.size cfg := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  unfold storage.csIdCount
  rw [h1.length_eq, h2.length_eq, h3.length_eq, h4.length_eq]
  simp only [Membership.simple, GMap.length_elements, GMap.size_empty, Nat.add_zero]

/-- (S1b) The voters' conf state, at most `2 ^ 20` voters, fits the hooks' bound. -/
theorem csIdCount_simple_le (c : ConfStateM) (cfg : GSet w64)
    (h : confStateIs c (Membership.simple cfg)) (hs : GMap.size cfg ≤ 2 ^ 20) :
    storage.csIdCount c ≤ storage.csIdMax := by
  rw [csIdCount_simple c cfg h]; unfold storage.csIdMax; exact hs

instance epCsOk_persistent (cs : Loc) : Persistent (epCsOk (GF := GF) cs) := by
  unfold epCsOk; infer_instance

/-- A snapshot's conf state, read-only (`csOptA` at `□`), is a valid `ep.confState`. -/
theorem epCsOk_of_csOptA (p : Loc) (c : ConfStateM) (hc : storage.csIdCount c ≤ storage.csIdMax) :
    ⊢ csOptA (GF := GF) p DFrac.discard c -∗ epCsOk p := by
  iintro H
  iunfold csOptA at H
  iunfold epCsOk
  icases H with (⟨%Hn, -⟩ | #H | #H)
  · ileft; ipureintro; exact Hn
  · iright; iexists c; iframe H; ipureintro; exact hc
  · iright; iexists c
    isplitl [H]
    rotate_left
    · ipureintro; exact hc
    iunfold csPts at H
    icases H with ⟨%sv, %sl, %so, %sn, %pa, H⟩
    iNamed H
    iunfold csPts
    iexists sv, sl, so, sn, pa
    simp only [named]
    iframe HV Hv HL Hl HO Ho HN Hn HA cA Hpb
    ipureintro; exact ⟨Hnn, fun h => by cases h⟩

/-- (D19i part 1) `ep.confState`, the apply thread's: the field, and its value `epCsOk`. -/
def epConfState (ep cs : Loc) : IProp GF :=
  iprop(epConfStateAddr ep ↦ cs ∗ epCsOk cs)

/-- (2026-10-31, the snapshot track's S5) **`ep.confState` reports the voters** of the server's raft
names `γs` (persistent): a read-only conf state of the cluster's simple membership, raft's answer to
a validated conf change (`applyConfChange`; `epCsCfg` at the read names). -/
def epCsVoters (γs : ServerRaftNames) (cs : Loc) : IProp GF :=
  iprop(∃ c : ConfStateM, csPts cs DFrac.discard c false ∗
    ⌜confStateIs c (Membership.simple γs.raft.cfg)⌝)

instance epCsVoters_persistent (γs : ServerRaftNames) (cs : Loc) :
    Persistent (epCsVoters (GF := GF) γs cs) := by
  unfold epCsVoters; infer_instance

/-- (invariant **I-N**; member-start lead 14, 2026-12-12) **`ep.confState` reports the membership `M`** (persistent): a
read-only conf state of `M`, raft's answer to a validated conf change (`applyConfChange`): the applied members'
(`srvCCPre`'s `m'`), a prefix of the voters inside the bootstrap batch at a restart. `epCsVoters` at the voters. -/
def epCsIs (cs : Loc) (M : Membership) : IProp GF :=
  iprop(∃ c : ConfStateM, csPts cs DFrac.discard c false ∗ ⌜confStateIs c M⌝)

instance epCsIs_persistent (cs : Loc) (M : Membership) : Persistent (epCsIs (GF := GF) cs M) := by
  unfold epCsIs; infer_instance

/-- (I-N) `epCsVoters` is `epCsIs` at the voters' membership. -/
theorem epCsVoters_eq (γs : ServerRaftNames) (cs : Loc) :
    epCsVoters (GF := GF) γs cs = epCsIs cs (Membership.simple γs.raft.cfg) := rfl

/-- (invariant **I-N**; member-start lead 18, 2026-12-12, coordinator's ruling 2) **The conf state `cs` at index `i`
reports a certifiable membership** (persistent): a read-only conf state of a simple membership of ids `W`, not empty,
among the voters, and the voters once `γs.pre` and the first `i` entries after it cover the boot log. What a snapshot
at `i` needs of its conf state (`srv_snap_cert_lb`'s `hV`, `hsub`, `hfull`): the applied members' after a committed log
(`epCsCfg_snapOk`, `epCsAt_snap`), the voters' past the boot log (`epCsSnap_of_voters`). The replay window's boot
configuration (`epReplayCfg`) and the merged snapshot message's conf state. -/
def epCsSnap (γs : ServerRaftNames) (i : Nat) (cs : Loc) : IProp GF :=
  iprop(∃ W : GSet w64, epCsIs cs (Membership.simple W) ∗
    ⌜W ≠ ∅ ∧ W ⊆ γs.raft.cfg ∧ (γs.raft.boot.length ≤ γs.pre.length + i → W = γs.raft.cfg)⌝)

instance epCsSnap_persistent (γs : ServerRaftNames) (i : Nat) (cs : Loc) :
    Persistent (epCsSnap (GF := GF) γs i cs) := by
  unfold epCsSnap; infer_instance

/-- (I-N) The voters' conf state reports a certifiable membership at every index (the voters not empty). -/
theorem epCsSnap_of_voters (γs : ServerRaftNames) (i : Nat) (cs : Loc) (hcfg : γs.raft.cfg ≠ ∅) :
    epCsVoters (GF := GF) γs cs ⊢ epCsSnap γs i cs := by
  rw [epCsVoters_eq]
  iintro #H
  iunfold epCsSnap
  iexists γs.raft.cfg
  iframe H
  ipureintro
  exact ⟨hcfg, (GMap.elem_of_subseteq _ _).2 fun _ h => h, fun _ => rfl⟩

/-- (I-N) At a lower index the guard is weaker. -/
theorem epCsSnap_mono (γs : ServerRaftNames) (i j : Nat) (cs : Loc) (h : j ≤ i) :
    epCsSnap (GF := GF) γs i cs ⊢ epCsSnap γs j cs := by
  iintro #H
  iunfold epCsSnap at H
  icases H with ⟨%W, #HW, %hW⟩
  iunfold epCsSnap
  iexists W
  iframe HW
  ipureintro
  exact ⟨hW.1, hW.2.1, fun hb => hW.2.2 (by omega)⟩

/-- (I-N) The voters are not empty where a certifiable membership is reported. -/
theorem epCsSnap_cfg_ne (γs : ServerRaftNames) (i : Nat) (cs : Loc) :
    epCsSnap (GF := GF) γs i cs ⊢ ⌜γs.raft.cfg ≠ ∅⌝ := by
  iintro #H
  iunfold epCsSnap at H
  icases H with ⟨%W, -, %hW⟩
  ipureintro
  intro h0
  apply hW.1
  have hs := hW.2.1
  rw [h0] at hs
  exact GMap.set_eq fun x => ⟨fun hx => absurd ((GMap.elem_of_subseteq _ _).1 hs x hx) (GMap.not_elem_of_empty x),
    fun hx => absurd hx (GMap.not_elem_of_empty x)⟩

/-- (I-N) A reported conf state is not `nil`. -/
theorem epCsSnap_nn (γs : ServerRaftNames) (i : Nat) (cs : Loc) :
    epCsSnap (GF := GF) γs i cs ⊢ ⌜cs ≠ null⌝ := by
  iintro #H
  iunfold epCsSnap at H
  icases H with ⟨%W, #HW, -⟩
  iunfold epCsIs at HW
  icases HW with ⟨%c, #Hpts, -⟩
  iunfold csPts at Hpts
  iNamed Hpts
  ipureintro; exact Hnn

/-- The initial backend's configuration is available until the cursor reaches
its log length. Installing a later snapshot clears the pointer. (I-N; member-start lead 18) It reports a certifiable
membership at the log's end `base` (`epCsSnap`: the recovered boot prefix inside the boot batch at a restart; until
lead 18 the voters', `epCsVoters`, which such a restart refutes). -/
def epReplayCfg (ep : Loc) (γs : ServerRaftNames) (base cursor : Nat) : IProp GF :=
  iprop(∃ p : Loc, epReplayConfAddr ep ↦ p ∗ (⌜base ≤ cursor⌝ ∨ epCsSnap γs base p))

/-- (2026-10-31, S5; invariant **I-N**, member-start lead 15, 2026-12-12) **`ep.confState` after the applied log `L`**
(persistent; the apply loop's): nothing applied yet, or it reports the applied members' membership after `γs.pre ++ L`
from the generation's `k0` recovered boot members (`srvMemIds`): raft's answer to the last validated conf change. Past
the boot log the voters (`srvMemIds_cfg_inv`), inside the bootstrap batch at a restart the recovered prefix. (Until
lead 15 `epCsVoters` once `L ≠ []`, which a restart inside the bootstrap batch refutes.) -/
def epCsAt (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) : IProp GF :=
  iprop(⌜L = []⌝ ∨ epCsIs cs (Membership.simple (srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L))))

instance epCsAt_persistent (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) :
    Persistent (epCsAt (GF := GF) γs k0 L cs) := by
  unfold epCsAt; infer_instance

/-- (I-N) Raft's answer at the applied members' membership gives `epCsAt`. -/
theorem epCsAt_of_is (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) (M : Membership)
    (h : M = Membership.simple (srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L))) :
    epCsIs (GF := GF) cs M ⊢ epCsAt γs k0 L cs := by
  subst h; iintro #H; iunfold epCsAt; iright; iexact H

/-- (I-N) The voters' conf state is `epCsAt` where the applied members are the voters. -/
theorem epCsAt_of_voters (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc)
    (h : srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L) = γs.raft.cfg) :
    epCsVoters (GF := GF) γs cs ⊢ epCsAt γs k0 L cs := by
  rw [epCsVoters_eq]; exact epCsAt_of_is γs k0 L cs _ (by rw [h])

/-- (I-N) Past the empty log, where the applied members are the voters, `epCsAt` reports them. -/
theorem epCsAt_voters_of (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) (hL : L ≠ [])
    (h : srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L) = γs.raft.cfg) :
    epCsAt (GF := GF) γs k0 L cs ⊢ epCsVoters γs cs := by
  iintro #H
  iunfold epCsAt at H
  icases H with (%h' | #H)
  · exact absurd h' hL
  · rw [epCsVoters_eq, ← h]; iexact H

/-- (I-N) An entry that keeps the applied members' ids keeps `epCsAt`, past the empty log. -/
theorem epCsAt_snoc_same (γs : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (m : EntryModel) (cs : Loc)
    (hL : L ≠ [])
    (h : srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ (L ++ [m])) = srvMemIds (W64 0) γs.raft.boot k0 (γs.pre ++ L)) :
    epCsAt (GF := GF) γs k0 L cs ⊢ epCsAt γs k0 (L ++ [m]) cs := by
  iintro #H
  iunfold epCsAt at H
  icases H with (%h' | #H)
  · exact absurd h' hL
  · iunfold epCsAt; iright; rw [h]; iexact H

end defs

section defs_lc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! At `HeapGS HasLC.hasLC GF` (later credits), as the notifier `s.firstCommitInTerm`'s
predicate is (Perennial's channel specs are), and the apply package's. -/

/-- Only granting clusters can receive a nonempty expired slice. Authentication
is handled by the expiry worker at Start, independently of the lessor's guard. -/
def srvGrantGuard (lg _on : Bool) : w64 → IProp GF :=
  fun _ => iprop(⌜lg = true⌝)

instance srvGrantGuard_persistent (lg on : Bool) (id : w64) :
    Persistent (srvGrantGuard (GF := GF) lg on id) := by
  unfold srvGrantGuard; infer_instance

omit package_sem in
/-- A lease in the expired slice witnesses that grants are enabled. -/
theorem srvGrantGuard_expired (lg on : Bool) (ls : GoSlice) :
    lease.expiredLeases (srvGrantGuard (GF := GF) lg on) ls ⊢
      ⌜lg = true⌝ := by
  unfold lease.expiredLeases srvGrantGuard
  iintro ⟨%ps, %Hne, -, Hps⟩
  obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil Hne
  icases BigSepL.bigSepL_cons.1 $$ Hps with ⟨⟨-, %id, -, %Hg⟩, -⟩
  ipureintro; exact Hg

/-- (#90 S8c, pg70's step 3) At the server's pins, `Wg` of `id` from the server's (`srvWlg`). -/
theorem srvWPins_wg (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) :
    srvWPins (GF := GF) γk γl ∗ srvWlg γk γl id ε τ0 ⊢ lease.lessorWg γl id ε τ0 := by
  unfold srvWPins lease.lessorTimePins lease.lessorWg lease.lessorWvAt
  iintro ⟨#Hp, #Hw⟩
  icases Hp with ⟨⟨%γt, #Hpin, #Hsv⟩, -⟩
  iexists γt, (lease.wvPred (GF := GF) (srvWl γk) (srvWlp γk) (srvWlg γk))
  iframe Hpin Hsv
  isplitr
  · ipureintro; exact srv_wvLawT γk
  rw [show lease.wvPred (GF := GF) (srvWl γk) (srvWlp γk)
    (srvWlg γk) (2, γl, [id], ε, τ0) = srvWlg γk γl id ε τ0 from rfl]
  imodintro; iexact Hw

/-- (S5 step 5d, ledger 2026-12-10 pg23) At the server's pins, `Wp` of `id` from the server's (`srvWlp`). -/
theorem srvWPins_wp (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) :
    srvWPins (GF := GF) γk γl ∗ srvWlp γk γl id ε ⊢ lease.lessorWp γl id ε := by
  unfold srvWPins lease.lessorTimePins lease.lessorWp lease.lessorWvAt
  iintro ⟨#Hp, #Hw⟩
  icases Hp with ⟨⟨%γt, #Hpin, #Hsv⟩, -⟩
  iexists γt, (lease.wvPred (GF := GF) (srvWl γk) (srvWlp γk) (srvWlg γk))
  iframe Hpin Hsv
  isplitr
  · ipureintro; exact srv_wvLawT γk
  rw [show lease.wvPred (GF := GF) (srvWl γk) (srvWlp γk)
    (srvWlg γk) (1, γl, [id], ε, 0) = srvWlp γk γl id ε from rfl]
  imodintro; iexact Hw

/-- (#90 pg86, W4, ledger pg86) **`Promote`'s start pin's fact at the server's pins**: from the claim's promotion
record at `X` (in a revocable deployment), the new epoch's start recorded at or after `X` gives the lessor's record of
`srvWls` (`promoStartK`); trivially otherwise. What `leasePromote` gives `Promote`. -/
theorem srvWPins_promoStart (γk : KVNames) (γl : GName) (index : w64) (X : Rat) :
    srvWPins (GF := GF) γk γl ∗ (⌜¬ γk.lm = .revocable⌝ ∨ promoRecK γk index X γl) ⊢
      □ (∀ τs : Rat, ∀ ms : Int, lease.epochRec γl (uint.nat index) τs ms γk.lt.D -∗ ⌜X ≤ τs⌝ -∗
        lease.lessorWs γl (uint.nat index)) := by
  unfold srvWPins
  by_cases hrv : γk.lm = .revocable
  · have e : srvWls (GF := GF) γk γl (uint.nat index) = promoStartK γk γl (uint.nat index) := by
      unfold srvWls; rw [if_pos hrv]
    iintro ⟨⟨-, -, #Hsp⟩, #Hr⟩
    icases Hr with (%hn | #Hr)
    · iexfalso; ipureintro; exact hn hrv
    iintro !> %τs %ms #Hrec %hX
    iapply (lease.lessorWs_of_pin (GF := GF) γl (srvWls γk) (uint.nat index))
    iframe Hsp
    rw [e]
    iintro !>
    iunfold promoStartK
    iexists index, X
    iframe Hr
    isplitr
    · ipureintro; rfl
    iintro !> %_
    iexists τs, ms
    iframe Hrec
    ipureintro; exact hX
  · have e : srvWls (GF := GF) γk γl (uint.nat index) = iprop(True) := by
      unfold srvWls; rw [if_neg hrv]
    iintro ⟨⟨-, -, #Hsp⟩, -⟩
    iintro !> %τs %ms - %_
    iapply (lease.lessorWs_of_pin (GF := GF) γl (srvWls γk) (uint.nat index))
    iframe Hsp
    rw [e]
    iintro !>
    itrivial

/-- (S5 step 5d, ledger 2026-12-10 pg23) At the server's pins, `Wp` of each id of a list from the server's
(`srvWlp`) of each: `Promote`'s payload over the live list (`leasePromote`'s). -/
theorem srvWPins_wpL (γk : KVNames) (γl : GName) (ε : Nat) (L : List w64) :
    srvWPins (GF := GF) γk γl ∗ □ (∀ id : w64, ⌜id ∈ L⌝ -∗ srvWlp γk γl id ε) ⊢
      [∗list] id ∈ L, □ lease.lessorWp γl id ε := by
  refine (show _ ⊢ iprop(□ (srvWPins (GF := GF) γk γl ∗ ∀ id : w64, ⌜id ∈ L⌝ -∗ srvWlp γk γl id ε)) from ?_).trans ?_
  · iintro ⟨#Hp, #H⟩
    imodintro
    iframe Hp
    iexact H
  refine BigSepL.bigSepL_intro fun _ id hk => ?_
  iintro #H
  icases H with ⟨#Hp, #H⟩
  imodintro
  ihave #Hw := H $$ %id %(List.mem_of_getElem? hk)
  iapply srvWPins_wp γk γl id ε
  iframe Hp Hw

/-- (Lease stage B, #90 ruling 1, ledger 2026-12-08) **The apply thread's half of the lessor `l`'s epoch**, at `ε`
(exclusive): `l` is the real lessor at `lp`, of ghost name `γl` (`lease.lessorInv`), and the half `lease.epochHalf γl ε`.
It names its `γl` (`lessorOk`'s is existential, and nothing ties a lessor's location to one name), so `lessorOk`'s
`Promote` triple takes it whole and moves it to `ε + 1` (`lease.lessor.Promote.spec`; since r46 to the ghost `n > ε` it is given). (Ruling 1 (b)) With the server's
pins (`srvWPins`; the real `W`/`Wp` in a revocable deployment since pg23), from which the grant's payload `Wg`
(`srvLeLend`, trivial until S8). -/
def lessorEpoch (γk : KVNames) (l : GoInterface) (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ lp : Loc, ⌜l = lease.lessorIface lp⌝ ∗ lease.lessorInv lp γl ∗ lease.epochHalf γl ε ∗ srvWPins γk γl)

/-- (#90 r36, ledger 2026-12-09 r36) `lessorEpoch l γl ε` when the caller has one (`some (γl, ε)`), nothing otherwise:
what `lessorOk`'s `Demote` triple and `leaseDemote` lend. -/
def lessorEpochO (γk : KVNames) (l : GoInterface) : Option (GName × Nat) → IProp GF
  | none => iprop(True)
  | some (γl, ε) => lessorEpoch γk l γl ε

/-- `l` is a `lease.Lessor` whose `Promote` returns (in memory: no backend writes), on a thread
holding its token (`threadTok`, given back; prove-ps2-promote, 2026-11-21: the real `Promote`'s sort
and `Remaining()` borrow reader slots of the leases' `expiryMu` with its level 0); and
(2026-10-13, the request path's unit 4c: the server's `run`) whose `Demote` returns and whose
`ExpiredLeasesC` returns a channel of slices of expired leases under the server's grant guard
`srvGrantGuard lg on` (`lease.expiredLeases`). The lessor's `expiredC` at the server's guard
(`lease.lessorExpiredC`, D19n, the lease-grant plan's D1) is that (`lessorOk_of_lessorInv`). Until
D19n a bag with no logical content, which `run` passed to the names-only `revokeExpiredLeases`. A
trust-boundary contract (the lessor is names-only), derived of the real lessor
(`lessorOk_of_lessorInv`). The server's field predicates hold it at the environment's grant flag
and the deployment's auth setting (`E.lg`, `ρ.kv.au`; no-mode N3 m5a). (Lease timing S5 stage B, 2026-12-06, ledger "`lessorOk`: the
real lessor behind it") And the real lessor behind the interface, with its reader pool (`lease.lessorInv`,
`lease.lessorRdPool`): `revokeExpiredLease`'s `Lookup(id)` and `Remaining()`, which borrow a reader slot of
the lessor's lock and of the lease's with a thread token's level 0. (Lease stage B, #90 ruling 1, ledger 2026-12-08)
`Promote` takes the apply thread's half of the lessor's epoch (`lessorEpoch l γl ε`) and gives it back at `ε + 1`.
(Lease stage B step 4, #90 r21, ledger 2026-12-09) And a non-negative extension (`lease.lessor.Promote.spec`'s);
(#90 r41, ledger 2026-12-09 r41) at most `config.leaseDMax` (`lease.promoteDMax`; `leasePromote`'s `config.leaseD_range`).
(#90 r36, ledger 2026-12-09 r36) `Demote` lends the apply thread's epoch half when the caller has it (`lessorEpochO`),
and then that epoch ended (`lease.lessor.Demote.spec`'s `epochEnded`): what `applySnapshot` gives `Recover`.
(#90 r46, ledger 2026-12-09 r46) `Promote` moves the epoch to a ghost `n > ε` (the claim number), not `ε + 1`.
(S5 step 5b of the promise ghost, ledger 2026-12-10 pg7) `Promote` borrows a share of the lessor owner's live set
(`lease.leaseLiveList`, `lease.lessor.Promote.spec`'s). (S5 step 5d, ruling (a), ledger 2026-12-10 pg23; §3.3) And
`Wp` of each id of that share at the new epoch (`lease.lessorWp`, persistent), which the caller makes from the
server's pins (`srvWPins_wpL`). (S7c of the promise ghost, rulings #84 7602833783 (1) and 7603320159; ledger
2026-12-11 pg41, pg42) `Promote`'s reading check and record (`lease.lessor.Promote.spec`'s): a bound `X` real time has
reached (`lease.reachedBy X`) or a non-positive one, and, in the class `xS3`, the new epoch's start
recorded at or after it (`lease.epochRec`). (#90 pg86, W4, ledger pg86) And the caller's start pin's fact of the new
epoch from that record (`lease.lessorWs`; the server's from `srvWPins`, `srvWPins_ws`). -/
def lessorOk (γk : KVNames) (lg on : Bool) (l : GoInterface) : IProp GF :=
  iprop(∃ li : GoInterfaceOk, ⌜l = GoInterface.ok li⌝ ∗
    □ (∀ (d : w64) (γl : GName) (ε n : Nat) (q : Qp) (L : List w64) (X : Rat),
      {{ threadTok ∗ lessorEpoch γk l γl ε ∗ ⌜ε < n⌝ ∗ ⌜0 ≤ sint.Z d ∧ sint.Z d ≤ config.leaseDMax⌝ ∗
          lease.leaseLiveList γl q L ∗ ([∗list] id ∈ L, □ lease.lessorWp γl id n) ∗
          (lease.reachedBy X ∨ ⌜X ≤ 0⌝) ∗
          □ (∀ τs : Rat, ∀ ms : Int, lease.epochRec γl n τs ms (sint.Z d) -∗ ⌜X ≤ τs⌝ -∗ lease.lessorWs γl n) }}
        (App (Val #(methods li.ty go!"Promote" li.v)) (Val #d))
      {{ RET #(); threadTok ∗ lessorEpoch γk l γl n ∗ lease.leaseLiveList γl q L ∗
          (⌜lease.xS3⌝ -∗
            ∃ (τs : Rat) (ms D : Int), lease.epochRec γl n τs ms D ∗ ⌜X ≤ τs⌝) }}) ∗
    □ (∀ oγ : Option (GName × Nat), {{ lessorEpochO γk l oγ }} (App (Val #(methods li.ty go!"Demote" li.v)) (Val #()))
      {{ RET #(); lessorEpochO γk l oγ ∗ ∀ (γl : GName) (ε : Nat), ⌜oγ = some (γl, ε)⌝ -∗ lease.epochEnded γl ε }}) ∗
    □ ({{ True }} (App (Val #(methods li.ty go!"ExpiredLeasesC" li.v)) (Val #()))
      {{ (c : GoChan), RET #c; ∃ γc : ChanNames,
        isChanBag γc c (V := GoSlice) (lease.expiredLeases (srvGrantGuard lg on)) }}) ∗
    (∃ (lp : Loc) (γl : GName), ⌜li = interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty) #lp⌝ ∗
      lease.lessorInv lp γl ∗ lease.lessorRdPool γl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝))

instance lessorOk_persistent (γk : KVNames) (lg on : Bool) (l : GoInterface) :
    Persistent (lessorOk (GF := GF) γk lg on l) := by
  unfold lessorOk; infer_instance

/-- **The apply thread's right to `s.forceDiskSnapshot`** (D14i, 2026-10-17): what the applier's
`ForceSnapshot` takes (`apply.isSnapshotServer`, the environment's `E.FS`). -/
def srvFS (s : Loc) : IProp GF :=
  iprop(∃ f : Bool, structFieldRef EtcdServer go!"forceDiskSnapshot" s ↦ f)

/-- **The server's backend tie** (strict M1, 2026-11-05; the chain's `E.BkTie`, persistent): the
backend is the epoch's `B₀` (an epoch's environment is fixed: `applySnapshot` makes the next one,
`beSucc`). -/
def srvBkTie (B₀ : mvcc.KBReal) (B : mvcc.KBReal) : IProp GF := iprop(⌜B = B₀⌝)

/-- **A backend's key** (strict M1, 2026-11-05): what the ghost variable `E.γbe` of the server's
current backend records (until then mvcc's `KBReal`, countable; a `mvcc.KBReal`'s parameters hold
functions, so its value is the backend's names and location). -/
def bkKey (B : mvcc.KBReal) : backend.BNames × Loc := (B.γB, B.be)

instance srvBkTie_persistent (B₀ B : mvcc.KBReal) : Persistent (srvBkTie (GF := GF) B₀ B) := by
  unfold srvBkTie; infer_instance

/-- **The resources the consistent index reads under** (D14i): the apply protocol's state, not
pending and loaded (`stLoaded γ st = st`: `ConsistentIndex` gives it back unchanged; D22 receiver
epochs, S8d, 2026-10-26: until then any state, false after a snapshot, whose `γ.m0.1` is not 0),
with the backend's owner share (`applyBackend`), as `wp_ci_get` takes them, and the value it
returns there (`ciEff γ st.k`; C1's A2, 2026-10-28); the environment's `E.ciC`. (keepfix (c) step 1,
2026-11-28) With the apply thread's mirror of the raft term field, which `wp_ci_get` takes and gives back. -/
def srvCiC (γ : ApplyNames) (ci : Loc) (C : IProp GF) (x : w64) : Prop :=
  ∃ (q : Qp) (st : ApplyState) (b : GoInterface) (rt : w64),
    C = iprop(applyThreadQ γ q st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt) ∧ st.pending = false ∧
      stLoaded γ st = st ∧ x = ciEff γ st.k

/-- The real backend `be` as the server's `s.be` holds it. -/
abbrev srvBeIface (be : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be

/-- **The location tie `ci.be = s.be`** (I-L; D67 layer 4b, ledger 472857eec67, D67 lead 9): the consistent index's
backend `b` (`applyBackend γ ci b`) is the server's backend, the one the environment's tie `E.BkTie` pins. Pure: set
where Go sets both fields (`NewServer*`'s `ci.SetBackend(be)` with `s.be = be`, `applySnapshot`'s swap), carried beside
`applyBackend`; what the post-lock hook's producer (`hookSpec_run`) needs to lend the batch lock holder's read at
`b`'s backend. -/
def srvBeTie (E : apply.AEnv GF) (b : GoInterface) : Prop :=
  ∀ d : mvcc.KBReal, E.BkTie = srvBkTie d → b = srvBeIface d.be

/-- **What a reader of `s.be` knows of the backend `d`** (persistent; D22 receiver epochs, S7b,
2026-10-23): its contract at the store's late-bound writer resource and some hooks' resource
(`backend.isBackend`), what the storage-version monitor writes it through. True of every backend
the server ever holds, so it is kept in `s.bemu`'s lock invariant with the field (`bemuP`). (The
backend-model predicate stage, part 2, 2026-12-05) And its hook values' bit at `true` (`hvV`: every
open is of data holding the protocol's meta keys, `KBReal_hvWfD_of_metaIs`), what `StorageVersion`'s
read of the consistent index and term needs; and the backend's pool of reader slots (`rdPool`,
persistent), from which a reader of `s.bemu` checks out its slot with its thread token. (mrm-noax,
2026-12-05, coordinator-E #50 7433436655) With the members buckets never claimed (`backend.rbNoClaim`, persistent:
every write to them goes through the batch transaction, so no Go code needs their claim) and in its table: what
`MustReadMembersFromBackend`'s read takes (`ValidateConfigurationChange`'s, `Recover`'s). -/
def srvBeRO (d : mvcc.KBReal) : IProp GF :=
  iprop(∃ (gx : GName) (Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
    backend.isBackend d.γB d.P (mvccW gx) Pk d.be Pr ∗
    backend.hvV d.γB true ∗ backend.rdPool d.γB d.P d.be ∗
    backend.rbNoClaim d.γB d.P membership.memberBkts ∗
    ⌜d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI⌝ ∗ ⌜ciKeys d.P⌝)

/-- The apply thread's reader pool holds the backend's (persistent) pool of reader slots. -/
theorem bkRPool_rdPool (γ : backend.BNames) (P : backend.BParams) (b : Loc) :
    backend.bkRPool (GF := GF) γ P b ⊢ backend.bkRPool γ P b ∗ backend.rdPool γ P b := by
  unfold backend.bkRPool
  iintro ⟨#Hp, Hs⟩
  isplitl [Hs]
  · isplitr
    · iexact Hp
    · iexact Hs
  · iexact Hp

instance srvBeRO_persistent (d : mvcc.KBReal) : Persistent (srvBeRO (GF := GF) d) := by
  unfold srvBeRO; infer_instance

/-- (#92 row 6b-1, ledger 2026-12-19 "row 6 stage 6b-1") **The namespace of the server's defragmentation cell.** -/
def srvDfN : Namespace := nroot .@ "srvDefrag"

/-- (#92 row 6b-1) **The server's defragmentation cell, closed to defragmentation** (persistent): the cell's quarter of
the current backend's ghost variable `γbe`, at the current backend. What every `NewServer*` allocates at `bemu`'s
`init_RWMutex` in 6b-1 (crash mode keeps it until 6d); `applySnapshot`'s swap takes the quarter and puts it back at
the new backend. The cell open to defragmentation, `srvDfCell` (`SrvDfCell.lean`), comes to plain mode in 6b-2. -/
def srvDfOff (γbe : GName) : IProp GF :=
  inv srvDfN iprop(∃ d : mvcc.KBReal, dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey d))

instance srvDfOff_persistent (γbe : GName) : Persistent (srvDfOff (GF := GF) γbe) := by
  unfold srvDfOff; infer_instance

/-- (#92 row 6b-1) **The closed cell, allocated** from the cell's quarter of `γbe`. -/
theorem srvDfOff_alloc (γbe : GName) (d : mvcc.KBReal) (Eu : CoPset) :
    dghostVar (GF := GF) γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ={Eu}=∗ srvDfOff γbe := by
  iintro Hg
  unfold srvDfOff
  imod inv_alloc srvDfN Eu iprop(∃ d : mvcc.KBReal, dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey d))
    $$ [Hg] with #Hi
  · inext; iexists d; iexact Hg
  imodintro; iexact Hi

/-- `s.bemu`'s lock invariant at fraction `q`: `s.be` at half the fraction, holding the real
backend `d`, the current backend's ghost variable `γbe` at `d` at half the fraction, and
`d`'s persistent facts (`srvBeRO`). (D22 receiver epochs, S7b, 2026-10-23: the other half of `s.be`
and a quarter of `γbe` are the apply thread's, `srvBeOwn`, a quarter of `γbe` the write budget's,
`srvWTPool`; `applySnapshot` holds all of them to swap the backend. Until then (D19i part 2) the
other half of `s.be` was `↦□`, `NewServer`'s, so the backend was known for good, which
`applySnapshot`'s store refutes.) (Strict M1, 2026-11-06: the backend a `mvcc.KBReal`, the ghost
variable at its key `bkKey d`, as `srvBeOwn`.) (2026-12-05, `/version`'s item 1, coordinator-E #85 7428312886 and
7434353006) And `d`'s open share at the fraction (`bOpen d.γB (QpMul q rdOpen)`, one of the backend's pool's shares,
`bkRPool_intro`'s), for a reader's read transaction (`StorageVersion`'s, stage C); or, once `Cleanup` closed `d`
under the write side, the closed case: the live flag `γlv` at `true` (persistent), which a part of the flag at
`false` refutes (the apply thread holds it whole until the stop, `srvBeOwn`; stage C lends parts to `StorageVersion`'s
callers). The option B of coordinator-E's #85 7434609142. (#92 row 6b-1, ledger 2026-12-19 "row 6 stage 6b-1") The
ghost variable at a quarter of the fraction (until then half): the other quarter is the server's defragmentation
cell's. The snapshot writer retains the cell handle separately. -/
def bemuP (s : Loc) (γbe γlv : GName) (q : Qp) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, srvBeAddr s ↦{DFrac.own q.half} srvBeIface d.be ∗
    dghostVar γbe (DFrac.own q.half.half) (bkKey d) ∗ srvBeRO d ∗
    (backend.bOpen d.γB (QpMul q backend.rdOpen) ∨ dghostVar γlv DFrac.discard true))

/-- **A reader slot of `s.bemu`** at its lock invariant over the current backend's ghost variable
`γbe` (D22 receiver epochs, S7b: the apply thread's, for `Backend` and, for `applySnapshot`, the
lock's write side; the storage-version monitor's, `srvSVRes`). (2026-12-05) And the live flag `γlv`. -/
def srvBemuReaderAt (s : Loc) (γbe γlv : GName) : IProp GF :=
  sync.ownRWMutex (srvBemuAddr s) (bemuP s γbe γlv)

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The server's lease-primary facts**
(persistent): the claim fields at the claim ghost `γcl` (`srvLeaseClaimInv`), the confirmation fields
(`srvLeaseConfInv`), the lessor (`lessorOk` at the grant flag `lg` and some auth setting `on`: since the no-mode
N3 m5a the server's fields hold it at the deployment's `ρ.kv.au`, which the environment does not name), the member
id and the leader-check fields: what `ApplyLeasePrimary` reads beside the backend. -/
def srvLeaseFacts (s : Loc) (γk : KVNames) (γcl : GName) (lg : Bool) : IProp GF :=
  iprop(∃ (l : GoInterface) (id : w64) (on : Bool), srvLeaseClaimInv s γcl γk ∗ srvLeaseConfInv γk s ∗
    srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l ∗ srvMemberIDAddr s ↦□ id ∗ srvLeadInv s)

instance srvLeaseFacts_persistent (s : Loc) (γk : KVNames) (γcl : GName) (lg : Bool) :
    Persistent (srvLeaseFacts (GF := GF) s γk γcl lg) := by
  unfold srvLeaseFacts; infer_instance

/-- (the claim tie's ghost) **The server's lease-primary resource at the backend `B`** (the environment's
`E.LR`, `srvLpFix`; what `apply.lrOwn` lends the `LeasePrimaryApplier`'s methods): the lease-primary facts, the
apply thread's reader slot of `s.bemu` (`s.Backend()`), its thread token (the lessor's `Promote`) and its quarter
of the current backend's ghost variable `γbe` at `B`'s key (`srvBeOwn`'s, which ties `s.Backend()` to `B`). -/
def srvLR (s : Loc) (γk : KVNames) (γcl γbe γlv : GName) (lg : Bool) (B : mvcc.KBReal) : IProp GF :=
  iprop(srvLeaseFacts s γk γcl lg ∗ srvBemuReaderAt s γbe γlv ∗ threadTok ∗
    dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey B))

/-- The apply thread can hold the spender directly or through crash recovery. -/
abbrev LeaseSpenderRow (GF : BundledGFunctors) := KVNames → w64 → GName → Nat → IProp GF

/-- (Lease stage B, #90 ruling 1, ledger 2026-12-08) **The apply thread's half of the server's lessor's epoch**: the
lessor field `l` and `lessorEpoch l γl ε` at some `ε`, at the lessor's name `γl`; the server's `E.LE` at the store's lessor
name `mvcc.api.mvccLeases E.γ` (`srvLpFix`: the name `isApplyLessor`'s clauses use), which the apply thread keeps in its
`apply.claimHalf`. (#90 r46, ledger 2026-12-09 r46) With the lessor's reader pool at that name (`lease.lessorRdPool`),
which `leasePromote` puts in the own claim's tie (`claimMineTie`) for `revokeExpiredLease`. (#90 r47, ledger 2026-12-09
r47) At the apply thread's latest claim `c` (`apply.claimHalf`'s), which bounds the epoch: `ε ≤ uint.nat c` (a promotion
happens at a claim and raises the epoch to it, `Demote` keeps it, claims only grow, a restart starts at `0`), so that
`ApplyLeasePrimary`'s promotion at the next claim `c + 1` raises the epoch to exactly that claim.
(S5c of the promise ghost, ledger 2026-12-10 pg19; `notes/lease-promise-ghost-s5c.md` §3.3, S6 §3.1 guarded) In a
revocable deployment, the epoch ended or primary at the claim `c` with a committed prefix through its entry, and the
apply thread's spender row (`spRow`, of the member in `memberID`), its floor at most the claim. (#90 pg56, 5e text 2′,
coordinator-E #84 7606839405) The primary arm also holds the epoch's `eo` record, the claim's promotion record `τp`, and,
under `xS3` (S7c's guard), the epoch's record at a time at least `τp`: `leasePromote`'s post. -/
def srvLessorEpochAt (row : LeaseSpenderRow GF) (s : Loc) (γk : KVNames) (γl : GName) (c : w64) : IProp GF :=
  iprop(∃ (l : GoInterface) (ε : Nat), srvLessorAddr s ↦□ l ∗ lessorEpoch γk l γl ε ∗ lease.lessorRdPool γl ∗
    ⌜ε ≤ uint.nat c⌝ ∗
    (⌜γk.lm = .revocable⌝ -∗
      -- (S5) the epoch is ended, or primary at the claim `c` with the prefix through its entry
      -- (#90 pg56, text 2′, #84 7606839405) with its `eo` record and its promotion record, and (guarded) the epoch's
      -- record at least as late as the promotion (`leasePromote`'s post)
      (lease.epochEnded γl ε ∨ ⌜ε = uint.nat c⌝ ∗ ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        (∃ τp : Rat, promoRecK γk c τp γl ∗
          (⌜lease.xS3⌝ -∗
            ∃ (τs : Rat) (ms D : Int), lease.epochRec γl ε τs ms D ∗ ⌜τp ≤ τs⌝)) ∗
        ∃ Pc : List EntryModel, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc ε⌝) ∗
      -- (S6) the apply thread's spender row, its floor at most the claim
      ∃ (mid : w64) (γa : GName) (f : Nat), srvMemberIDAddr s ↦□ mid ∗ row γk mid γa f ∗ ⌜f ≤ uint.nat c⌝))

def srvLessorEpoch (s : Loc) (γk : KVNames) (γl : GName) (c : w64) : IProp GF :=
  srvLessorEpochAt spRow s γk γl c

def promoteReceipt (γk : KVNames) (γl : GName) (c : Nat) : IProp GF :=
  iprop(c ↪[γk.lt.eo]□ (some γl : Option GName) ∗
    ∃ (k : w64) (τp : Rat), ⌜uint.nat k = c⌝ ∗ promoRecK γk k τp γl ∗ realTimeLbK γk τp ∗
      leasetiming.clockTieX γk)

def promoteInput (recorded : Bool) (γk : KVNames) (mid : w64) (γa γl : GName) (f c : Nat) : IProp GF :=
  if recorded then promoteReceipt γk γl c else iprop(spRow γk mid γa f ∗ ⌜f < c⌝)

def promoteOutput (recorded : Bool) (γk : KVNames) (mid : w64) (γa : GName) (c : Nat) : IProp GF :=
  if recorded then iprop(True) else spRow γk mid γa c

def primaryForce (recorded : Bool) (row : LeaseSpenderRow GF) (k : KVNames) (mid c : w64)
    (γl : GName) (d : mvcc.KBReal) (Post : IProp GF) : IProp GF :=
  iprop(Post -∗ ∃ (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (Hk : backend.Data → IProp GF) (X : IProp GF) (Y : backend.Data → IProp GF),
      backend.isBackendS d.γB d.P W Pk Pkh Sv d.be Pr Hk ∗ X ∗
      backend.commitReqD d.γB d.P Pk Pkh Sv d.be X Y Pr Hk ∗
      ∀ D, Y D -∗ backend.bSynced d.γB D -∗ ∀ (a : GName) (f : Nat),
        (⌜k.lm = .revocable⌝ -∗ row k mid a f ∗ ⌜f < uint.nat c⌝) -∗ |NC={⊤}=>
          Post ∗ (⌜k.lm = .revocable⌝ -∗ promoteInput recorded k mid a γl f (uint.nat c)) ∗
          (⌜k.lm = .revocable⌝ -∗ promoteOutput recorded k mid a (uint.nat c) -∗ row k mid a (uint.nat c)))

/-- During one generation the member's row stays with the lessor across
backend swaps. The ordinary, non-crash handler spends directly at promotion. -/
def srvRowOf (r : Option (w64 → GName → Nat → IProp GF)) : LeaseSpenderRow GF :=
  match r with
  | none => spRow
  | some row => fun _ => row

def srvLPForce (s : Loc) (k : KVNames) (γl : GName) (r : Option (w64 → GName → Nat → IProp GF)) :
    w64 → w64 → mvcc.KBReal → IProp GF → IProp GF :=
  match r with
  | none => fun _ _ _ _ => iprop(True)
  | some row => fun mid c B Post =>
      iprop(srvMemberIDAddr s ↦□ mid -∗ primaryForce true (fun _ => row) k mid c γl B Post)

/-- (the claim tie's ghost) **The environment's lease-primary resource is the server's** (`srvEnvOk`'s); (lease stage
B, ruling 1, ledger 2026-12-08) and its lessor-epoch resource (`E.LE`, in `apply.claimHalf`) the server's
`srvLessorEpoch` at the store's lessor name; (S5c of the promise ghost, ledger 2026-12-10 pg19) and its claim evidence
(`E.LPEv`, in `apply.lpOk`) the server's `srvLPEv`; (#90 pg57 (3), ledger 2026-12-11 pg57) and its lessor's minimum
TTL (`E.mt`, `isApplyLessor`'s) the cluster's `γk.lt.mt`; (#90 S8c, 5e texts 3/4′, (B)) and its grant evidence
(`E.GrantEv`, `E.GrantTtlEv`, `apply.grantEv`'s) the server's `srvGrantEv`, `srvGrantTtlEv`. A tuple, so that a literal
environment proves it by `rfl`. -/
def srvLpFix (s : Loc) (γk : KVNames) (E : apply.AEnv GF) : Prop :=
  (E.LR, E.LE, E.LPEv, E.GrantEv, E.GrantTtlEv, E.mt, E.lpForce) =
    (srvLR s γk E.γcl E.γbe E.γlv E.lg, srvLessorEpochAt (srvRowOf E.lpRow) s γk (mvcc.api.mvccLeases E.γ), srvLPEv γk E.lg,
      srvGrantEv γk, srvGrantTtlEv γk, γk.lt.mt,
      srvLPForce s γk (mvcc.api.mvccLeases E.γ) E.lpRow)

/-- `srvLessorEpoch` from the lessor field, the lessor's invariant and its epoch half, at a claim `c` at least the
epoch; (S5c, ledger 2026-12-10 pg19) in a revocable deployment with the epoch ended (`NewLessor`'s at `0`) and the
member's spender row below the claim (the registration's, `kvInv_spRegisterW`). -/
theorem srvLessorEpoch_introAt (row : LeaseSpenderRow GF) (s lp : Loc) (γk : KVNames) (γl : GName) (ε : Nat) (c : w64) (hc : ε ≤ uint.nat c) :
    srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorInv (GF := GF) lp γl ∗ lease.epochHalf γl ε ∗
      srvWPins γk γl ∗ lease.lessorRdPool γl ∗ lease.epochEnded γl ε ∗
      (⌜γk.lm = .revocable⌝ -∗ ∃ (mid : w64) (γa : GName) (f : Nat), srvMemberIDAddr s ↦□ mid ∗ row γk mid γa f ∗
        ⌜f ≤ uint.nat c⌝) ⊢ srvLessorEpochAt row s γk γl c := by
  iintro ⟨#Hl, #Hinv, Heh, #Hpins, #Hpool, #Hee, Hrow⟩
  iunfold srvLessorEpochAt
  iexists lease.lessorIface lp, ε
  iframe Hl Hpool
  isplitl [Heh]
  · iunfold lessorEpoch
    iexists lp
    iframe Hinv Heh Hpins
    ipureintro; rfl
  isplitr
  · ipureintro; exact hc
  iintro %hlm
  ihave Hr := Hrow $$ %hlm
  isplitl []
  · ileft; iexact Hee
  iexact Hr

theorem srvLessorEpoch_intro (s lp : Loc) (γk : KVNames) (γl : GName) (ε : Nat) (c : w64) (hc : ε ≤ uint.nat c) :
    srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorInv (GF := GF) lp γl ∗ lease.epochHalf γl ε ∗
      srvWPins γk γl ∗ lease.lessorRdPool γl ∗ lease.epochEnded γl ε ∗
      (⌜γk.lm = .revocable⌝ -∗ ∃ (mid : w64) (γa : GName) (f : Nat), srvMemberIDAddr s ↦□ mid ∗ spRow γk mid γa f ∗
        ⌜f ≤ uint.nat c⌝) ⊢ srvLessorEpoch s γk γl c :=
  srvLessorEpoch_introAt spRow s lp γk γl ε c hc

/-- (Ruling 1 (b)) **The server's lessor-epoch resource lends its half** (`apply.leLend`'s body at `srvLessorEpoch`): the
half at its epoch, `Wg` of every id there (`srvWPins_wg`), and back from the half at that epoch (#90 r47: which keeps
the claim's bound). (#90 S8c, 3′ and (B′), ledger pg68/pg70 reading 2) The payload in the primary arm, from a grant's
evidence (`srvGrantEv` at the claim, which is the epoch there: with the arm's `eo` record, `srvWlg`), and, from the lessor's TTL pin (a premise: the conjunct
is outside the epoch), the TTL record of every grant's TTL evidence (`srvGrantTtlEv`). (#90 pg89, ledger pg88 T4,
coordinator-E #84 7617283391) The payload at the evidence's stamp `τ0`, an update: real time past it
(`srvGrantEv`'s `realTimeLbK`) is the lessor's `reachedBy τ0` through the clock mirror (`reachedBy_of_lbK`, a
premise: the KV invariant's, in a revocable deployment); `τ0 := 0` outside one. -/
theorem srvLeLendAt (row : LeaseSpenderRow GF) (s : Loc) (γk : KVNames) (γl : GName) :
    lease.lessorTtlPin (GF := GF) γl (srvWlt γk) ∗ (⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieX γk) ⊢
      □ (∀ c : w64, srvLessorEpochAt (GF := GF) row s γk γl c -∗ ∃ ε : Nat, lease.epochHalf γl ε ∗
        (lease.epochEnded γl ε ∨ □ (∀ id : w64, srvGrantEv γk id (uint.nat c) ={⊤}=∗ ∃ τ0 : Rat,
          (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗ □ lease.lessorWg γl id ε τ0)) ∗
        (lease.epochHalf γl ε -∗ srvLessorEpochAt row s γk γl c)) ∗
      □ (∀ id : w64, ∀ ttl : w64, srvGrantTtlEv γk id ttl -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL γk.lt.mt ttl))) := by
  iintro ⟨#Hpin, #Hck⟩
  isplitl []
  rotate_left
  · iintro !> %id %ttl #Hev
    iapply ttlRec_of_grantTtlEv γk γl id ttl
    iframe Hpin Hev
  iintro !> %c Hse
  iunfold srvLessorEpochAt at Hse
  icases Hse with ⟨%l, %ε, #Hl, Hep, #Hpool, %Hc, Hrv⟩
  iunfold lessorEpoch at Hep
  icases Hep with ⟨%lp, %Hlp, #Hinv, Heh, #Hpins⟩
  by_cases hrv : γk.lm = .revocable
  · -- (pg70's step 3) the arm from `srvLessorEpoch`'s revocable conjunct: the ended arm, or the primary arm's `ε = c`
    -- and `eo` record, with which a grant's evidence is `srvWlg`
    ihave Hr := Hrv $$ %hrv
    icases Hr with ⟨Harm, Hrow⟩
    icases Harm with (#Hend | ⟨%he, #Heo, Hpr, %Pc, #HPc, %hPc⟩)
    · iexists ε
      iframe Heh
      isplitl []
      · ileft; iexact Hend
      iintro Heh'
      iunfold srvLessorEpochAt
      iexists l, ε
      iframe Hl Hpool
      isplitl [Heh']
      · iunfold lessorEpoch
        iexists lp
        iframe Hinv Heh' Hpins
        ipureintro; exact Hlp
      isplitr
      · ipureintro; exact Hc
      iintro %_
      iframe Hrow
      ileft; iexact Hend
    · have hne : ε ≠ 0 := by
        obtain ⟨_, _, _, h2⟩ := hPc.2
        omega
      subst he
      iexists (uint.nat c)
      iframe Heh
      isplitl []
      · iright
        iintro !> %id #Hge
        ihave ⟨%τ0, #Hlb, #Hwl⟩ := srvWlg_of_grantEv γk γl id (uint.nat c) hrv hne $$ [$Heo $Hge]
        ihave #Hx := Hck $$ %hrv
        imod (reachedBy_of_lbK γk ⊤ (fun _ _ => CoPset.mem_full) τ0) $$ Hx Hlb with #Hrb
        imodintro
        iexists τ0
        isplitl []
        · ileft; iexact Hrb
        imodintro
        iapply srvWPins_wg γk γl id (uint.nat c) τ0
        iframe Hpins Hwl
      iintro Heh'
      iunfold srvLessorEpochAt
      iexists l, (uint.nat c)
      iframe Hl Hpool
      isplitl [Heh']
      · iunfold lessorEpoch
        iexists lp
        iframe Hinv Heh' Hpins
        ipureintro; exact Hlp
      isplitr
      · ipureintro; exact Hc
      iintro %_
      iframe Hrow
      iright
      iframe Heo Hpr
      isplitr
      · ipureintro; rfl
      iexists Pc
      iframe HPc
      ipureintro; exact hPc
  · iexists ε
    iframe Heh
    isplitr
    · iright
      iintro !> %id -
      imodintro
      iexists 0
      isplitl []
      · iright; ipureintro; exact Rat.le_refl
      imodintro
      iapply srvWPins_wg γk γl id ε 0
      iframe Hpins
      iapply srvWlg_nonRev γk γl id ε 0 hrv iprop(True)
      try (ipureintro; trivial)
    iintro Heh'
    iunfold srvLessorEpochAt
    iexists l, ε
    iframe Hl Hpool Hrv
    isplitl
    · iunfold lessorEpoch
      iexists lp
      iframe Hinv Heh' Hpins
      ipureintro; exact Hlp
    · ipureintro; exact Hc

theorem srvLeLend (s : Loc) (γk : KVNames) (γl : GName) :
    lease.lessorTtlPin (GF := GF) γl (srvWlt γk) ∗ (⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieX γk) ⊢
      □ (∀ c : w64, srvLessorEpoch (GF := GF) s γk γl c -∗ ∃ ε : Nat, lease.epochHalf γl ε ∗
        (lease.epochEnded γl ε ∨ □ (∀ id : w64, srvGrantEv γk id (uint.nat c) ={⊤}=∗ ∃ τ0 : Rat,
          (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗ □ lease.lessorWg γl id ε τ0)) ∗
        (lease.epochHalf γl ε -∗ srvLessorEpoch s γk γl c)) ∗
      □ (∀ id : w64, ∀ ttl : w64, srvGrantTtlEv γk id ttl -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL γk.lt.mt ttl))) :=
  srvLeLendAt spRow s γk γl

/-- (#90 S8c, ledger pg70 reading 2) **The server's lessor-epoch resource holds the lessor's TTL pin** (its `srvWPins`'). -/
theorem srvLessorEpoch_ttlPinAt (row : LeaseSpenderRow GF) (s : Loc) (γk : KVNames) (γl : GName) (c : w64) :
    srvLessorEpochAt (GF := GF) row s γk γl c ⊢ srvLessorEpochAt row s γk γl c ∗ lease.lessorTtlPin γl (srvWlt γk) := by
  iintro Hse
  iunfold srvLessorEpochAt at Hse
  icases Hse with ⟨%l, %ε, #Hl, Hep, #Hpool, %Hc, Hrv⟩
  iunfold lessorEpoch at Hep
  icases Hep with ⟨%lp, %Hlp, #Hinv, Heh, #Hpins⟩
  ihave #Hpins2 := Hpins
  icases Hpins2 with ⟨-, #Ht, -⟩
  iframe Ht
  iunfold srvLessorEpochAt
  iexists l, ε
  iframe Hl Hpool Hrv
  isplitl
  · iunfold lessorEpoch
    iexists lp
    iframe Hinv Heh Hpins
    ipureintro; exact Hlp
  · ipureintro; exact Hc

theorem srvLessorEpoch_ttlPin (s : Loc) (γk : KVNames) (γl : GName) (c : w64) :
    srvLessorEpoch (GF := GF) s γk γl c ⊢ srvLessorEpoch s γk γl c ∗ lease.lessorTtlPin γl (srvWlt γk) :=
  srvLessorEpoch_ttlPinAt spRow s γk γl c

theorem srvLpFix.lr {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.LR = srvLR s γk E.γcl E.γbe E.γlv E.lg :=
  (Prod.mk.inj h).1

theorem srvLpFix.le {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.LE = srvLessorEpochAt (srvRowOf E.lpRow) s γk (mvcc.api.mvccLeases E.γ) :=
  (Prod.mk.inj (Prod.mk.inj h).2).1

/-- (S5c of the promise ghost, ledger 2026-12-10 pg19) A server environment's claim evidence is the server's. -/
theorem srvLpFix.lpev {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.LPEv = srvLPEv γk E.lg :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1

/-- (#90 S8c) A server environment's grant evidence is the server's. -/
theorem srvLpFix.gev {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.GrantEv = srvGrantEv γk :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1

/-- (#90 S8c) A server environment's grant TTL evidence is the server's. -/
theorem srvLpFix.gtev {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.GrantTtlEv = srvGrantTtlEv γk :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2).1

/-- (#90 pg57 (3)) A server environment's lessor minimum TTL is the cluster's. -/
theorem srvLpFix.mt {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.mt = γk.lt.mt :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2).2).1

theorem srvLpFix.force {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    E.lpForce = srvLPForce s γk (mvcc.api.mvccLeases E.γ) E.lpRow :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2).2).2

/-- (Ruling 1 (b)) **A server environment's `E.LE` lends its half** (`apply.leLend`, `backendOptsOk`'s); (#90 S8c,
ledger pg70 reading 2) from the lessor's TTL pin. -/
theorem srvLpFix.leLend {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) :
    lease.lessorTtlPin (GF := GF) (mvcc.api.mvccLeases E.γ) (srvWlt γk) ∗
      (⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieX γk) ⊢ apply.leLend (GF := GF) E := by
  unfold apply.leLend
  rw [h.le, h.gev, h.gtev, h.mt]
  exact srvLeLendAt (srvRowOf E.lpRow) s γk _

/-- (#90 S8c) A server environment's `E.LE` holds the lessor's TTL pin (`srvLessorEpoch_ttlPin`). -/
theorem srvLpFix.ttlPin {s : Loc} {γk : KVNames} {E : apply.AEnv GF} (h : srvLpFix s γk E) (c : w64) :
    E.LE c ⊢ E.LE c ∗ lease.lessorTtlPin (GF := GF) (mvcc.api.mvccLeases E.γ) (srvWlt γk) := by
  rw [h.le]
  exact srvLessorEpoch_ttlPinAt (srvRowOf E.lpRow) s γk _ c

/-- The apply environment's threaded resources are the server's (D14i); (D22, 2026-10-23) its rest
buckets' resource the backend's tracked buckets with the cluster `cl`'s in-memory members, its
write right the tracked buckets' half (`srvRestOwn`, `srvRestRW`); (D22 receiver epochs, S7c,
2026-10-23) both with the server's objects' backend parts `H` (`srvRestOwnH`, `srvRestRWH`): the
alarm store's, the auth store's, the lessor's and (S7e) the cluster's, on the store's backend
(`srvObjsOn`). (Question 5's core stage, part (1), the user's Q5-4 and review round 16's M1,
2026-10-29: the store's backend did not compact, `d.cm = false`.) (M2's apply side, 2026-10-31, the
user's (a): the snapshot track's draft `srvEnvOkD` in place) The store's backend compacts in the
server's compaction mode (until the `cmp` removal's Stage B′, 2026-12-06, `d.cm = E.cmp`); a snapshot is installed only with the mode off (the
interim restriction: `applySnapshot.specSnapM`'s `d.cm = false`, until restore in compaction mode).
(2026-11-01, `restorePre_of_apply`) And the store's logical mode was the server's (`E.γ.cm = E.cmp`,
`envAgree`'s at `NewServer`; a restore keeps both; gone with the field, Stage B′): what makes a compaction-off store frozen
(`isWatchableStore_frozen`) for `Restore`. (Strict M1, 2026-11-05: over mvcc's API the backend is
a `mvcc.KBReal`, the epoch's `B`, which the chain's tie `E.BkTie` names (`srvBkTie B`, in place of the
store's names' `E.γ.kb = some d`); the two mode clauses gone, the API's backend always compacting
and the store having no mode.) (Auth-lease S4 item 7b) No lessor window open (`E.win = none`): the server opens one per
entry, on a copy of `E`; and (K1, F4) the apply thread's share of the store's state a quarter (`E.stq = ¼`), the
lessor-window tie (`srvApi.winTieRes`, in `srvKVInvsOff`) holding the other quarter. (msm-noax,
2026-12-04) The backend's table has the `members` bucket (`bootOk`'s `hmbP`; a snapshot's backend has
the old one's parameters), which `applyConfChange`'s member save takes. (d6 §13.12.5, option A) The entry's target
witness `E.NxT` is the chain's `E.Nx` (the default). (d6 round (B) B2, layer C) The apply thread's share of the
store's state an eighth (the freed eighth the server's link's), and the target witness the server's (`srvNxT` at the raft
names `γr` and the late slot `γw`). (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) The
lease-primary resource `E.LR` the server's (`srvLpFix`). (k0, ledger 2026-12-12, (a′)) The cluster's objects at
the lock's URL map of the boot members (`memUrls (memBoot γr.boot)`, `srvObjsOn`'s `U`). (I-R; G1, D67 lead 21,
codex-1 #92 7682774174) The write right unissued (`E.RW = False`; until then `srvRestRWH γB H`): no request the
server admits takes it (`rqOk`, `adminAdmitted`). (#89 piece E, 2026-12-24) The objects' parts `H` are at the rest
state (`srvObjsOn … r`): the alarm store holds the set the rest state's `alarm` bucket is the image of, `NOSPACE`
alarms only (`srvAlarmTie`; until then no alarm). -/
def srvEnvOk (s : Loc) (γk : KVNames) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF) (cl : Loc) (γr : SrvRaft)
    (γw : GName) : Prop :=
  E.FS = srvFS s ∧ E.ciC = srvCiC γ ci ∧
    (E.win = none ∧ E.stq = (1 : Qp).half.half.half ∧ E.NxT = srvNxT γr γw ∧
      -- The per-write contract is only used without an installed writer.
      -- With a crash writer, the session lends its read to the hook.
      (((E.PrB = (fun _ _ => iprop(True)) → E.lpRow = none ∧ (γk.au = true → E.adminGate)) ∧
        (γk.lm ≠ .revocable → E.lpRow = none)) ∧
        (E.adminGate → E.PrB = (fun _ _ => iprop(True))))) ∧
    ∃ (γB : backend.BNames) (H : apply.RestM → IProp GF), srvRestShape E γB cl H ∧ E.RW = iprop(False) ∧
      ∃ (B : mvcc.KBReal) (al st lp : Loc), E.BkTie = srvBkTie B ∧ B.γB = γB ∧
        H = srvObjsOn al st lp cl B.be (membership.memUrls (memBoot γr.boot)) ∧ B.P.has mvcc.membersBI ∧ srvLpFix s γk E

/-- The server's entry target witness is its chain witness (`srvEnvOk`). -/
theorem srvEnvOk_nxT {s : Loc} {γk : KVNames} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc} {γr : SrvRaft}
    {γw : GName} (h : srvEnvOk s γk γ ci E cl γr γw) : E.NxT = srvNxT γr γw := h.2.2.1.2.2.1

/-- The ordinary per-write handler, with auth on, admits the admin requests. -/
theorem srvEnvOk_legacy {s : Loc} {γk : KVNames} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc} {γr : SrvRaft}
    {γw : GName} (h : srvEnvOk s γk γ ci E cl γr γw) (hp : E.PrB = (fun _ _ => iprop(True)))
    (ha : γk.au = true) : E.adminGate :=
  (h.2.2.1.2.2.2.1.1 hp).2 ha

/-- (#90 pg77 (c)) The server's environment is at its KV names' minimum TTL (`srvLpFix`). -/
theorem srvEnvOk_mt {s : Loc} {γk : KVNames} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc} {γr : SrvRaft}
    {γw : GName} (h : srvEnvOk s γk γ ci E cl γr γw) : E.mt = γk.lt.mt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact srvLpFix.mt h

/-- **The server's current backend, with its hooks** (persistent; 2026-11-02, the user's approval,
branch `snap-window`): the store's backend `d` (`E.γ.kb`) is the real backend whose batch lock has
the apply protocol's resource at the consistent index's keys (`batchLockInv γ (metaTM d.γB d.P)`),
its hooks the server's `BackendHooks` `bh`, `s.beHooks` (`backend.hooksAt`) over the consistent index `ci`
(`isBackendHooks`), at parameters with the hooks' keys (`ciKeys`, `hooksParams`) (strict M1: the
epoch's backend `B` of the tie, opened at mvcc's write invariant `mvccW gx`). What the merged
snapshot's window needs to freeze the stored index (`commitReq_freeze`; strict M1, 2026-11-06: with
the epoch's batch-lock invariant `E.Pk B` that one, which the window's commit request and snapshot
observation name); (2026-11-29, the meta-read fix) the protocol's physical names carry `B`'s
open token's names, so that `B`'s `Close` takes the meta reader's open share back
(`applyMeta_share`). Made where the backend is:
`NewServer` (`bootOk`'s), `applySnapshot` (`OpenSnapshotBackend`'s). (d6 (C), 2026-12-08; coordinator-E #84
7518699000) And the handle that turns the backend's sync output into the caller's `Pf` (`bSynced B.γB D -∗ ▷ Pf D`): the
lease's step 4 instantiates `Pf D := monoNatLbOwn pf_m (idx D)` (the persisted-index floor, `notes/lease-stage-b.md`),
from the crash mode's output (`KeepB`'s `srvOutK`, `srvRecMode`'s) in the crash arms and from a plain-mode invariant
in the plain ones; every server today states it at the default `True`. -/
def srvBeHooked (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF)
    (Pf : backend.Data → IProp GF := fun _ => iprop(True))
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (2026-12-14, #92 7694885888; ledger) the installed lock's hook data at the backend `B` (default `metaTMR cl`, at
    -- `True`/`True` as before; the saved restart passes `fun π γB P _ _ => rtMeta cl tag π γB P (Ir γB) (Q γB)`, its
    -- installed `Ir`/`Q` at the open's tag). A constant default, not a `fun`: an instantiated `fun` default stays a
    -- beta-redex that `iframe`/`rw` do not see through (applynormal-108/-109)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(∃ (B : mvcc.KBReal) (bh lgh : Loc) (gx : GName),
    ⌜E.BkTie = srvBkTie B ∧ ciKeys B.P ∧ storage.hooksParams B.P ∧
      E.Pk B = batchLockInv γ (TMs γ.ph B.γB B.P iprop(True) (fun _ => iprop(True))) ∧
      γ.ph.bopn = B.γB.opn ∧ γ.ph.bcls = B.γB.cls ∧
      -- (claim tie step 4, ledger 2026-12-08) the environment's claim-key ghost the backend's
      E.γck = γ.ph.ck ∧
      -- (G1(a) part 2, ledger 2026-12-08) the environment's open-value keys' flag the backend's
      E.γok = B.γB.okf ∧
      -- (I-L; D67 layer 4, ledger 472857eec67) the physical names' backend is the server's: the apply thread's meta
      -- reader (`applyMeta`) and the post-lock hook's lent read are at the server's backend's names and parameters
      γ.ph.bn = B.γB ∧ γ.ph.bP = B.P ∧
      -- I-L. The cluster close uses this generation's installed writer, including after a swap.
      E.PrB = fun _ => PrW⌝ ∗
    structFieldRef EtcdServer go!"beHooks" s ↦□ bh ∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩
      lgh ∗
    backend.hooksAt B.be (storage.hooksIface bh) ∗
    -- (D11 (b) layer 2, ledger 2026-12-11) the backend at its hooks' held resources (`newPostKM`'s), for the
    -- commit requests the hooks serve (`commitReq_freeze`)
    srvHookLock γ B.γB B.P (mvcc.api.mvccW gx) (batchLockInv γ (TMs γ.ph B.γB B.P iprop(True) (fun _ => iprop(True)))) B.be PrW
      (batchLockInv γ (TMh γ γ.ph B.γB B.P iprop(True) (fun _ => iprop(True)))) ∗
    □ (∀ D : backend.Data, backend.bSynced B.γB D -∗ ▷ Pf D))

instance srvBeHooked_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF)
    (Pf : backend.Data → IProp GF) (PrW : GMap GoString backend.BktData → IProp GF)
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) :
    Persistent (srvBeHooked (GF := GF) s γ ci cl E Pf PrW TMs TMh) := by
  unfold srvBeHooked; infer_instance

/-- I-L. The cluster dispatch reads the same writer as the current backend hook. -/
theorem srvBeHooked_prB {s : Loc} {γ : ApplyNames} {ci : Loc} {cl : Cluster} {E : apply.AEnv GF}
    {Pf : backend.Data → IProp GF} {PrW : GMap GoString backend.BktData → IProp GF} {TMs : TMFam GF}
    {TMh : ApplyNames → TMFam GF} :
    srvBeHooked (GF := GF) s γ ci cl E Pf PrW TMs TMh ⊢ ⌜E.PrB = fun _ => PrW⌝ := by
  iunfold srvBeHooked
  iintro ⟨%B, %bh, %lgh, %gx, %hp, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpr⟩ := hp
  ipureintro; exact hpr

/-- I-L. (D67 lead 25, codex-1 #92 7686115785) **`srvBeHooked` at some installed write protocol `PrW`**: what the
uber applier's lease-primary context (`srvLpCtx`) keeps, so that a server whose backend is at its installed `srvPr`
and one at the default `True` give the same context; its consumer (`srv_lpOk`) is generic over `PrW`. (2026-12-14, #92
7696846918) And at some batch-lock data family `TMs` with the claim write's law (`tmClaimLaw`), so that the saved path's
`rtMeta` gives it too; (codex-1 #92 7697480445) the law under a persistent premise `□ R`, carried here. -/
def srvBeHookedAny (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ (PrW : GMap GoString backend.BktData → IProp GF) (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) (R : IProp GF),
    ⌜tmClaimLaw TMs R⌝ ∗ □ R ∗ srvBeHooked s γ ci cl E (PrW := PrW) (TMs := TMs) (TMh := TMh))

instance srvBeHookedAny_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) :
    Persistent (srvBeHookedAny (GF := GF) s γ ci cl E) := by
  unfold srvBeHookedAny; infer_instance

theorem srvBeHookedAny_of {s : Loc} {γ : ApplyNames} {ci : Loc} {cl : Cluster} {E : apply.AEnv GF}
    {PrW : GMap GoString backend.BktData → IProp GF} :
    srvBeHooked (GF := GF) s γ ci cl E (PrW := PrW) ⊢ srvBeHookedAny s γ ci cl E := by
  iintro #H
  iunfold srvBeHookedAny
  iexists PrW, (@metaTMR _ _ _ _ _ cl), (fun _ => @metaTMR _ _ _ _ _ cl), iprop(True)
  isplitr
  · ipureintro; exact metaTMR_claimLaw cl
  isplitr
  · imodintro; itrivial
  iexact H

/-- (2026-12-14, #92 7696846918) `srvBeHookedAny` at a data family `TMs` with the claim write's law. -/
theorem srvBeHookedAny_ofTM {s : Loc} {γ : ApplyNames} {ci : Loc} {cl : Cluster} {E : apply.AEnv GF}
    {PrW : GMap GoString backend.BktData → IProp GF} {TMs : TMFam GF} {TMh : ApplyNames → TMFam GF}
    (h : tmClaimLaw TMs) :
    srvBeHooked (GF := GF) s γ ci cl E (PrW := PrW) (TMs := TMs) (TMh := TMh) ⊢ srvBeHookedAny s γ ci cl E := by
  iintro #H
  iunfold srvBeHookedAny
  iexists PrW, TMs, TMh, iprop(True)
  isplitr
  · ipureintro; exact h
  isplitr
  · imodintro; itrivial
  iexact H

/-- (codex-1 #92 7697480445) `srvBeHookedAny` at a data family `TMs` whose claim-write law holds under the persistent
premise `□ R`, given `□ R`. -/
theorem srvBeHookedAny_ofTMR {s : Loc} {γ : ApplyNames} {ci : Loc} {cl : Cluster} {E : apply.AEnv GF}
    {PrW : GMap GoString backend.BktData → IProp GF} {TMs : TMFam GF} {TMh : ApplyNames → TMFam GF} {R : IProp GF}
    (h : tmClaimLaw TMs R) :
    iprop(□ R ∗ srvBeHooked (GF := GF) s γ ci cl E (PrW := PrW) (TMs := TMs) (TMh := TMh)) ⊢
      srvBeHookedAny s γ ci cl E := by
  iintro ⟨#HR, #H⟩
  iunfold srvBeHookedAny
  iexists PrW, TMs, TMh, R
  isplitr
  · ipureintro; exact h
  isplitr
  · iexact HR
  iexact H

/-- **The current backend's open-token names are the protocol's** (2026-11-29, the meta-read fix):
what a `Close` of the backend needs to take the meta reader's share back (`applyMeta_share`). -/
theorem srvBeHooked_names (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF)
    (Pf : backend.Data → IProp GF := fun _ => iprop(True))
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    srvBeHooked (GF := GF) s γ ci cl E Pf PrW TMs TMh ⊢ ∃ B : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie B ∧ γ.ph.bopn = B.γB.opn ∧ γ.ph.bcls = B.γB.cls⌝ := by
  iintro #H
  iunfold srvBeHooked at H
  icases H with ⟨%B, %bh, %lgh, %gx, %Hp, -⟩
  iexists B
  ipureintro
  exact ⟨Hp.1, Hp.2.2.2.2.1, Hp.2.2.2.2.2.1⟩

-- (#90 S7b, pg34) `srvLpCtx` moved to `ServerOnDefs.lean` (it names `srvAppliedInvM`).


/-- The server `s`'s fields hold `v`, with their contracts; the apply environment `E`'s batch
lock has the protocol's invariant `batchLockInv γ TM` and runs the post-lock hook `v.hook`; its
rest buckets' resource is the backend's tracked buckets and `s.cluster`'s in-memory members
(`srvRestOwn`, D22, 2026-10-23). (D22 receiver epochs, S7a, 2026-10-23: `s.uberApply`, which
`applySnapshot` rebuilds, is no longer here, read-only for good: it is the apply thread's,
`srvApplyKV`.) -/
def srvFieldsAt (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
      srvWAddr s ↦□ v.w ∗ waitInv v.w ρ E ∗
      ⌜E.Pk = (fun _ => batchLockInv γ TM) ∧ v.hook = #E.f ∧ E.f ≠ func.nil⌝ ∗
      ⌜srvEnvOk s ρ.kv γ ci E v.cluster ρ.raft.raft ρ.lw⌝ ∗
      hookSpec γ ci cl TM ρ.lw v.hook ∗
      srvLessorAddr s ↦□ v.lessor ∗ lessorOk ρ.kv E.lg ρ.kv.au v.lessor ∗
      srvFirstCommitAddr s ↦□ v.firstCommit ∗ srvAlarmStoreAddr s ↦□ v.alarmStore ∗
      srvClusterAddr s ↦□ v.cluster ∗ membership.isRaftCluster v.cluster ∗
      srvQuotaAddr s ↦□ v.quota ∗
      srvLgMuAddr s ↦□ v.lgMu ∗ srvMemberIDAddr s ↦□ v.memberID ∗ leadCell (srvLeadAddr s) cl v.memberID ∗
      cfgElectionTicksAddr (srvCfgAddr s) ↦□ v.electionTicks ∗
      cfgTickMsAddr (srvCfgAddr s) ↦□ v.tickMs ∗
      isNotifier v.firstCommit ∗ isAlarmStore v.alarmStore CorruptionCheck.noSpaceOnly ∗ srvBeHooked s γ ci cl E Pf ∗
      -- (lease timing S5 stage B, 2026-12-06) the claim fields (`InvLeasePrimary.lean`)
      srvLeaseClaimInv s E.γcl ρ.kv)

instance srvFieldsAt_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) :
    Persistent (srvFieldsAt s γ ci cl TM E ρ v Pf) := by
  unfold srvFieldsAt; infer_instance

/-- **The server's id generator** (persistent; the vertical slice's unit V2): the apply thread
reads, from a committed entry's claim, the floor its proposer recorded (`idClaim_fact` at the
server's `srvFloorFact`). -/
def srvGenAt (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : IProp GF :=
  iprop(∃ g : Loc, srvReqIDGenAddr s ↦□ g ∗ idGen ρ.ids g (srvFloorFact E))

instance srvGenAt_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    Persistent (srvGenAt (GF := GF) s E ρ) := by
  unfold srvGenAt; infer_instance

/-- The apply thread's view of the server `s` (persistent): `s.consistIndex` (with the
protocol, `isServerCI`), the fields `applyEntryNormal` and `apply` read (the applier's in the
environment `E`), and the atomics (the applied index's at the read names `γr`: unit 4b); the
request path's read names are `γr` (`ρ.rd`, 2026-10-14, unit C2a: the results the apply thread
hands the wait carry a witness at them, `resultIsW`); the server's raft node (`srvRaftNode`, whose
`ApplyConfChange` `applyConfChange` calls; audit phase B3, 2026-10-18). (d6 (C), 2026-12-08) At the backend's
sync handle `Pf` (`srvBeHooked`'s; default `True`). -/
def isServer (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(⌜ρ.rd = γr⌝ ∗ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    srvLatePub ρ.lw γr E ∗ (∃ v : SrvFields, srvFieldsAt s γ ci γr.raft.raft.cl TM E ρ v Pf) ∗
    srvAtomics s E γr ∗ srvGenAt s E ρ ∗ srvRaftNode s ρ.raft ∗
    -- (the backend-auth-split stage, 2026-11-02) the thread bound within the backend's pool of
    -- readers (`NewServer`'s premise), for the pool of each backend the apply thread opens
    ⌜threadBound GF ≤ backend.rdPoolN⌝)

instance isServer_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF) :
    Persistent (isServer s γ ci TM E ρ γr Pf) := by
  unfold isServer; infer_instance

/-- **The server's thread bound is within the backend's pool of readers** (2026-11-02, the
backend-auth-split stage). -/
theorem isServer_rdPoolN (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServer s γ ci TM E ρ γr ⊢ ⌜threadBound GF ≤ backend.rdPoolN⌝ := by
  iintro H
  iunfold isServer at H
  icases H with ⟨-, -, -, -, -, -, -, %h⟩
  ipureintro; exact h

/-- **The request path's lease-grant mode is the environment's** (the lease-grant stage's §2.8: the
raft contract's shapes, `srvC`, are at the KV names' `lg`, the apply thread's at `E.lg`). -/
theorem isServer_lg (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServer s γ ci TM E ρ γr ⊢ ⌜ρ.rd = γr ∧ γr.kv.lg = E.lg⌝ := by
  iintro H
  iunfold isServer at H
  icases H with ⟨%hr, -, -, -, Hat, -, -, -⟩
  iunfold srvAtomics at Hat
  icases Hat with ⟨-, -, Hk⟩
  iunfold srvKVInvsOff at Hk
  icases Hk with ⟨-, -, -, -, -, -, %hl, -⟩
  ipureintro; exact ⟨hr, by rw [KVNames.lg_eq, apply.AEnv.lg_eq, hl]⟩

/-- **The request path's lease mode is the environment's** (X7 option (iii), 2026-11-04). -/
theorem isServer_lm (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServer s γ ci TM E ρ γr ⊢ ⌜ρ.rd = γr ∧ γr.kv.lm = E.lm⌝ := by
  iintro H
  iunfold isServer at H
  icases H with ⟨%hr, -, -, -, Hat, -, -, -⟩
  iunfold srvAtomics at Hat
  icases Hat with ⟨-, -, Hk⟩
  iunfold srvKVInvsOff at Hk
  icases Hk with ⟨-, -, -, -, -, -, %hl, -⟩
  ipureintro; exact ⟨hr, hl⟩

/-- (Sweep repairs 1, B4) **The server's backend's `ETCD_VERIFY` off** (`isBackend`'s; what
`VerifyBackendConsistency` takes). -/
theorem srvBeRO_etcdVerifyOff (d : mvcc.KBReal) : srvBeRO (GF := GF) d ⊢ ⌜EtcdVerifyOff (GF := GF)⌝ := by
  iintro #H
  iunfold srvBeRO at H
  icases H with ⟨%gx, %Pk, %Pr, #Hb, -⟩
  iapply backend.isBackend_etcdVerifyOff (Pr := Pr) $$ Hb

/-- **The share invariant's namespace** (d6 §13.10.4, B3, 2026-12-06). -/
def shareN : Namespace := nroot .@ "srvShare"

/-- (d6 step a2, decision (i) of `d6-2b-3b4-plan.md` §7 A, 2026-12-08) **A quarter of a backend's share**, at some
batch-lock invariant `Pk''` (the self-reference to the `Pk` that will hold it broken). The store's share is split
three ways: the apply thread's half (`kvBk`), the share invariant's quarter (`srvShare`), and the row's quarter,
this: held in hand, beside the backend in `srvBeOwn` until the server publishes the backend's row (step a5: then in
the row `srvRow`, inside `Pk`, where the commit certificate's law reads it with no step). -/
def srvShareQ (γm : mvcc.api.MvccName) (bk : mvcc.KBReal) : IProp GF :=
  iprop(∃ Pk'' : IProp GF, mvcc.api.mvccBackend γm (1 : Qp).half.half (mvcc.api.etcdStorage bk) Pk'')

/-- **The server's quarter of a backend's share** (d6 §13.10.4, B3, 2026-12-06; §13.12.1's G1/G2; a quarter since
d6 step a2, 2026-12-08, the row's quarter split off, `srvShareQ`): a quarter of the backend `bk`'s share (the apply
thread's `kvBk` holds a half), at some batch-lock invariant `Pk'` (the self-reference to `E.Pk` broken: the
invariant is to go inside the row `Pk` holds), or, lent, the apply thread's lend token `γl` (`kvBk`'s `token E.γl`),
which the apply thread leaves in its place when it takes the share whole for a window (`Restore`, the merged
snapshot's freeze, the stop). One per backend: a retired backend's stays lent for good (G2). -/
def srvShare (γm : mvcc.api.MvccName) (bk : mvcc.KBReal) (γl : GName) : IProp GF :=
  iprop((∃ Pk' : IProp GF, mvcc.api.mvccBackend γm (1 : Qp).half.half (mvcc.api.etcdStorage bk) Pk') ∨ token γl)

/-- **The apply thread's part of the server's backend** (D22 receiver epochs, S7b, 2026-10-23;
until then `NewServer` kept half of `s.be` read-only for good): half of `s.be` (the other half is
`s.bemu`'s lock invariant's, `bemuP`), at the real backend `d` of the store's names `E.γ`, and a
quarter of the ghost variable `E.γbe` of the current backend (half `bemuP`'s, split among the
readers of `s.bemu`; a quarter the write budget's, `srvWTPool`). `applySnapshot`, the only writer
of `s.be` (`server.go`'s `s.be = newbe`, under `bemu`'s write side), gathers all of both.
(2026-11-02, the backend-auth-split stage) With what the apply thread's readers of the backend
need: its facts (`srvBeRO d`, persistent; item T: `isBackend` for the membership readers and
writers, which `applyConfChange` calls without `s.bemu`) and its pool of readers
(`backend.bkRPool`, not persistent: the apply thread's one copy; `applySnapshot` hands the old
backend's to the goroutine closing it, with its other open shares, and holds the new one's).
(2026-11-06, the server track's sixth session) And the apply thread's reader token of `d`
(`apply.bkRT d`: one slot of the backend's counted stock, `backend.rdStock`, taken at `NewServer`,
the new backend's at `applySnapshot`), lent to each entry's `Apply`/`dispatch` (`kvOwnPre`) and to
`applyConfChange`, given back through `apply.bkRTOf E` (`bkRTOf_srv`). Until then mvcc's
`storeRT` was in the sole writer's `writerOwn`. (2026-12-05, `/version`'s item 1, option B, coordinator-E #85
7434609142) And the server's whole live flag `E.γlv` at `false` (`bemuP`'s closed case), which the stop hands to
`Cleanup`, the one to flip it. (B3, d6 §13.12.1 G1, 2026-12-06) And the share invariant of `d` (`srvShare` at the
environment's lend token `E.γl`), allocated where the backend's `kvBk` is built (`NewServer`, `Restore`). (d6 step
a2, 2026-12-08) And the row's quarter of `d`'s share (`srvShareQ`), until the row is published (step a5). -/
def srvBeOwn (s : Loc) (E : apply.AEnv GF) (γw : GName) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
    srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
    srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗ dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
    inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗ lendHalf γw false ∗ unbumpWit γw)

/-- (d6 step a2, 2026-12-08) **The apply thread's part of `s.be` with the row's quarter lent** (`srvBeOwn` without
`srvShareQ`): what `Restore` leaves, having taken the old backend's share whole for good (`srvBeOwn_share`), until
`s.be`'s swap (`srv_be_swap`). -/
def srvBeOwnLentFull (s : Loc) (E : apply.AEnv GF) (γw : GName) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
    srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
    srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗ dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
    inv shareN (srvShare E.γ d E.γl) ∗ lendHalf γw false ∗ unbumpWit γw)

/-- The resource ordinary entries borrow while the caller keeps the other quarter. -/
def srvBeOwnLent (s : Loc) (E : apply.AEnv GF) (γw : GName) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
    srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d.be ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
    srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗ dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
    inv shareN (srvShare E.γ d E.γl) ∗ lendRead γw false ∗ unbumpWit γw)

theorem srvBeOwnLentFull_split (s : Loc) (E : apply.AEnv GF) (lw : GName) :
    srvBeOwnLentFull (GF := GF) s E lw ⊣⊢ srvBeOwnLent s E lw ∗ lendRead lw false := by
  unfold srvBeOwnLentFull srvBeOwnLent
  constructor
  · iintro ⟨%d, %hd, Hbe, Hg, Hro, Hpl, Hrt, Hlv, Hsh, Hlh, Hub⟩
    ihave ⟨Ha, Hb⟩ := (lendHalf_split lw false).1 $$ Hlh
    isplitr [Hb]
    · iexists d; iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Ha Hub; ipureintro; exact hd
    iexact Hb
  iintro ⟨⟨%d, %hd, Hbe, Hg, Hro, Hpl, Hrt, Hlv, Hsh, Ha, Hub⟩, Hb⟩
  ihave Hlh := (lendHalf_split lw false).2 $$ [$Ha $Hb]
  iexists d; iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hlh Hub; ipureintro; exact hd

/-- **The apply thread's applier state at its current lessor window** (auth-lease S4 item 7b F4, option (A)): the apply
package's `applyKV` at a copy of `E` with the window `w` the apply thread holds open between entries (the server's base
`E` has none, `srvEnvOk`), none in a cluster that grants no lease (the applier's `E.lg = false → E.win = none`). -/
def srvApplyKVW (E : apply.AEnv GF) (Ch : apply.KChan GF) (ua : GoInterface) (x : apply.ApplyKV) : IProp GF :=
  iprop(∃ w : Option lease.LWin, ⌜E.lg = false → w = none⌝ ∗ apply.applyKV { E with win := w } Ch ua x)

/-- **The apply thread's applier state** at `x` (not persistent): the server's `uberApply`, owned
(D22 receiver epochs, S7a, 2026-10-23: the apply thread is its only reader and writer,
`applySnapshot` rebuilds it; until then `↦□` in `srvFieldsAt`), the apply package's uber-applier
in the environment `E` (`apply.applierFor`) and its state (`apply.applyKV`: its current chain
`x.chain`, the KV's resources at the committed log `x.log`), the apply thread's part of `s.be`
(`srvBeOwn`, S7b), and the authority of the revisions' tokens at `x.log` (`revAuth`: the apply
thread mints a revision's token when the log grows to it; the vertical slice's unit V1), and the
apply thread's auth resource (`srvAuthApplyRes`, the auth plan's E2m, 2026-10-26: with auth on,
the admin side's authority with its fuel, its write resource and the provider's admin share,
which an admin request's application takes; `True` with auth off), and (2026-11-04, the lease-expiry
plan's step 2) the lessor's range deleter as its owner holds it (`lease.rdAt`: `NewServer` has it
from `mvcc.New`; the snapshot's `Recover` replaces it; Part X's revocations borrow it). -/
def srvApplyKV (s : Loc) (E : apply.AEnv GF) (γw : GName) (γA : ApplyNames) (lw : GName) (x : apply.ApplyKV) :
    IProp GF :=
  iprop(∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗
    srvApplyKVW E (srvApi.srvChan γA lw) ua x ∗ srvBeOwn s E lw ∗ revAuth E x.log ∗ srvAuthApplyRes s E ∗
    (∃ (w : GoInterface) (RD : IProp GF), srvWAddr s ↦□ w ∗
      waitOk w RD (fun ot id => waitRegdOpt γw id ot) (fun ot id => waitGoneOpt γw id ot) ∗ RD) ∗
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ))

variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The id `id`, claimed for the data `d`, is not this incarnation's** (persistent; R2c,
2026-11-02): every claim of it for `d` records another key (another member's, or an earlier
incarnation's of this member). Until R2c: its prefix was not the member's. -/
def idOther (γi : IdNames) (id : w64) (d : List w8) : IProp GF :=
  iprop(□ ∀ (γf : GName) (k : IdKey),
    id ↪[γi.issued]□ (some (d, γf, k) : Option IdClaimV) -∗ ⌜k ≠ γi.key⌝)

instance idOther_persistent (γi : IdNames) (id : w64) (d : List w8) :
    Persistent (idOther (GF := GF) γi id d) := by
  unfold idOther; infer_instance

/-- **What the caller of `applyEntryNormal` knows of the entry's registration** (persistent; the
request path's unit 4d): for an entry whose data decode to a request with an id, `ot`'s
knowledge of the id (`waitRegdOpt`: nothing for `none`, the registration with the consumer token
`t` for `some t`); and (linkv-txn stage B1, 2026-10-20) nothing known only of an id that is not the
incarnation's (`idOther`; by key since R2c, until then another prefix's than the member's): the
incarnation's own requests were registered before they were proposed (`idRegd`, `entryWaitOk`). -/
def entryRegd (γw : GName) (γi : IdNames) (m : EntryModel) (ot : Option GName) : IProp GF :=
  iprop(□ ∀ (rq : apply.IRRModel) (id : w64),
    ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ →
      waitRegdOpt γw id ot ∗ (⌜ot = none⌝ → ⌜m.data ≠ []⌝ → idOther γi id m.data))

instance entryRegd_persistent (γw : GName) (γi : IdNames) (m : EntryModel) (ot : Option GName) :
    Persistent (entryRegd (GF := GF) γw γi m ot) := by
  unfold entryRegd; infer_instance

/-- **Nothing registered here: the entry's claim is another key's** (R2c): from the entry's
registration with nothing known (`ot = none`) and its claim by the key `k`, `k` is not the
incarnation's. -/
theorem entryRegd_none_key (γw : GName) (γi : IdNames) (m : EntryModel) (ot : Option GName)
    (rq : apply.IRRModel) (id : w64) (γf : GName) (k : IdKey)
    (h : apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id) :
    ⊢ entryRegd (GF := GF) γw γi m ot -∗ id ↪[γi.issued]□ (some (m.data, γf, k) : Option IdClaimV) -∗
      ⌜ot = none → m.data ≠ [] → k ≠ γi.key⌝ := by
  iintro #Hr #Hc
  iunfold entryRegd at Hr
  ihave ⟨-, #Ho⟩ := Hr $$ %rq %id %h
  cases ot with
  | some t => ipureintro; intro h'; cases h'
  | none =>
    by_cases hd : m.data = []
    · ipureintro; intro _ h'; exact absurd hd h'
    · ihave #Ho' := Ho $$ %rfl %hd
      iunfold idOther at Ho'
      ihave %Hk := Ho' $$ %γf %k Hc
      ipureintro; intro _ _; exact Hk

/-- **What the apply thread knows of a committed entry's registration** (linkv-txn stage B1,
2026-10-20; by key since R2c): from the entry's claims (`entryWaitOk`: the id claimed by the
incarnation of some key and registered in that incarnation's registry, `idRegdAt`) and the
incarnation's registry (`idWaitIs`, `waitInv`), the registration with its consumer token for an
id of the incarnation's own key, nothing (`idOther`) for another key's. -/
theorem entryRegd_of_wait (ρ : ReqNames) (E : apply.AEnv GF) (m : EntryModel)
    (ht : m.typ = W32 0) :
    entryWaitOk (GF := GF) ρ E m ∗ idWaitIs ρ.ids ρ.ids.key ρ.wait ⊢
      ∃ ot : Option GName, entryRegd ρ.wait ρ.ids m ot := by
  iintro ⟨#Hw, #Hn⟩
  unfold entryWaitOk
  simp only [ht, ↓reduceIte]
  icases Hw with ⟨#Hc, -⟩
  have hnone : (∀ rq id, apply.irrDecode m.data = some rq → apply.irrId rq = some id →
      m.data ≠ [] → False) → ⊢ entryRegd (GF := GF) ρ.wait ρ.ids m none := by
    intro h
    iunfold entryRegd
    iintro !> %rq %id %hrq
    iunfold waitRegdOpt
    isplitr
    · itrivial
    iintro %- %hd
    exact (h rq id hrq.1 hrq.2 hd).elim
  by_cases hd : m.data = []
  · iexists none
    iapply hnone (fun _ _ _ _ h => absurd hd h)
  cases hdec : apply.irrDecode m.data with
  | none =>
    iexists none
    iapply hnone (fun _ _ h => by rw [hdec] at h; cases h)
  | some rq =>
    cases hid : apply.irrId rq with
    | none =>
      iexists none
      iapply hnone (fun rq' _ h h' => by
        rw [hdec] at h; cases h; rw [hid] at h'; cases h')
    | some id =>
      ihave ⟨%γf, %k, #Hcl, #Hreg⟩ := Hc $$ %rq %id %(⟨hd, rfl, hid⟩)
      by_cases hk : k = ρ.ids.key
      · subst hk
        iunfold idRegdAt at Hreg
        icases Hreg with ⟨%W, %t, #HW, #Hr⟩
        ihave %HWe := idWaitIs_agree ρ.ids ρ.ids.key W ρ.wait $$ HW Hn
        subst HWe
        iexists some t
        iunfold entryRegd
        iintro !> %rq' %id' %h
        have : rq' = rq := by rw [hdec] at h; exact (Option.some.inj h.1).symm
        subst this
        have : id' = id := by rw [hid] at h; exact (Option.some.inj h.2).symm
        subst this
        iunfold waitRegdOpt
        iframe Hr
        iintro %h; cases h
      · iexists none
        iunfold entryRegd
        iintro !> %rq' %id' %h
        have : rq' = rq := by rw [hdec] at h; exact (Option.some.inj h.1).symm
        subst this
        have : id' = id := by rw [hid] at h; exact (Option.some.inj h.2).symm
        subst this
        iunfold waitRegdOpt
        isplitr
        · itrivial
        iintro %- %-
        iunfold idOther
        iintro !> %γf' %k' #Hcl'
        ihave %He := idClaim_entry_agree ρ.ids _ _ _ $$ Hcl Hcl'
        simp only [Prod.mk.injEq] at He
        ipureintro
        rw [← He.2.2]; exact hk

/-- The member's registry, from the server's view (linkv-txn stage B1). -/
theorem isServer_waitIs (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServer (GF := GF) s γ ci TM E ρ γr ⊢ idWaitIs ρ.ids ρ.ids.key ρ.wait := by
  iintro #H
  iunfold isServer at H
  icases H with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAt at Hf
  icases Hf with ⟨-, -, -, #Hwi, -⟩
  iunfold waitInv at Hwi
  icases Hwi with ⟨-, #Hn⟩
  iexact Hn

/-- **The entry's delivery** (persistent; the request path's unit 4d): the entry has no data, or
its outcome was not waived for want of a waiter (`ApplyOut.waived`: applied, its ranges run),
or the registration `ot` knew of is gone (`waitGoneOpt`: a `Trigger` took it out). -/
def entryDelivered (γw : GName) (m : EntryModel) (ot : Option GName) (out : apply.ApplyOut) :
    IProp GF :=
  iprop(⌜m.data = [] ∨ out.waived = false⌝ ∨
    ∃ (rq : apply.IRRModel) (id : w64), ⌜apply.irrDecode m.data = some rq ∧
      apply.irrId rq = some id⌝ ∗ waitGoneOpt γw id ot)

instance entryDelivered_persistent (γw : GName) (m : EntryModel) (ot : Option GName)
    (out : apply.ApplyOut) : Persistent (entryDelivered (GF := GF) γw m ot out) := by
  unfold entryDelivered; infer_instance

/-- `wait.New`'s contract gives the apply package's `waitOk` (the `IsRegistered` triple). -/
theorem isWait_waitOk (w : GoInterface) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) (RD : IProp GF) :
    isWait w γi γw R RD ⊢
      waitOk w RD (fun ot id => waitRegdOpt γw id ot) (fun ot id => waitGoneOpt γw id ot) := by
  iintro H
  iunfold isWait at H
  icases H with ⟨%wi, %Hw, -, -, #HI⟩
  iunfold waitOk
  iexists wi
  iframe HI
  ipureintro; exact Hw

/-- The apply thread's chain is in the environment's auth mode (2026-10-14, unit T1). -/
theorem applyKV_authOn (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV) :
    apply.applyKV E Ch ua x ⊢ apply.applyKV E Ch ua x ∗ ⌜x.chain.authOn = E.authOn⌝ := by
  iintro H
  ihave %Hc : iprop(⌜x.chain.authOn = E.authOn⌝) $$ [H]
  · iunfold apply.applyKV at H
    icases H with ⟨%p, -, Ho, -⟩
    iunfold apply.uberOwn at Ho
    icases Ho with ⟨%a, -, -, %h, -⟩
    ipureintro; exact h
  iframe H
  ipureintro; exact Hc

/-- **The writer facts at the apply thread's window** (`srvApplyKVW`; the window does not change the store's
resources). -/
theorem srvApplyKVW_writer [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (E : apply.AEnv GF) (hw : envWitOk E) (ua : GoInterface) (x : apply.ApplyKV) :
    □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ⊢ srvApplyKVW E Ch ua x ={⊤}=∗
      srvApplyKVW E Ch ua x ∗ srvApi.kvLogLb E.γs x.log ∗ E.Nx x.log ∗ ⧖ (mvcc.logCh x.log) ∗
      ⌜∃ c, MvccReachable (srvApi.stAt x.log c) ∧ x.log.length + 3 ≤ 2 ^ 63⌝ := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  iintro #Hs Hkv
  iunfold srvApplyKVW at Hkv
  icases Hkv with ⟨%wn, %Hwn, Hkv⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hp', Ho, Hk, Hc⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨⟨%c, Hw⟩, Hk⟩
  imod srvApi.writer_facts E.Nx E.Cp Hp Hr E.kv E.γ E.γs x.log c $$ Hs Hw with ⟨Hw, #Hlb, #Hnx, #Hrc, %Hre⟩
  imodintro
  iframe Hlb Hnx Hrc
  isplitl
  · iunfold srvApplyKVW
    iexists wn
    isplitr
    · ipureintro; exact Hwn
    iunfold apply.applyKV
    iexists p
    iframe Ho Hc
    isplitr
    · ipureintro; exact Hp'
    iunfold apply.kvOwn
    iframe Hk
    iexists c
    iframe Hw
  · ipureintro; exact ⟨c, Hre⟩

/-- **The apply thread's chain is in the environment's auth mode** (`applyKV_authOn` at its window). -/
theorem srvApplyKVW_authOn (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV) :
    srvApplyKVW E Ch ua x ⊢ srvApplyKVW E Ch ua x ∗ ⌜x.chain.authOn = E.authOn⌝ := by
  iintro H
  ihave %Hc : iprop(⌜x.chain.authOn = E.authOn⌝) $$ [H]
  · iunfold srvApplyKVW at H
    icases H with ⟨%wn, -, H⟩
    iunfold apply.applyKV at H
    icases H with ⟨%p, -, Ho, -⟩
    iunfold apply.uberOwn at Ho
    icases Ho with ⟨%a, -, -, %h, -⟩
    ipureintro; exact h
  iframe H
  ipureintro; exact Hc

/-- **The applier state at no window** is the apply thread's (`srvApplyKVW` at `w = none`, for an environment with
none, as the server's). -/
theorem srvApplyKVW_of_none (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV) (hw : E.win = none) :
    apply.applyKV E Ch ua x ⊢ srvApplyKVW E Ch ua x := by
  iintro H
  iunfold srvApplyKVW
  iexists none
  isplitr
  · ipureintro; intro _; rfl
  iExactEq H
  rw [← hw]

/-- **The apply thread's applier state opened at the base environment** (its window's pieces that do not read the
window, at `E`: the chain's resource, the writer's state, the backend, the compaction right; the rest, at the window,
kept in the closing wand). -/
theorem srvApplyKVW_open (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV) :
    srvApplyKVW E Ch ua x ⊢ ∃ (p : Loc) (c : Int),
      ⌜ua = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
      apply.uberOwn E Ch p x.chain ∗ srvApi.wStQ E.γs E.stq x.log c ∗ apply.kvBk E ∗ apply.cmpOwn E x.crev Ch.loan ∗
      (∀ c' : Int, apply.uberOwn E Ch p x.chain -∗ srvApi.wStQ E.γs E.stq x.log c' -∗ apply.kvBk E -∗
        apply.cmpOwn E x.crev Ch.loan -∗ srvApplyKVW E Ch ua x) := by
  iintro H
  iunfold srvApplyKVW at H
  icases H with ⟨%wn, %Hwn, H⟩
  iunfold apply.applyKV at H
  icases H with ⟨%p, %Hp', Ho, Hk, Hc⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨⟨%c, Hw⟩, Hbk, Hll, Hrd⟩
  iexists p, c
  isplitr
  · ipureintro; exact Hp'
  isplitl [Ho]
  · iExactEq Ho; rfl
  isplitl [Hw]
  · iExactEq Hw; rfl
  isplitl [Hbk]
  · iExactEq Hbk; rfl
  isplitl [Hc]
  · iExactEq Hc; rfl
  iintro %c' Ho Hw Hbk Hc
  iunfold srvApplyKVW
  iexists wn
  isplitr
  · ipureintro; exact Hwn
  iunfold apply.applyKV
  iexists p
  isplitr
  · ipureintro; exact Hp'
  isplitl [Ho]
  · iExactEq Ho; rfl
  isplitr [Hc]
  · iunfold apply.kvOwn
    isplitl [Hw]
    · iexists c'; iExactEq Hw; rfl
    isplitl [Hbk]
    · iExactEq Hbk; rfl
    iframe Hll Hrd
  iExactEq Hc; rfl

/-- **Lend the thread's share of the compaction right** across a window change. -/
theorem srvApplyKVW_cmpRight (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV) :
    srvApplyKVW E Ch ua x ⊢ apply.cmpRight (Ch.loan) E x.crev ∗
      (apply.cmpRight (Ch.loan) E x.crev -∗ srvApplyKVW E Ch ua x) := by
  iintro H
  iunfold srvApplyKVW at H
  icases H with ⟨%wn, %Hwn, H⟩
  iunfold apply.applyKV at H
  icases H with ⟨%p, %Hp', Ho, Hk, Hc⟩
  iunfold apply.cmpOwn at Hc
  icases Hc with ⟨Hop, Hcr⟩
  isplitl [Hcr]
  · iExactEq Hcr; rfl
  iintro Hcr
  iunfold srvApplyKVW
  iexists wn
  isplitr
  · ipureintro; exact Hwn
  iunfold apply.applyKV
  iexists p
  iframe Ho Hk
  isplitr
  · ipureintro; exact Hp'
  iunfold apply.cmpOwn
  iframe Hop
  iExactEq Hcr; rfl

/-- **The apply thread's writer facts** (strict M1, 2026-11-05; until then `srvApplyKV_idxCert`,
the sole writer's certificate of its log): at its log, a floor, the raft witness, the receipt,
reachability and room for three revisions (`srvApi.writer_facts`, over mvcc's laws). -/
theorem srvApplyKV_writer [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γw : GName) (x : apply.ApplyKV) :
    srvKVInvsOff E γr ⊢ srvApplyKV s E γw γA lw x ={⊤}=∗ srvApplyKV s E γw γA lw x ∗ srvApi.kvLogLb E.γs x.log ∗
      E.Nx x.log ∗ ⧖ (mvcc.logCh x.log) ∗
      ⌜∃ c, MvccReachable (srvApi.stAt x.log c) ∧ x.log.length + 3 ≤ 2 ^ 63⌝ := by
  iintro #Hk H
  iunfold srvKVInvsOff at Hk
  icases Hk with ⟨-, -, -, #Hs, %Hwit, -⟩
  iunfold srvApplyKV at H
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, -⟩ := Hwit
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hrest⟩
  imod srvApplyKVW_writer Hp Hr E ⟨h1, h2, h3, h4⟩ ua x $$ Hs Hkv with ⟨Hkv, #Hlb, #Hnx, #Hrc, %Hre⟩
  imodintro
  iframe Hlb Hnx Hrc
  isplitl
  · iunfold srvApplyKV
    iexists ua
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    iexact Hrest
  · ipureintro; exact Hre

/-- The apply thread's `s.uberApply` and its applier, lent (D22 receiver epochs, S7a). -/
theorem srvApplyKV_ua (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV) :
    srvApplyKV s E γw γA lw x ⊢ ∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗
      (srvUberApplyAddr s ↦ ua -∗ srvApplyKV s E γw γA lw x) := by
  iintro H
  iunfold srvApplyKV at H
  icases H with ⟨%ua, Hua, #Hap, Hkv⟩
  iexists ua
  iframe Hua Hap
  iintro Hua
  iunfold srvApplyKV
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  iexact Hkv

/-- **The apply thread's KV log is small** (D19c's move, 2026-10-18): a revision per change past
its first two and fewer than `2 ^ 48` changes, so the size clauses of every request's premise hold
at it (`rqSmall_of_small`). (Strict M1, 2026-11-05: until then the sole writer's time receipts,
`txn.soleWriter_small'`; now the writer's facts, `srvApplyKV_writer`: its receipt, under the
receipts' bound `receiptBound GF ≤ 2 ^ 48`, and its state's reachability, `srvApi.reach_len_logCh`.) -/
theorem srvApplyKV_small [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hrb : receiptBound GF ≤ 2 ^ 48)
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γw : GName) (x : apply.ApplyKV) :
    srvKVInvsOff E γr ⊢ srvApplyKV s E γw γA lw x ={⊤}=∗
      ⌜x.log.length ≤ mvcc.logCh x.log + 2 ∧ mvcc.logCh x.log < 2 ^ 48⌝ ∗ srvApplyKV s E γw γA lw x := by
  iintro #Hk H
  imod srvApplyKV_writer Hp Hr s E γr γw x $$ Hk H with ⟨H, -, -, #Hrc, %Hre⟩
  ihave %Hlt := preceipt_lt _ $$ Hrc
  iframe H
  imodintro
  ipureintro
  obtain ⟨c, hre, -⟩ := Hre
  have := (srvApi.reach_len_logCh _ hre).1
  simp only [srvApi.stAt] at this
  omega

/-- Two claims of one id agree on the data and the ghost name. -/
theorem idClaim_agree' (γi : IdNames) (id : w64) (d1 d2 : List w8) (γ1 γ2 : GName) :
    ⊢ idClaim (GF := GF) γi id d1 γ1 -∗ idClaim γi id d2 γ2 -∗ ⌜d1 = d2 ∧ γ1 = γ2⌝ :=
  idClaim_agree γi id d1 d2 γ1 γ2

/-- **A claim of the incarnation and a committed entry's claim of one id agree** (R2c): on the
data, the ghost name, and the entry's key, the incarnation's. -/
theorem idClaim_agree_entry (γi : IdNames) (id : w64) (d1 d2 : List w8) (γ1 γ2 : GName)
    (k : IdKey) :
    ⊢ idClaim (GF := GF) γi id d1 γ1 -∗ id ↪[γi.issued]□ (some (d2, γ2, k) : Option IdClaimV) -∗
      ⌜d1 = d2 ∧ γ1 = γ2 ∧ γi.key = k⌝ := by
  iintro #H1 #H2
  iunfold idClaim at H1
  ihave %H := idClaim_entry_agree γi id _ _ $$ H1 H2
  simp only [Prod.mk.injEq] at H
  ipureintro; exact H

/-! ### The write budget backed by time receipts (D19b) -/

def srvWTN : Namespace := nroot .@ "srvWT"

/-- (#92 row 6b-1) The defragmentation cell's namespace is outside the write budget's. -/
theorem srvDfN_srvWTN : (↑srvDfN : CoPset) ⊆ ⊤ \ ↑srvWTN :=
  mask_ndot_ne' nroot "srvDefrag" "srvWT" (by decide)

-- (S7b) for a later over an existential backend in the budget's invariant
-- (S1) `backend.DBNames` is bbolt's `BoltName`, which derives `Inhabited` (`backend.BNames`'s instance: `InvApply.lean`)
deriving instance Inhabited for backend.BParams
deriving instance Inhabited for mvcc.KBReal

/-- The backends' stocks' invariants' name (disjoint from the budget's, `srvWTN`). -/
def srvWTStockN : Namespace := nroot .@ "srvWTStock"

theorem srvWTStockN_mask : (↑srvWTStockN : CoPset) ⊆ ⊤ \ ↑srvWTN :=
  sync.wg_mask_ndot_ne nroot "srvWTStock" "srvWT" (by decide)

/-- **The write-back tokens of the backend `d`** (persistent; M2's item 15, stage B, 2026-11-02:
the storage plan's draft, "The write budget, one stock per backend"): an invariant holding `n`
tokens of `d` and a lower bound `m` of the write budget's count of tokens taken (`γp`, the
budget's counter), with `receiptBound ≤ m + n + 1`: every take raises the count by one (a receipt
into the budget), so the stock never runs out before the receipts do. Named by `d`, which a backend
swap does not change, so a persistent supply of `d` (a compaction job's, `kbWTSupplyM (some d)`)
stays good after `applySnapshot` moves `E.γbe` to the next backend. -/
def srvWTStockInv (γp : GName) (d : mvcc.KBReal) : IProp GF :=
  inv srvWTStockN iprop(∃ (m n : Nat), monoNatLbOwn γp m ∗ ownToks d.γB.wb n ∗
    ⌜receiptBound GF ≤ m + n + 1⌝)

instance srvWTStockInv_persistent (γp : GName) (d : mvcc.KBReal) :
    Persistent (srvWTStockInv (GF := GF) γp d) := by
  unfold srvWTStockInv; infer_instance

/-- The write budget's names (`srvWTPool`): the counter `cnt` (its `monoNat`), and `reg`, a set-once
register of the server's goroutine-receipt name (`GoAttach`'s `γg.run`), which `start` records. The
storage-version monitor's session will hold a running piece at the registered name (H2/H3 of the
restart track's questions.md). `mon` (#102 item 11 stage 2, 2026-12-22): the monitor's session, in two halves, the pool's and the
monitor's: `none` between sessions, in one the part of `E.γbe` it left (`srvWTPool`). -/
structure WTNames where
  cnt : GName
  reg : GName
  mon : GName

/-- **What the write budget's pool says of the current backend `d`** (persistent; #102 item 11 stage 2, 2026-12-22): its contract at
its own parameters, whose bucket table has `Meta`. What the storage version's monitor uses the pool's read token (`apply.bkRT d`) with. -/
def srvWTBk (d : mvcc.KBReal) : IProp GF :=
  iprop((∃ (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF), backend.isBackend d.γB d.P W Pk d.be Pr) ∗
    ⌜d.P.has mvcc.metaBI⌝)

instance srvWTBk_persistent (d : mvcc.KBReal) : Persistent (srvWTBk (GF := GF) d) := by
  unfold srvWTBk; infer_instance

omit package_sem in
/-- The pool's fact from the readers' (`applySnapshot`'s swap). -/
theorem srvWTBk_of_ro (d : mvcc.KBReal) : srvBeRO (GF := GF) d ⊢ srvWTBk d := by
  iintro H
  iunfold srvBeRO at H
  icases H with ⟨%gx, %Pk, %Pr, #HB, -, -, -, -, %hci⟩
  iunfold srvWTBk
  isplitr
  · iexists (mvccW gx), Pk, Pr; iexact HB
  · ipureintro; exact hci.1

/-- **The apply thread's write budget** (D19b, 2026-10-18; persistent): an invariant holding,
for the `a` write tokens taken so far, `a` time receipts, and `n` write tokens of the store
left, with `receiptBound GF ≤ a + n + 1`. The apply loop takes one token per entry with the
receipt of a Go step of that entry's iteration (`srvWTPool_take`): `a + 1 < receiptBound GF`, so
a token is left. Until D19b the apply thread was handed `txn.storeWTs` per batch by `run`, under
the lifetime premise `srvLifeBound` (D14g: every committed log has at most `N` entries), a
statement over raft's ghost state, refutable as a hypothesis of a closed theorem (D19a).
(2026-10-19, D21 M3) The count of tokens taken, `a`, is also a monotone counter `γp`, whose lower
bounds (`srvWTAt`) the apply thread keeps at its applied index: one token per applied entry, so
the applied index stays below `receiptBound GF` (`srvWTPool_bound`), the bound D21 M0 puts under
`SnapshotCatchUpEntries`.

**Of the current backend** (D22 receiver epochs, S7b, 2026-10-23; until then the stock was of the
store's names' backend for good, `txn.storeWTs E.γ n`): the tokens are write-back tokens of the
server's current backend `d`, of which the invariant holds a quarter of the ghost variable `E.γbe`
(half is `s.bemu`'s lock invariant's, `bemuP`, a quarter the apply thread's, `srvBeOwn`), so that a
taker agrees on `d` with it: the apply thread through `srvBeOwn`, the storage-version monitor through
its share of `bemuP` under `s.bemu`'s read lock. The invariant also holds the monitor's read token
of `d` (`apply.bkRT`, until S7b the monitor's own for good, `srvSVRes`), or, while the monitor has
it checked out for a session, a part of the monitor's share of `E.γbe` in its place, with (H2,
2026-11-05) the monitor goroutine's running receipt at the registered name (`W.reg`, which `start`
sets to `GoAttach`'s `γg.run`: `ownToks r 1`), so that the shutdown, once its `Wait` returned
(`goWaited`), knows no session is open. `applySnapshot`, holding `bemu`'s write side, gathers all of
`E.γbe` from `bemuP`, `srvBeOwn` and this invariant (so no session is open: a checked-out part would
make more than the whole), moves it to the new backend and puts in the new one's stock: one
invariant over the current backend. (H2) Once the shutdown took the read token out
(`stop_monitorRT`), the checked-out case holds a part of the shutdown's share of `E.γbe` with its
`goWaited` (half the receipts' authority at `0`, at the registered name) in place of a receipt: so
no swap follows (the part), and no second stop takes the token (`goWaited` is exclusive).

**One stock per backend** (M2's item 15, stage B, 2026-11-02): the current backend's tokens and
their bound are its stock (`srvWTStockInv γp d`), which shares the budget's counter; a swap puts the
new backend's stock fact in place of the old one's and takes no token out, so a persistent supply
of any backend with a stock survives swaps (restore in compaction mode). A take costs a later
credit (the stock's fact is under the budget's `▷`).

**The monitor's half of `W.mon`** (#102 item 11 stage 2, 2026-12-22). The session's state is in both halves, so the monitor, returning
the read token, finds the checked-out case with its own part of `E.γbe` and its receipt; the shutdown's case has no session. And the current backend's contract at the
parameters the read token is of (`srvWTBk`), which the taker's `d` shares only the key with (`bkKey`). -/
def srvWTPool (E : apply.AEnv GF) (W : WTNames) : IProp GF :=
  inv srvWTN iprop(∃ (a : Nat) (d : mvcc.KBReal), ⧗ a ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗ (srvWTStockInv W.cnt d ∗ srvWTBk d) ∗
    monoNatAuthOwn W.cnt 1 a ∗
    ((apply.bkRT d ∗ dghostVar W.mon (DFrac.own (1 : Qp).half) (none : Option Qp)) ∨
      ∃ q : Qp, dghostVar E.γbe (DFrac.own q) (bkKey d) ∗
      ∃ r : GName, dghostVar W.reg DFrac.discard (some r) ∗
        ((ownToks r 1 ∗ dghostVar W.mon (DFrac.own (1 : Qp).half) (some q)) ∨
          (ownTokAuthDfrac r (DFrac.own (1 : Qp).half) 0 ∗ dghostVar W.mon (DFrac.own (1 : Qp).half) (none : Option Qp)))))

instance srvWTPool_persistent (E : apply.AEnv GF) (γp : WTNames) :
    Persistent (srvWTPool (GF := GF) E γp) := by
  unfold srvWTPool; infer_instance

/-- **The write budget's stock before `start` makes it** (D22 receiver epochs, S7b): `N` write
tokens of the store's backend `d`, the budget's quarter of the current backend's ghost variable at
`d` and the storage-version monitor's read token of `d` (`NewServer`'s). -/
def srvWTStock (E : apply.AEnv GF) (N : Nat) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗ ownToks d.γB.wb N ∗
    apply.bkRT d ∗ srvWTBk d)

/-- **The storage version monitor's half of its session's state** (#102 item 11 stage 2, 2026-12-22; exclusive), no session open. -/
def srvWTMon (W : WTNames) : IProp GF := dghostVar W.mon (DFrac.own (1 : Qp).half) (none : Option Qp)

omit package_sem in
/-- The session's state, both halves, changed. -/
theorem srvWTMon_set (W : WTNames) (a b : Option Qp) :
    dghostVar (GF := GF) W.mon (DFrac.own (1 : Qp).half) a ∗ dghostVar W.mon (DFrac.own (1 : Qp).half) a ⊢
      |==> (dghostVar W.mon (DFrac.own (1 : Qp).half) b ∗ dghostVar W.mon (DFrac.own (1 : Qp).half) b) := by
  have h := (dghostVar_fractional (GF := GF) W.mon a).fractional (1 : Qp).half (1 : Qp).half
  have h' := (dghostVar_fractional (GF := GF) W.mon b).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h h'
  iintro H
  ihave H := h.2 $$ H
  imod dghostVar_update b W.mon a $$ H with H
  imodintro
  iapply h'.1 $$ H

/-- **The write budget's register, unset, with the monitor's half** (#102 item 11 stage 2, 2026-12-22): what `start` gets of the budget
besides the pool; it sets the register (to `GoAttach`'s receipts' name) and hands the half on. -/
def srvWTReg (W : WTNames) : IProp GF :=
  iprop(dghostVar W.reg (DFrac.own 1) (none : Option GName) ∗ srvWTMon W)

/-- (2026-10-19, D21 M3) **At least `v` write tokens taken** (persistent): the apply thread's, at
its applied index. -/
def srvWTAt (γp : GName) (v : w64) : IProp GF := monoNatLbOwn γp (uint.nat v)

instance srvWTAt_persistent (γp : GName) (v : w64) : Persistent (srvWTAt (GF := GF) γp v) := by
  unfold srvWTAt; infer_instance

/-- (D22 J5, 2026-10-26) **At least `n` write tokens taken** (persistent; a natural number): the
apply thread's count, decoupled from the applied index. Until J5 the apply thread kept the count at
its applied index (`srvWTAt γp ai`, one token per applied entry); a snapshot's install raises the
applied index without taking tokens (nor bringing the receipts that taking them costs), so the
apply loop's functions now take the count `n` and return it raised by the tokens they took
(`apply`: one per entry), and `run`'s loop keeps `uint.Z ai ≤ n` while no snapshot is installed
(`applyRes`). `srvWTAt γp v` is `srvWTTaken γp (uint.nat v)`. -/
def srvWTTaken (γp : GName) (n : Nat) : IProp GF := monoNatLbOwn γp n

instance srvWTTaken_persistent (γp : GName) (n : Nat) :
    Persistent (srvWTTaken (GF := GF) γp n) := by
  unfold srvWTTaken; infer_instance

theorem srvWTAt_taken (γp : GName) (v : w64) :
    srvWTAt (GF := GF) γp v = srvWTTaken γp (uint.nat v) := rfl

/-- A lower bound of the count is one of every smaller count. -/
theorem srvWTTaken_le (γp : GName) (n n' : Nat) (h : n' ≤ n) :
    srvWTTaken (GF := GF) γp n ⊢ srvWTTaken γp n' := by
  unfold srvWTTaken
  iintro H
  iapply monoNatLbOwn_le n' h $$ H

/-- **A backend's stock from its fresh tokens** (`start`'s at the boot backend, the snapshot
walk's before `Restore`). -/
theorem srvWTStock_alloc (γp : GName) (d : mvcc.KBReal) (n : Nat) (h : receiptBound GF ≤ n + 1)
    (Ms : CoPset) :
    ⊢ ownToks (GF := GF) d.γB.wb n ={Ms}=∗ srvWTStockInv γp d := by
  iintro Hn
  imod monoNatLbOwn_0 (GF := GF) γp with #H0
  unfold srvWTStockInv
  iapply inv_alloc srvWTStockN Ms
  inext
  iexists 0, n
  iframe H0 Hn
  ipureintro; omega

/-- The budget from its stock (`N` write tokens), under `receiptBound GF ≤ N + 1`, its counter at
`0`, with the current backend's stock fact (which gives the compaction's supply,
`kbWTSupplyM_of_stock`). -/
theorem srvWTPool_alloc (E : apply.AEnv GF) (N : Nat) (Ms : CoPset)
    (h : receiptBound GF ≤ N + 1) :
    srvWTStock (GF := GF) E N ⊢ |={Ms}=> ∃ γp : WTNames, srvWTPool E γp ∗ srvWTAt γp.cnt (W64 0) ∗
      (∃ d, ⌜E.BkTie = srvBkTie d⌝ ∗ srvWTStockInv γp.cnt d) ∗
      srvWTReg γp := by
  iintro HW
  iunfold srvWTStock at HW
  icases HW with ⟨%d, %Hd, Hg, Hw, Hrt, #Hbk⟩
  imod receipt_zero (GF := GF) with H0
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γp, Ha, #Hlb⟩
  imod srvWTStock_alloc γp d N h Ms $$ Hw with #Hs
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γr, Hreg⟩
  imod dghostVar_alloc (GF := GF) (none : Option Qp) with ⟨%γm, Hm⟩
  icases (dghostVar_split (GF := GF) γm (none : Option Qp) (DFrac.own (1 : Qp).half)
      (DFrac.own (1 : Qp).half)) $$ [Hm] with ⟨Hm, Hm'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hm
  iexists ⟨γp, γr, γm⟩
  isplitl [H0 Hg Ha Hrt Hm]
  · unfold srvWTPool
    iapply inv_alloc srvWTN Ms
    inext
    iexists 0, d
    iframe H0 Hg Hs Hbk Ha
    ileft; iframe Hrt Hm
  · unfold srvWTAt; imodintro; rw [show uint.nat (W64 0) = 0 from rfl]
    iunfold srvWTReg; iunfold srvWTMon
    iframe Hlb Hreg Hm'
    iexists d
    iframe Hs
    ipureintro; exact Hd

/-- (M2's item 15, stage B3) **The write budget as `NewServer` hands it on**: the budget made
(`srvWTPool`, which `start` made until stage B3, so that a compaction's supply draws on the same
stock), its counter at least `0`, and (H2, 2026-11-05; not persistent since) its register, unset,
which `start` sets to `GoAttach`'s receipts' name. -/
def srvWTBudget (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γp : WTNames, srvWTPool E γp ∗ srvWTAt γp.cnt (W64 0) ∗
    srvWTReg γp)

/-- One write-back token of the backend `d` off a supply. -/
theorem wbToks_split (d : mvcc.KBReal) (n : Nat) :
    ownToks (GF := GF) d.γB.wb (n + 1) ⊢ backend.wbTok d.γB ∗ ownToks d.γB.wb n := by
  unfold backend.wbTok
  rw [Nat.add_comm]
  exact ownToks_add_1 n 1 d.γB.wb

/-- **A write-back token of the server's current backend** (strict M1, 2026-11-05; in place of
mvcc's `storeWT E.γ`, the same of the store's backend): what a component's write takes (the
chain's `bkWT`, at the backend the tie names). -/
def srvWT (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ apply.bkWT d)

/-- The apply thread's quarter of `E.γbe`, lent from its part of `s.be` (S7b). -/
theorem srvBeOwn_frag (s : Loc) (E : apply.AEnv GF) :
    srvBeOwn (GF := GF) s E lw ⊢ ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      (dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) -∗ srvBeOwn s E lw) := by
  iintro H
  iunfold srvBeOwn at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, HrQ⟩
  iexists d
  isplitr
  · ipureintro; exact Hd
  iframe Hg
  iintro Hg
  iunfold srvBeOwn
  iexists d
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh HrQ
  ipureintro; exact Hd

/-- **The apply thread's backend facts and pool of readers, lent from its part of `s.be`**
(2026-11-02, the backend-auth-split stage): at the current backend `d` (the tie's, `E.BkTie`),
`srvBeRO d` and the pool (`backend.bkRPool`), the pool to give back. -/
theorem srvBeOwn_pool (s : Loc) (E : apply.AEnv GF) :
    srvBeOwn (GF := GF) s E lw ⊢ ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ srvBeRO d ∗
      backend.bkRPool d.γB d.P d.be ∗ apply.bkRT d ∗
      (backend.bkRPool d.γB d.P d.be -∗ apply.bkRT d -∗ srvBeOwn s E lw) := by
  iintro H
  iunfold srvBeOwn at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, HrQ⟩
  iexists d
  isplitr
  · ipureintro; exact Hd
  iframe Hro Hpl Hrt
  iintro Hpl Hrt
  iunfold srvBeOwn
  iexists d
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh HrQ
  ipureintro; exact Hd

/-- **The share invariant of the apply thread's backend** (B3, d6 §13.12.1 G1), read off its part of `s.be`, with
(d6 step a2, 2026-12-08) the row's quarter taken out (`Restore`'s window: the old backend's share, whole for good),
the part left lent (`srvBeOwnLent`). -/
theorem srvBeOwn_share (s : Loc) (E : apply.AEnv GF) :
    srvBeOwn (GF := GF) s E lw ⊢ srvBeOwnLentFull s E lw ∗ ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
      inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d := by
  iintro H
  iunfold srvBeOwn at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, HrQ, Hlh, Hub⟩
  isplitl [Hbe Hg Hpl Hrt Hlv Hlh Hub]
  · iunfold srvBeOwnLentFull
    iexists d
    iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hlh Hub
    ipureintro; exact Hd
  iexists d
  iframe Hsh HrQ
  ipureintro; exact Hd

/-- **A backend's share invariant, allocated from its whole share** (B3, d6 §13.12.1 G1/G2): where the apply thread's
`kvBk` is built (`mvcc.New` in `NewServer`, `Restore` in `applySnapshot`), a quarter of the share goes into `srvShare`
at the backend's lend token `γl`, half stays with the apply thread, and (d6 step a2, 2026-12-08) a quarter is the
row's (`srvShareQ`, beside the backend in `srvBeOwn`). -/
theorem srvShare_alloc (hP : mvcc.api.persistent.law (GF := GF)) (γm : mvcc.api.MvccName) (bk : mvcc.KBReal)
    (γl : GName) (P : IProp GF) :
    mvcc.api.mvccBackend γm 1 (mvcc.api.etcdStorage bk) P ⊢
      |={⊤}=> mvcc.api.mvccBackend γm (1 : Qp).half (mvcc.api.etcdStorage bk) P ∗ srvShareQ γm bk ∗
        inv shareN (srvShare γm bk γl) := by
  iintro HmB
  ihave HmB : mvcc.api.mvccBackend γm ((1 : Qp).half + (1 : Qp).half) (mvcc.api.etcdStorage bk) P $$ [HmB]
  · rw [Qp.half_add_half]; iexact HmB
  icases ((hP.2.2.2.2.2.2.2.2.2 γm (mvcc.api.etcdStorage bk) P).fractional (1 : Qp).half (1 : Qp).half).1
    $$ HmB with ⟨HmB, HmS⟩
  ihave HmS : mvcc.api.mvccBackend γm ((1 : Qp).half.half + (1 : Qp).half.half) (mvcc.api.etcdStorage bk) P $$ [HmS]
  · rw [Qp.half_add_half]; iexact HmS
  icases ((hP.2.2.2.2.2.2.2.2.2 γm (mvcc.api.etcdStorage bk) P).fractional (1 : Qp).half.half
    (1 : Qp).half.half).1 $$ HmS with ⟨HmR, HmS⟩
  imod inv_alloc shareN ⊤ (srvShare γm bk γl) $$ [HmS] with #Hi
  · inext; iunfold srvShare; ileft; iexists P; iexact HmS
  imodintro
  iframe HmB Hi
  iunfold srvShareQ; iexists P; iexact HmR

/-- The apply half plus the quarter borrowed from the server. The timer
can keep the remaining quarter, including across a backend call. -/
abbrev srvWindowShare : Qp := (1 : Qp).half + (1 : Qp).half.half

theorem srvWindowShare_add : srvWindowShare + (1 : Qp).half.half = 1 := by
  unfold srvWindowShare
  rw [show (1 : Qp).half + (1 : Qp).half.half + (1 : Qp).half.half =
    (1 : Qp).half + ((1 : Qp).half.half + (1 : Qp).half.half) from Subtype.ext (Rat.add_assoc _ _ _)]
  rw [Qp.half_add_half, Qp.half_add_half]

theorem srvShare_lendThree (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (γm : mvcc.api.MvccName) (bk : mvcc.KBReal)
    (γl : GName) (P : IProp GF) :
    inv shareN (srvShare γm bk γl) ⊢ mvcc.api.mvccBackend γm (1 : Qp).half (mvcc.api.etcdStorage bk) P -∗
      token γl -∗ |={⊤}=> mvcc.api.mvccBackend γm srvWindowShare (mvcc.api.etcdStorage bk) P := by
  iintro #Hi HmB Htk
  iinv Hi with Hs Hclose
  iunfold srvShare at Hs
  icases Hs with (Hs | Htk2)
  · imod later_exists_except0 $$ Hs with ⟨%Pk', HmS⟩
    imod (hj γm (1 : Qp).half (1 : Qp).half.half (mvcc.api.etcdStorage bk) P Pk') $$ [HmB HmS] with HmB
    · iframe HmB HmS
    imod Hclose $$ [Htk] with -
    · inext; iunfold srvShare; iright; iexact Htk
    imodintro; iexact HmB
  · imod Htk2
    iexfalso
    icases token_exclusive γl $$ Htk Htk2 with ⟨⟩

/-- Return the server quarter while retaining the observer. A second
quarter in the server invariant would give us the whole backend, which
the observer excludes. Hence the invariant must contain the token. -/
theorem srvShare_returnThree (hP : mvcc.api.persistent.law (GF := GF))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (γ : mvcc.api.MvccName) (d : mvcc.KBReal)
    (γl : GName) (P R : IProp GF)
    (hx : ∀ E : CoPset, ↑mvcc.api.mvccN ⊆ E →
      R ∗ mvcc.api.mvccBackend γ 1 (mvcc.api.etcdStorage d) P ={E}=∗ False) :
    inv shareN (srvShare γ d γl) ⊢ R -∗
      mvcc.api.mvccBackend γ srvWindowShare (mvcc.api.etcdStorage d) P -∗
      |={⊤}=> mvcc.api.mvccBackend γ (1 : Qp).half (mvcc.api.etcdStorage d) P ∗ R ∗ token γl := by
  iintro #Hi HR Hm
  iinv Hi with H Hclose
  iunfold srvShare at H
  icases H with (H | Htk)
  · imod later_exists_except0 $$ H with ⟨%P', Hq⟩
    imod hj γ srvWindowShare (1 : Qp).half.half (mvcc.api.etcdStorage d) P P'
      $$ [$Hm $Hq] with Hwhole
    isimp only [srvWindowShare_add] at Hwhole
    have he : (↑mvcc.api.mvccN : CoPset) ⊆ ⊤ ∖ ↑shareN := by
      have hd : (↑mvcc.api.mvccN : CoPset) ## ↑shareN := ndot_ne_disjoint nroot (by decide)
      exact fun p h => CoPset.in_diff.2 ⟨CoPset.mem_full, fun e => hd p ⟨h, e⟩⟩
    imod hx _ he $$ [$HR $Hwhole] with HF
    iexfalso; iexact HF
  imod Htk
  icases ((hP.2.2.2.2.2.2.2.2.2 γ (mvcc.api.etcdStorage d) P).fractional
    (1 : Qp).half (1 : Qp).half.half).1 $$ Hm with ⟨Hm, Hq⟩
  imod Hclose $$ [Hq] with -
  · inext; iunfold srvShare; ileft; iexists P; iexact Hq
  imodintro; iframe Hm HR Htk

/-- When the row's quarter is also available, as for Restore, join it
last to obtain the whole backend at the apply thread's invariant. -/
theorem srvShare_lend (hj : mvcc.api.mvccBackend_join.law (GF := GF)) (γm : mvcc.api.MvccName) (bk : mvcc.KBReal)
    (γl : GName) (P : IProp GF) :
    inv shareN (srvShare γm bk γl) ⊢ mvcc.api.mvccBackend γm (1 : Qp).half (mvcc.api.etcdStorage bk) P -∗
      srvShareQ γm bk -∗ token γl -∗ |={⊤}=> mvcc.api.mvccBackend γm 1 (mvcc.api.etcdStorage bk) P := by
  iintro #Hi HmB HmR Htk
  iunfold srvShareQ at HmR
  icases HmR with ⟨%Pk'', HmR⟩
  imod srvShare_lendThree hj γm bk γl P $$ Hi HmB Htk with HmB
  imod hj γm srvWindowShare (1 : Qp).half.half (mvcc.api.etcdStorage bk) P Pk''
    $$ [HmB HmR] with HmB
  · iframe HmB; inext; iexact HmR
  imodintro; iExactEq HmB; rw [srvWindowShare_add]

/-- **The shares back after a window that keeps the backend** (B3, d6 §13.12.1; the merged snapshot's freeze): the
whole share, with the backend's share invariant (lent: the whole share excludes its quarter,
`mvccBackend_excl.law`), gives a quarter back to the invariant, and the half, (d6 step a2) the row's quarter and the
lend token back to the apply thread. -/
theorem srvShare_return (hP : mvcc.api.persistent.law (GF := GF)) (hx : mvcc.api.mvccBackend_excl.law (GF := GF))
    (γm : mvcc.api.MvccName) (bk : mvcc.KBReal) (γl : GName) (P : IProp GF) :
    inv shareN (srvShare γm bk γl) ⊢ mvcc.api.mvccBackend γm 1 (mvcc.api.etcdStorage bk) P -∗
      |={⊤}=> mvcc.api.mvccBackend γm (1 : Qp).half (mvcc.api.etcdStorage bk) P ∗ srvShareQ γm bk ∗ token γl := by
  iintro #Hi HmB
  iinv Hi with Hs Hclose
  iunfold srvShare at Hs
  icases Hs with (Hs | Htk)
  · imod later_exists_except0 $$ Hs with ⟨%Pk', HmS⟩
    imod (hx γm (1 : Qp).half.half (mvcc.api.etcdStorage bk) (mvcc.api.etcdStorage bk) P Pk') $$ [HmB HmS] with HF
    · iframe HmB HmS
    iexfalso; iexact HF
  imod Htk
  ihave HmB : mvcc.api.mvccBackend γm ((1 : Qp).half + (1 : Qp).half) (mvcc.api.etcdStorage bk) P $$ [HmB]
  · rw [Qp.half_add_half]; iexact HmB
  icases ((hP.2.2.2.2.2.2.2.2.2 γm (mvcc.api.etcdStorage bk) P).fractional (1 : Qp).half (1 : Qp).half).1
    $$ HmB with ⟨HmB, HmS⟩
  ihave HmS : mvcc.api.mvccBackend γm ((1 : Qp).half.half + (1 : Qp).half.half) (mvcc.api.etcdStorage bk) P $$ [HmS]
  · rw [Qp.half_add_half]; iexact HmS
  icases ((hP.2.2.2.2.2.2.2.2.2 γm (mvcc.api.etcdStorage bk) P).fractional (1 : Qp).half.half
    (1 : Qp).half.half).1 $$ HmS with ⟨HmR, HmS⟩
  imod Hclose $$ [HmS] with -
  · inext; iunfold srvShare; ileft; iexists P; iexact HmS
  imodintro
  iframe HmB Htk
  iunfold srvShareQ; iexists P; iexact HmR

omit package_sem in
/-- **The server's backend tie names one backend** (strict M1, 2026-11-06): two ties agree only at
the same backend. -/
theorem srvBkTie_inj (d0 d : mvcc.KBReal) (h : srvBkTie (GF := GF) d0 = srvBkTie d) : d0 = d := by
  have h1 := congrFun h d0
  unfold srvBkTie at h1
  have h2 : (emp : IProp GF) ⊢ iprop(⌜d0 = d⌝) := h1 ▸ BI.pure_intro rfl
  exact Iris.pure_soundness h2

/-- (I-L; D67 lead 10) **The location tie where it is set**: an environment tied to the backend `d0` (`E.BkTie =
srvBkTie d0`) and the server's interface value of `d0.be` (`NewServer*`'s `ci.SetBackend(be)` with `s.be = be`). -/
theorem srvBeTie_mk {E : apply.AEnv GF} (d0 : mvcc.KBReal) (hE : E.BkTie = srvBkTie d0) :
    srvBeTie E (srvBeIface d0.be) := by
  intro d h
  rw [hE] at h
  rw [srvBkTie_inj _ _ h]

omit package_sem in
/-- **The server's tie pins the backend** (2026-11-06): a backend `B` its tie `srvBkTie d` does not
refute (`apply.tieOk`) is `d`. -/
theorem tieOk_srv (E : apply.AEnv GF) (d B : mvcc.KBReal) (hd : E.BkTie = srvBkTie d)
    (h : apply.tieOk E B) : B = d := by
  apply Classical.byContradiction
  intro hne
  apply h
  rw [hd]
  unfold srvBkTie
  iintro %h'
  exact absurd h' hne

omit package_sem in
/-- **A write-back token of the server's current backend, at the tie's backend** (2026-11-06). -/
theorem srvWT_at (E : apply.AEnv GF) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    srvWT (GF := GF) E ⊢ apply.bkWT d := by
  iintro H
  iunfold srvWT at H
  icases H with ⟨%d', %hd', Ht⟩
  have := srvBkTie_inj d' d (hd'.symm.trans hd)
  subst this
  iexact Ht

omit package_sem in
/-- **The reader token given back, at the server's tie** (2026-11-06): `dispatch`'s and `Apply`'s
`apply.bkRTOf E` is the token of the tie's backend `d`. -/
theorem bkRTOf_srv (E : apply.AEnv GF) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    apply.bkRTOf (GF := GF) E ⊢ apply.bkRT d := by
  iintro H
  iunfold apply.bkRTOf at H
  icases H with ⟨%B, %Hok, Hrt⟩
  have hB := tieOk_srv E d B hd Hok
  subst hB
  iexact Hrt

/-- The apply thread's part of `s.be`, lent from its applier state (S7b). -/
theorem srvApplyKV_beOwn (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV) :
    srvApplyKV (GF := GF) s E γw γA lw x ⊢ srvBeOwn s E lw ∗ (srvBeOwn s E lw -∗ srvApplyKV s E γw γA lw x) := by
  iintro H
  iunfold srvApplyKV at H
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hbo, Hrest⟩
  iframe Hbo
  iintro Hbo
  iunfold srvApplyKV
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  iexact Hrest

/-- **A token of a backend with a stock, for a receipt** (M2's item 15, stage B): the receipt goes
into the budget (its count up by one, from any lower bound `k` to `k + 1`), the token out of the
stock. -/
theorem srvWTStock_take (E : apply.AEnv GF) (γp : WTNames) (d : mvcc.KBReal) (k : Nat) :
    ⊢ srvWTPool (GF := GF) E γp -∗ srvWTStockInv γp.cnt d -∗ ⧗ 1 -∗ monoNatLbOwn γp.cnt k ={⊤}=∗
      backend.wbTok d.γB ∗ monoNatLbOwn γp.cnt (k + 1) := by
  have hm := srvWTStockN_mask
  iintro #Hp #Hs Hr #Hk
  unfold srvWTPool
  iinv Hp with ⟨%a, %d0, >Ha, >Hg, ⟨#Hs0, #Hbk⟩, >Hc, Hrt⟩ Hclose
  unfold srvWTStockInv
  iinv Hs with ⟨%m, %n, >#Hm, >Hn, >%Hb⟩ Hclose2
  ihave %Hma := monoNatLbOwn_valid γp.cnt 1 a m $$ Hc Hm
  ihave %Hka := monoNatLbOwn_valid γp.cnt 1 a k $$ Hc Hk
  icases receipt_add_one_lt a $$ [Hr Ha] with ⟨%Hlt, Ha⟩
  · iframe
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := Hma.2; omega⟩
  icases wbToks_split d n' $$ Hn with ⟨Ht, Hn⟩
  imod mono_nat_own_update (a + 1) (by omega) $$ Hc with ⟨Hc, #Hlb⟩
  imod Hclose2 $$ [Hn] with -
  · inext
    iexists a + 1, n'
    iframe Hlb Hn
    ipureintro; have := Hma.2; omega
  imod Hclose $$ [Ha Hg Hc Hrt] with -
  · inext
    iexists a + 1, d0
    iframe Ha Hg Hs0 Hbk Hc Hrt
  imodintro
  iframe Ht
  iapply monoNatLbOwn_le (k + 1) (by have := Hka.2; omega) $$ Hlb

/-- **A write-back supply of a backend with a stock** (M2's item 15, stage B): persistent, good
after any number of swaps (moved from the step's Draft). (Strict M1, 2026-11-05: until then mvcc's
`kbWTSupplyM (some d)`, the compaction job's supply, which is now mvcc's own, in
`mvccBackendFor`; the supply stated over the backend's tokens.) -/
theorem wbSupply_of_stock (E : apply.AEnv GF) (γp : WTNames) (d : mvcc.KBReal) :
    srvWTPool (GF := GF) E γp ∗ srvWTStockInv γp.cnt d ⊢ □ (⧗ 1 ={⊤}=∗ backend.wbTok d.γB) := by
  iintro ⟨#Hp, #Hs⟩
  iintro !> Hr
  imod monoNatLbOwn_0 (GF := GF) γp.cnt with #H0
  imod srvWTStock_take E γp d 0 $$ Hp Hs Hr H0 with ⟨Ht, -⟩
  imodintro
  iexact Ht

/-- **The current backend's stock** (M2's item 15, stage B): a taker's part of `E.γbe` at `d` agrees
with the budget's, whose stock fact (under the budget's `▷`: a later credit) is `d`'s. -/
theorem srvWTPool_stockOf (E : apply.AEnv GF) (γp : WTNames) (d : mvcc.KBReal) (dq : DFrac) :
    ⊢ srvWTPool (GF := GF) E γp -∗ £ 1 -∗ dghostVar E.γbe dq (bkKey d) ={⊤}=∗
      srvWTStockInv γp.cnt d ∗ dghostVar E.γbe dq (bkKey d) := by
  iintro #Hp Hlc Hg
  ihave #Hp' := Hp
  unfold srvWTPool
  iinv Hp' with ⟨%a, %d0, >Ha, >Hg0, ⟨#Hs0, #Hbk⟩, >Hc, Hrt⟩ Hclose
  ihave %Hdd := dghostVar_agree E.γbe (bkKey d) dq (bkKey d0) _ $$ Hg Hg0
  have hst : srvWTStockInv (GF := GF) γp.cnt d0 = srvWTStockInv γp.cnt d := by
    unfold srvWTStockInv; simp only [bkKey, Prod.mk.injEq] at Hdd; rw [Hdd.1]
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvWTN) $$ Hlc Hs0 with #Hs1
  imod Hclose $$ [Ha Hg0 Hc Hrt] with -
  · inext
    iexists a, d0
    iframe Ha Hg0 Hs0 Hbk Hc Hrt
  rw [← hst]
  imodintro
  iframe Hs1 Hg

/-- **One write-back token of the current backend `d` for the entry at `v + 1`** (S7b): the
taker's part of `E.γbe` at `d` agrees with the budget's; from the lower bound at `v` to one at
`v + 1`. -/
theorem srvWTPool_take_at_d (E : apply.AEnv GF) (γp : WTNames) (d : mvcc.KBReal) (dq : DFrac)
    (v : w64) (hv : uint.Z v + 1 < 2 ^ 64) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvWTAt γp.cnt v -∗ dghostVar E.γbe dq (bkKey d) ={⊤}=∗
      backend.wbTok d.γB ∗ srvWTAt γp.cnt (v + W64 1) ∗ dghostVar E.γbe dq (bkKey d) := by
  iintro #Hp Hr Hlc #Hv Hg
  imod srvWTPool_stockOf E γp d dq $$ Hp Hlc Hg with ⟨#Hs, Hg⟩
  unfold srvWTAt
  imod srvWTStock_take E γp d (uint.nat v) $$ Hp Hs Hr Hv with ⟨Ht, #Hlb⟩
  imodintro
  iframe Ht Hg
  iapply monoNatLbOwn_le (uint.nat (v + W64 1)) (by
    have h1 := uint_nat_eq (v + W64 1)
    have h2 := uint_nat_eq v
    have : uint.Z (v + W64 1) = uint.Z v + 1 := by word
    omega) $$ Hlb

/-- (2026-10-19, D21 M3) **One write token for the entry at `v + 1`**: as `srvWTPool_take`, from
the apply thread's lower bound at `v` to one at `v + 1`; (S7b) at the apply thread's backend (its
applier state's part of `s.be`, `srvBeOwn`). -/
theorem srvWTPool_take_at (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (γw : GName)
    (x : apply.ApplyKV)
    (v : w64) (hv : uint.Z v + 1 < 2 ^ 64) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvWTAt γp.cnt v -∗ srvApplyKV s E γw γA lw x ={⊤}=∗
      srvWT E ∗ srvWTAt γp.cnt (v + W64 1) ∗ srvApplyKV s E γw γA lw x := by
  iintro #Hp Hr Hlc #Hv HKV
  icases srvApplyKV_beOwn s E γw x $$ HKV with ⟨Hbo, HKV⟩
  icases srvBeOwn_frag s E $$ Hbo with ⟨%d, %Hd, Hg, Hbo⟩
  imod srvWTPool_take_at_d E γp d _ v hv $$ Hp Hr Hlc Hv Hg with ⟨Ht, #Hlb, Hg⟩
  ihave Hbo := Hbo $$ Hg
  ihave HKV := HKV $$ Hbo
  imodintro
  iframe HKV Hlb
  iunfold srvWT
  iexists d
  iunfold apply.bkWT
  iframe Ht
  ipureintro; exact Hd

/-- (D22 J5, 2026-10-26) **One write token, the count raised by one** (`srvWTPool_take_at` over the
count `srvWTTaken`, with no bound on it: the count is a natural number). -/
theorem srvWTPool_take_n (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (γw : GName)
    (x : apply.ApplyKV)
    (n : Nat) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvWTTaken γp.cnt n -∗ srvApplyKV s E γw γA lw x ={⊤}=∗
      srvWT E ∗ srvWTTaken γp.cnt (n + 1) ∗ srvApplyKV s E γw γA lw x := by
  iintro #Hp Hr Hlc #Hv HKV
  icases srvApplyKV_beOwn s E γw x $$ HKV with ⟨Hbo, HKV⟩
  icases srvBeOwn_frag s E $$ Hbo with ⟨%d, %Hd, Hg, Hbo⟩
  imod srvWTPool_stockOf E γp d _ $$ Hp Hlc Hg with ⟨#Hs, Hg⟩
  unfold srvWTTaken
  imod srvWTStock_take E γp d n $$ Hp Hs Hr Hv with ⟨Ht, #Hlb⟩
  ihave Hbo := Hbo $$ Hg
  ihave HKV := HKV $$ Hbo
  imodintro
  iframe HKV Hlb
  iunfold srvWT
  iexists d
  iunfold apply.bkWT
  iframe Ht
  ipureintro; exact Hd

/-- (D22 S-l sender, 2026-10-22) **A write token for a receipt, for no entry** at the current
backend `d` (S7b): the merged snapshot's two write-backs (`KV().Commit()`'s `ForceCommit`,
`be.Snapshot()`'s own commit) are paid from the pool, a Go step's receipt each, as an entry's is
(`srvWTPool_take_at`); the count of tokens taken grows past the applied index, whose lower bound
(`srvWTAt`) stays one. -/
theorem srvWTPool_take_extra_d (E : apply.AEnv GF) (γp : WTNames) (d : mvcc.KBReal) (dq : DFrac) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ dghostVar E.γbe dq (bkKey d) ={⊤}=∗
      backend.wbTok d.γB ∗ dghostVar E.γbe dq (bkKey d) := by
  iintro #Hp Hr Hlc Hg
  imod srvWTPool_stockOf E γp d dq $$ Hp Hlc Hg with ⟨#Hs, Hg⟩
  imod monoNatLbOwn_0 (GF := GF) γp.cnt with #H0
  imod srvWTStock_take E γp d 0 $$ Hp Hs Hr H0 with ⟨Ht, -⟩
  imodintro
  iframe Ht Hg

/-- `srvWTPool_take_extra_d` at the apply thread's backend (`srvBeOwn`). -/
theorem srvWTPool_take_extra (s : Loc) (E : apply.AEnv GF) (γp : WTNames) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvBeOwn s E lw ={⊤}=∗
      srvWT E ∗ srvBeOwn s E lw := by
  iintro #Hp Hr Hlc Hbo
  icases srvBeOwn_frag s E $$ Hbo with ⟨%d, %Hd, Hg, Hbo⟩
  imod srvWTPool_take_extra_d E γp d _ $$ Hp Hr Hlc Hg with ⟨Ht, Hg⟩
  ihave Hbo := Hbo $$ Hg
  imodintro
  iframe Hbo
  iunfold srvWT
  iexists d
  iunfold apply.bkWT
  iframe Ht
  ipureintro; exact Hd

/-- (D22 S-l sender) **The merged snapshot's two write tokens**, for two receipts. -/
theorem srvWTPool_take_two (s : Loc) (E : apply.AEnv GF) (γp : WTNames) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ ⧗ 1 -∗ £ 1 -∗ £ 1 -∗ srvBeOwn s E lw ={⊤}=∗
      srvWT E ∗ srvWT E ∗ srvBeOwn s E lw := by
  iintro #Hp Hr1 Hr2 Hlc1 Hlc2 Hbo
  imod srvWTPool_take_extra s E γp $$ Hp Hr1 Hlc1 Hbo with ⟨Ht1, Hbo⟩
  imod srvWTPool_take_extra s E γp $$ Hp Hr2 Hlc2 Hbo with ⟨Ht2, Hbo⟩
  imodintro
  iframe Ht1 Ht2 Hbo

/-- (2026-10-19, D21 M3) **The applied index is below the receipts' bound**: at most the tokens
taken, each with its receipt. -/
theorem srvWTPool_bound (E : apply.AEnv GF) (γp : WTNames) (v : w64) :
    ⊢ srvWTPool (GF := GF) E γp -∗ srvWTAt γp.cnt v ={⊤}=∗ ⌜uint.Z v < receiptBound GF⌝ := by
  iintro #Hp #Hv
  unfold srvWTPool
  iinv Hp with ⟨%a, %d, >Ha, >Hg, ⟨#Hs, #Hbk⟩, >Hc, Hrt⟩ Hclose
  unfold srvWTAt
  icases monoNatLbOwn_valid γp.cnt 1 a (uint.nat v) $$ Hc Hv with %Hva
  replace Hva := Hva.2
  ihave %Hlt := receipt_lt a $$ Ha
  imod Hclose $$ [Ha Hg Hc Hrt] with -
  · inext
    iexists a, d
    iframe Ha Hg Hs Hbk Hc Hrt
  imodintro
  ipureintro
  have := uint_nat_eq v
  omega

/-- (D22 J5) **The count is below the receipts' bound** (`srvWTPool_bound` over the count). -/
theorem srvWTPool_bound_n (E : apply.AEnv GF) (γp : WTNames) (n : Nat) :
    ⊢ srvWTPool (GF := GF) E γp -∗ srvWTTaken γp.cnt n ={⊤}=∗ ⌜n < receiptBound GF⌝ := by
  iintro #Hp #Hv
  unfold srvWTPool
  iinv Hp with ⟨%a, %d, >Ha, >Hg, ⟨#Hs, #Hbk⟩, >Hc, Hrt⟩ Hclose
  unfold srvWTTaken
  icases monoNatLbOwn_valid γp.cnt 1 a n $$ Hc Hv with %Hva
  replace Hva := Hva.2
  ihave %Hlt := receipt_lt a $$ Ha
  imod Hclose $$ [Ha Hg Hc Hrt] with -
  · inext
    iexists a, d
    iframe Ha Hg Hs Hbk Hc Hrt
  imodintro
  ipureintro
  omega

/-- (I-R; D67 layer 4b, lead 8, ledger 11ae0cb3d21; the scratch's `producer_off`, and today's lend) **The post-lock
hook's run from its contract, at the names' mode**, for a caller holding the batch lock of the backend `d`: at
`γ.rd = true` the run lends the batch lock holder's read (`BL = apply.bkRd d`), which the contract takes at `b`'s
location (`b = srvBeIface d.be`) and the physical names' backend (4a's pins `γ.ph.bn = d.γB`, `γ.ph.bP = d.P`); at
`γ.rd = false` the contract lends nothing and the run frames any `BL` through. -/
theorem hookSpec_runOpt (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName) (f : GoFunc)
    (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d)
    (qo : Option Qp) :
    hookSpec γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ srvCITriple0 cl i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL := by
  simp only [applyThreadOpt_eq_Q]
  cases hr : γ.rd
  · iintro #Hhook
    iapply mvcc.api.hookRun_lend
    iapply (mvcc.api.hookRun_of_triple _ _ _ _ _ hf)
    iunfold hookSpec at Hhook
    ihave #Hh := Hhook $$ %(qo.getD (1 : Qp).half) %st %i %t %rt %b %Loc.null %Loc.null %(default : backend.DBNames) %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) %false
    rw [hookRd_false, rdHeld_false γ γ.ph.bn γ.ph.bP Loc.null Loc.null _ _ hr]
    imodintro
    iintro %Φ !> ⟨HP, Hst, Happ, Hrtm, Hbe, Hl, %Hf, #Hct, Hu⟩ HΦ
    iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl] [Hu HΦ]
    · iframe HP Hst Happ Hrtm Hbe Hl Hct
      isplitr
      · ipureintro; exact Hf
      isplitr
      · ipureintro; exact ⟨fun h => Bool.noConfusion h, fun _ h => absurd (hr ▸ h) (by decide)⟩
      iempintro
    inext
    iintro ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, -⟩
    iapply HΦ
    iframe Hdone Hst Happ Hrtm Hbe Hl Hu
  · obtain ⟨hn, hp, hb, hBL⟩ := hrd hr
    subst hBL
    rw [mvcc.api.hookRun_some _ _ _ _ _ hf]
    iintro #Hhook
    iunfold hookSpec at Hhook
    iintro !> %rtx %rv %Φ !> ⟨HP, ⟨Hst, Happ, Hrtm, Hbe, Hl, %Hf, #Hct, Hu⟩, Hbl⟩ HΦ
    iunfold apply.bkRd at Hbl
    iunfold backend.rtHeldBL at Hbl
    icases Hbl with ⟨%nm, Hbl⟩
    ihave #Hh := Hhook $$ %(qo.getD (1 : Qp).half) %st %i %t %rt %b %d.be %rtx %nm %rv %false
    rw [hookRd_false, rdHeld_true γ γ.ph.bn γ.ph.bP d.be rtx nm rv hr, hn, hp]
    iapply Hh $$ [HP Hst Happ Hrtm Hbe Hl Hbl] [Hu HΦ]
    · iframe HP Hst Happ Hrtm Hbe Hl Hct Hbl
      ipureintro; exact ⟨Hf, fun h => Bool.noConfusion h, fun _ _ => hb⟩
    inext
    iintro ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hbl⟩
    ihave Hbl := backend.rtHeldBL_intro d.γB d.P d.be rtx rv $$ Hbl
    iapply HΦ
    iframe Hdone Hst Happ Hrtm Hbe Hl Hu Hbl

/-- `hookSpec_runOpt` at the default share. -/
theorem hookSpec_run (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName) (f : GoFunc)
    (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface) (U : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d) :
    hookSpec γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThread γ st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ srvCITriple0 cl i t rt ∗ U)
        iprop(hookDone γ TM ∗ applyThread γ { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ U)
        BL :=
  hookSpec_runOpt γ ci cl TM lw f d st i t rt b U BL hf hrd none

end defs_lc

end EtcdGrove
end Perennial
