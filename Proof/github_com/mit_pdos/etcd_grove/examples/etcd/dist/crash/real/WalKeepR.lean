/- Lean-first (no Rocq counterpart).

**The restart's WAL store** (raftcrash piece 4, v3; ledger 2de0ebc413a and its amendment dc289cfaa8d; I-W). This is the
sibling of m1's fresh-path store (`m1/WalU.lean`, which is unchanged). It holds the WAL of a member booted at an image
from `walOpen` (the WAL found at rest with a `Save`) until raft's `RestartNode` (`bootstrap.go:675`) takes the history.
It shares m1's definitions where they mean the same thing:
- the auxiliary names: the `Aux` layout of `γw`. The handed bit is fixed at allocation, and its quarter is the facade's
  `WH = walHandedU γw`, minted at `walOpen` before the WAL is opened. The open WAL's tie is the pin slot
  `(auxOf γw).2.1` at type `PinR` (the incarnation and the tie), and the record slot holds `sdAtR` (ledger amendment 2);
  the fifth slot `(auxOf γw).2.2.2.2`, m1's `lendArm` token, is the restart store's own **record of its history at
  rest** `histAtR` (ledger piece 4 amendment 5; the restart store lends nothing through it);
- the at-rest WAL: `walRestRep`'s saved arm is the closed arm, and `walRestW` is the crash's output;
- the lent marker `walLentAt` (`walLentImgK`, piece 3).

Its representation (`walRepRS`) is one of:
- **closed**: `walRestRep`'s saved arm, the files at rest, before `wal.Open` (`bootstrap.go:848`);
- **open at restart**: the WAL open as `h` from `openWALFromSnapshot` (`walReopened`, as a history) until `RestartNode`:
  its history authority `walHistH h Hs true`, synced to `m0`, with the abstract state recomputed from the history
  (`walAbsOfHist h.md Hs m0`; crash-dev v2: no second copy). C12's catch-up writes are the store's steps
  (ledger 2de0ebc413a, item 4).
- **dropped** (ledger piece 4 amendment 4): `RecordSnapshotDrop`'s drop record committed, unsynced, no handle yet
  (`walDropRepAt`), between the drop's commit and the handle step.

After `RestartNode` the store is **lent** (`storeLentR`): raft's durable invariant `rnDurInvK` holds the history and the
abstract state's ghost variable whole (`rnDurK_allocH.law`). The store keeps the lent marker `walLentAt` and the
area's crash token, which is what the lent crash `walKeep_crashK_img` needs (`walLentImgK`).

Defs tier: definitions only.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepImg
public import Perennial.Ghost.DGhostVar
public import Perennial.Ghost.SavedProp

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walLentAt walOkFrom)
open WalU (auxOf HandV walRestRep)

section reps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **Whether the WAL has a `Save` that wrote something** (an image's WAL: `walOpen`'s premise `¬ allBlank`): the
abstract state is made, with a non-empty history. -/
def walSavedAbs : WalAbs → Prop
  | .made _ (_ :: _) _ => True
  | _ => False

/-- `walOpen`'s premise (`¬ allBlank (hist (αw w))`, an image's WAL) gives a saved `w`: the closed arm's fact. -/
theorem walSavedAbs_of_notBlank {w : WalAbs}
    (h : ¬ Perennial.EtcdGrove.Skel.Model.allBlank skelP (Perennial.EtcdGrove.Skel.Model.hist (walOf w))) :
    walSavedAbs w := by
  unfold Perennial.EtcdGrove.Skel.Model.allBlank at h
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · exact (h (walOf_hist_nil.2 (.inl rfl))).elim
  · exact (h (walOf_hist_nil.2 (.inr ⟨md, m, rfl⟩))).elim
  · trivial

/-- **The restart store's pin** (I-W; ledger amendment 2 and its follow-up): the WAL's incarnation, and the open WAL's
tie (`none` while closed). The pin slot `(auxOf γw).2.1`, store ½ and code ½. -/
abbrev PinR : Type := Nat × HandV

/-- **The at-rest WAL at the incarnation `i` and the history `Hs`** (`walRestRep`'s saved arm with its incarnation and
history exposed: the reads `wal.Exist`/`Unsaved`/`ValidSnapshotEntries` take it up front; the history is the store's
record `histAtR`, ledger piece 4 amendment 5). -/
def walRestRepAt (a : WalA GF) (i : Nat) (Hs : WalHist) : WalAbs → IProp GF
  | .made md (c :: H) m =>
      iprop(∃ (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hs false ∗
        ⌜md = walMetaEnc id cid ∧ m = (Robust.walNz Hs).length ∧ c :: H = Robust.walReadsOf Hs⌝)
  | _ => iprop(False)

instance walRestRepAt_timeless (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    Timeless (walRestRepAt a i Hs w) := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestRepAt] <;> infer_instance

/-- A saved at-rest WAL is at some incarnation and history, and back. -/
theorem walRestRep_at (a : WalA GF) (w : WalAbs) (hs : walSavedAbs w) :
    walRestRep a w ⊣⊢ ∃ i Hs, walRestRepAt a i Hs w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · cases hs
  · cases hs
  · simp only [walRestRep, walRestRepAt]
    constructor
    · iintro ⟨%i, %σ, %id, %cid, %Hs, Hf, %h⟩
      iexists i, Hs, σ, id, cid
      iframe Hf; ipureintro; exact h
    · iintro ⟨%i, %Hs, %σ, %id, %cid, Hf, %h⟩
      iexists i, σ, id, cid, Hs
      iframe Hf; ipureintro; exact h

/-- **The dropped files at the incarnation `i`** (I-W; ledger 2026-12-12, piece 4 amendment 4: the restart store's
`dropped` arm, its pin's tie still `none`): `RecordSnapshotDrop` committed its drop record (unsynced) at a history `Hs`
that left one pending, and no handle is made yet: the files `walFilesK … Hs true` (synced at `|Hs|`, their facts at
`walRestartHist Hs`; the WAL part of the server rows' `.files true`), at the state the restart history reads at `|Hs|`
(`walAbsOfHist_restartHist`: the closed state's reads with the last once more, the mark unchanged). Between the drop's
commit (closed → dropped) and the handle step (dropped → open). -/
def walDropRepAt (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) : IProp GF :=
  iprop(∃ (σ : StorContents) (id cid : w64),
    ⌜walNeedsDrop Hs ∧ Robust.walNz Hs ≠ [] ∧ w = walAbsOfHist (walMetaEnc id cid) (walRestartHist Hs) Hs.length⌝ ∗
    walFilesK a id cid i σ Hs true)

instance walDropRepAt_timeless (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    Timeless (walDropRepAt a i Hs w) := by
  unfold walDropRepAt; infer_instance

/-- **The restart store's representation** (I-W; see the module's docstring), at the pin `p` and the store's history
at rest `Hs0` (its record `histAtR`, ledger piece 4 amendment 5; the closed and dropped arms are at it, the open arm,
past the drop, at the open handle's history):
- closed (`p = (i, none)`): `walRestRepAt a i Hs0 w`, the files at rest at incarnation `i`, at a saved `w`;
- open at restart (`p` names the open WAL `h`): the history authority `walHistH h Hs true`, synced to `m0 ≥ 1`, each
  prefix from `m0` on a crash may keep well formed (`walOkFrom`), and `w` the state recomputed from it;
- dropped (`p = (i, none)`; ledger piece 4 amendment 4): `walDropRepAt a i Hs0 w`, the drop record committed, no
  handle.
  Last, so the closed and open arms keep their positions. -/
def walRepRS (a : WalA GF) (p : PinR) (Hs0 : WalHist) (w : WalAbs) : IProp GF :=
  iprop((⌜p.2 = none ∧ walSavedAbs w⌝ ∗ walRestRepAt a p.1 Hs0 w) ∨
    (∃ (h : WalH GF) (Hs : WalHist) (m0 : Nat),
      ⌜p = (h.γ.inc, some (h.γ.inc, h.γh, h.md)) ∧ h.toWalA = a ∧ 1 ≤ m0 ∧ m0 ≤ Hs.length ∧ walOkFrom m0 Hs ∧
        w = walAbsOfHist h.md Hs m0⌝ ∗
      walHistH h Hs true ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m0) ∨
    (⌜p.2 = none⌝ ∗ walDropRepAt a p.1 Hs0 w))

/-- **The keep's facts at the store's state `w`** (I-W, I-S; ledger amendment 2; what `walKeep_crash.spec`'s post gives
of the state before the crash): a committed bound `C` of cluster `cl`, K1's WAL slice `WOk C (αw w) A`, and the
certificates `sd` of the records `A`. `walOpen` gives them at the at-rest `w`; C12's write steps re-establish them. -/
def storeCertR (cl : Cluster) (sd : w64 → IProp GF) (w : WalAbs) : IProp GF :=
  iprop(∃ (C : List LogEntry) (A : List Nat), skelClb cl C ∗
    ⌜Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A⌝ ∗
    □ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j)

instance storeCertR_persistent (cl : Cluster) (sd : w64 → IProp GF) (w : WalAbs) :
    Persistent (storeCertR cl sd w) := by
  unfold storeCertR; infer_instance

/-- **The restart store's record at rest, raw** (I-W; ledger 2026-12-12, piece 4 amendments 5 and 6): the history `Hs`
of the WAL `walOpen` found and the name `γt` of the store's saved torn fact (`tornAtR`), fixed at `storeR_alloc`
(persistent: a discarded `dghostVar`). Its slot is the fifth auxiliary name `(auxOf γw).2.2.2.2`, which m1's fresh
store uses for its `lendArm` token; the restart store lends nothing through it: this record is its only use there. -/
def histRecR (γw : GName) (Hs : WalHist) (γt : GName) : IProp GF :=
  dghostVar (GF := GF) (auxOf γw).2.2.2.2 .discard (Hs, γt)

instance histRecR_persistent (γw : GName) (Hs : WalHist) (γt : GName) :
    Persistent (histRecR (GF := GF) γw Hs γt) := by
  unfold histRecR; infer_instance

instance histRecR_timeless (γw : GName) (Hs : WalHist) (γt : GName) :
    Timeless (histRecR (GF := GF) γw Hs γt) := by
  unfold histRecR; infer_instance

/-- Two raw records of one store agree. -/
theorem histRecR_agree (γw : GName) (Hs Hs' : WalHist) (γt γt' : GName) :
    ⊢ histRecR (GF := GF) γw Hs γt -∗ histRecR γw Hs' γt' -∗ ⌜Hs = Hs' ∧ γt = γt'⌝ := by
  iintro H1 H2
  iunfold histRecR at H1 H2
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.2 (Hs, γt) _ (Hs', γt') _ $$ H1 H2
  ipureintro
  exact Prod.mk.inj h

/-- **The restart store's record of its history at rest** (I-W; ledger 2026-12-12, piece 4 amendment 5): the
history `Hs` of the WAL `walOpen` found, fixed at `storeR_alloc` (`histRecR`'s first component). The closed and
dropped arms of `walRepRS` are at it, so the open's calls (`Open`, `ReadAll`, `RecordSnapshotDrop`, the handle step)
see one history, with its snapshot records (which the abstract state's reads do not fix). -/
def histAtR (γw : GName) (Hs : WalHist) : IProp GF :=
  iprop(∃ γt : GName, histRecR γw Hs γt)

instance histAtR_persistent (γw : GName) (Hs : WalHist) : Persistent (histAtR (GF := GF) γw Hs) := by
  unfold histAtR; infer_instance

instance histAtR_timeless (γw : GName) (Hs : WalHist) : Timeless (histAtR (GF := GF) γw Hs) := by
  unfold histAtR; infer_instance

/-- Two records of one store agree. -/
theorem histAtR_agree (γw : GName) (Hs Hs' : WalHist) :
    ⊢ histAtR (GF := GF) γw Hs -∗ histAtR γw Hs' -∗ ⌜Hs = Hs'⌝ := by
  iintro H1 H2
  iunfold histAtR at H1 H2
  icases H1 with ⟨%γt, H1⟩
  icases H2 with ⟨%γt', H2⟩
  ihave %h := histRecR_agree γw Hs Hs' γt γt' $$ H1 H2
  ipureintro; exact h.1

/-- **The restart store's record of its torn status at rest** (I-W; ledger 2026-12-12, piece 4 amendment 6): the
store's record (`histRecR`) names a discarded saved proposition, allocated by `storeR_alloc`, whose content is the
torn fact of the store's own area `a` and incarnation `i` (`walTornI a.dir i` at `a`'s instances). Fixed at
allocation, as `histAtR` and `sdAtR` are; it records no state that changes, so it is neither an overlay ghost nor a
lent mode. It is how a torn fact found by a read at the code's area (`RestartWI.tornR`'s realization, `tornRR`) is
known again at the code's area later, from `γw` alone (`tornRR_at`). Persistent. -/
def tornAtR (γw : GName) (a : WalA GF) (i : Nat) : IProp GF :=
  iprop(∃ (Hs : WalHist) (γt : GName), histRecR γw Hs γt ∗
    savedPropOwn (GF := GF) γt .discard
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i))

instance tornAtR_persistent (γw : GName) (a : WalA GF) (i : Nat) : Persistent (tornAtR (GF := GF) γw a i) := by
  unfold tornAtR; infer_instance

/-- **`RestartWI.tornR`'s realization: the WAL met a torn record** (I-W; ledger 2026-12-12, piece 4 amendment 6): the
store's saved torn fact (`tornAtR`'s proposition, named by the store's record) holds. Persistent. -/
def tornRR (γw : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (γt : GName) (P : IProp GF), histRecR γw Hs γt ∗ savedPropOwn (GF := GF) γt .discard P ∗ □ P)

instance tornRR_persistent (γw : GName) : Persistent (tornRR (GF := GF) γw) := by
  unfold tornRR; infer_instance

/-- A torn fact at the store's area and incarnation is the store's torn record. -/
theorem tornRR_intro (γw : GName) (a : WalA GF) (i : Nat) :
    ⊢ tornAtR (GF := GF) γw a i -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) -∗ tornRR γw := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha #Ht
  iunfold tornAtR at Ha
  icases Ha with ⟨%Hs, %γt, #Hr, #Hp⟩
  iunfold tornRR
  iexists Hs, γt, (WalFs.walTornI a.dir i)
  iframe Hr Hp
  iexact Ht

/-- `walTornI` is timeless (a persistent ghost-map element). -/
instance walTornI_timelessR (Wg : WalFs.WalGS GF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (dir : GoString) (i : Nat) : Timeless (WalFs.walTornI (W := Wg) dir i) := by
  unfold WalFs.walTornI; infer_instance

/-- **The store's torn record at the code's area** (I-W; ledger 2026-12-12, piece 4 amendment 6): the saved
propositions agree under a later, and `walTornI` is timeless, so the torn fact holds at the area and incarnation the
store recorded, under `◇` only (no later credit). -/
theorem tornRR_at (γw : GName) (a : WalA GF) (i : Nat) :
    ⊢ tornRR (GF := GF) γw -∗ tornAtR γw a i -∗
      ◇ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hn Ha
  iunfold tornRR at Hn
  iunfold tornAtR at Ha
  icases Hn with ⟨%Hs, %γt, %P, #Hr, #Hp, #HP⟩
  icases Ha with ⟨%Hs', %γt', #Hr', #Hp'⟩
  ihave %h := histRecR_agree γw Hs Hs' γt γt' $$ Hr Hr'
  obtain ⟨-, rfl⟩ := h
  ihave #Heq := saved_prop_agree γt DFrac.discard DFrac.discard P (WalFs.walTornI a.dir i) $$ Hp Hp'
  ihave Ht : ▷ WalFs.walTornI a.dir i $$ [HP]
  · inext
    ihave Hiff := internalEq_iff _ _ $$ Heq
    icases Hiff with ⟨Hiff, -⟩
    iapply Hiff $$ HP
  iapply (Timeless.timeless (P := WalFs.walTornI a.dir i)) $$ Ht

/-- **The restart store's core** (I-W, I-S): the store's half of the abstract state `w`, its representation at the
handle pin `p` and the history at rest `Hs0` (with its record `histAtR`), the area's crash token, the pin's half (the
code's handle holds the other), and the keep's facts at `w`. -/
def storeCoreR (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (w : WalAbs) (p : PinR) (Hs0 : WalHist), walAbsU (GF := GF) γw (1 : Qp).half w ∗ walRepRS a p Hs0 w ∗
    histAtR γw Hs0 ∗ WalFs.walCrashTok ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half p ∗ storeCertR cl sd w)

/-- **The restart store lent to raft** (I-W, I-R; `RestartNode`, `bootstrap.go:675`): raft's durable invariant holds
the open WAL `h`'s history, the abstract state's ghost variable whole and the reads' certificates
(`rnDurK_allocH.law`). The store keeps the lent marker at the synced mark `m ≥ 1` (`walLentAt`, as `walLentImgK`), the
area's crash token, and the pin's half at `h`. -/
def storeLentR (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (m : Nat), walLentAt h h.md m ∗ WalFs.walCrashTok ∗
    ghostVar (auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗ ⌜h.toWalA = a ∧ 1 ≤ m⌝)

/-- The restart store's namespace (disjoint from m1's `walStoreUN`, `memberUN`, `freshCellN`). -/
abbrev walStoreRN : Namespace := nroot .@ "etcdWalStoreR"

/-- **I-W at a restart: the restart store's invariant** (see the module's docstring), at the member's cluster `cl` and
the certificates `sd` of the WAL's snapshot records. Its body is the core (closed or open at restart) or lent; after a
crash, the crash token `(auxOf γw).1` (the keep's `tokW`). -/
def storeInvR (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) : IProp GF :=
  inv walStoreRN iprop(storeCoreR a γw cl sd ∨ storeLentR a γw ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1)

instance storeInvR_persistent (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) :
    Persistent (storeInvR a γw cl sd) := by
  unfold storeInvR; infer_instance

instance walRepRS_timeless (a : WalA GF) (p : PinR) (Hs0 : WalHist) (w : WalAbs) :
    Timeless (walRepRS a p Hs0 w) := by
  unfold walRepRS; infer_instance

/-- The keep's facts are timeless at timeless certificates (`srvSnapSd`'s are own-based), so the store's steps open
it without a later. -/
instance storeCertR_timeless (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (w : WalAbs) :
    Timeless (storeCertR cl sd w) := by
  unfold storeCertR Perennial.EtcdGrove.Robust.SDK; infer_instance

instance storeCoreR_timeless (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] : Timeless (storeCoreR a γw cl sd) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeCoreR; infer_instance

instance storeLentR_timeless (a : WalA GF) (γw : GName) : Timeless (storeLentR a γw) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeLentR; infer_instance

/-- **The keep's record** (`RestartWI.sdAt`; I-W, I-S; ledger amendment 2): the store `γw` is at the data store's
names `γd γf` (its certificates are `srvSnapSd γd γf`'s). Persistent: the record slot `(auxOf γw).2.2.2.1`,
discarded. -/
def sdAtR (γw γd γf : GName) : IProp GF :=
  dghostVar (GF := GF) (auxOf γw).2.2.2.1 .discard (γd, γf)

instance sdAtR_persistent (γw γd γf : GName) : Persistent (sdAtR (GF := GF) γw γd γf) := by
  unfold sdAtR; infer_instance

/-- Two records of one store agree. -/
theorem sdAtR_agree (γw γd γf γd' γf' : GName) :
    ⊢ sdAtR (GF := GF) γw γd γf -∗ sdAtR γw γd' γf' -∗ ⌜γd = γd' ∧ γf = γf'⌝ := by
  iintro H1 H2
  iunfold sdAtR at H1 H2
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.1 (γd, γf) _ (γd', γf') _ $$ H1 H2
  ipureintro
  exact Prod.mk.inj h

end reps

/-! ## The restart's drop record (I-W): the abstract state reads its last state once more

`openWALFromSnapshot`'s `RecordSnapshotDrop` (`bootstrap.go:854`) appends a drop record when the read left one pending
(`walRestartHist`). A drop record writes a record (`walWrites`), and reads back the state before it
(`walRead_restartHist`), so the abstract state gains a copy of its last read, the sync mark unchanged. K1's slice `WOk`
and the keep's facts `storeCertR` hold of it from the state before (no new read; the mark within the longer history):
the open step moves the store's state there at the drop's commit, with both halves of `walAbsU`. (Arm `U`'s `armU` is
not involved: at a restart the member invariant is in arm `R`, which holds no `walAbsU`.) -/

section drop
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The restart's history reads its last state once more** (I-W): when a drop is pending, one more entry, the
history's last read; otherwise the same. At a history that wrote a record (a saved WAL). -/
theorem walReadsOf_restartHist (Hs : WalHist) (hnz : Robust.walNz Hs ≠ []) :
    Robust.walReadsOf (walRestartHist Hs) =
      Robust.walReadsOf Hs ++ (if walNeedsDrop Hs then (Robust.walReadsOf Hs).getLast?.toList else []) := by
  by_cases hd : walNeedsDrop Hs
  · have hr := walRead_restartHist Hs
    unfold walRestartHist at hr ⊢
    rw [if_pos hd] at hr ⊢
    rw [if_pos hd, Robust.walReadsOf_snoc_writes Hs (o := .drop (walLastHS Hs)) rfl, hr]
    congr 1
    unfold Robust.walReadsOf
    have hl : (Robust.walReadsOfOps (Robust.walNz Hs)).length = (Robust.walNz Hs).length := Robust.walReadsOfOps_length _
    have hpos : 0 < (Robust.walNz Hs).length := List.length_pos_iff.2 hnz
    rw [List.getLast?_eq_getElem?, hl, Robust.walReadsOfOps_getElem?, if_pos (by omega),
      Nat.sub_add_cancel hpos, List.take_length, Robust.walRead_walNz]
    rfl
  · unfold walRestartHist
    simp [hd]

/-- **The open state after the drop** (I-W): the restart's history at the files' synced mark `|Hs|` is the closed
state with its last read once more when a drop is pending. -/
theorem walAbsOfHist_restartHist (md : Robust.WalMeta) (Hs : WalHist) (hnz : Robust.walNz Hs ≠ []) :
    Robust.walAbsOfHist md (walRestartHist Hs) Hs.length =
      .made md (Robust.walReadsOf Hs ++ (if walNeedsDrop Hs then (Robust.walReadsOf Hs).getLast?.toList else []))
        (Robust.walNz Hs).length := by
  unfold Robust.walAbsOfHist
  rw [walReadsOf_restartHist Hs hnz]
  have ht : (walRestartHist Hs).take Hs.length = Hs := by
    unfold walRestartHist; split <;> simp
  rw [ht]

/-- **K1's WAL slice holds after its last read is read once more** (I-W; `Model/Slices.lean`'s `WOk`): every
read-back state is one of before, and the mark is within the longer history. -/
theorem WOk_dupLast {P : Perennial.EtcdGrove.Skel.Model.Params} {C : List P.Ent} {md : P.Md}
    {H : List (Perennial.EtcdGrove.Skel.Model.RS P)} {m : Nat} {A : List Nat} (b : Bool)
    (h : Perennial.EtcdGrove.Skel.Model.WOk C (.made md H m) A) :
    Perennial.EtcdGrove.Skel.Model.WOk C (.made md (H ++ (if b then H.getLast?.toList else [])) m) A := by
  obtain ⟨hm, hs⟩ := h
  refine ⟨fun md' H' m' he => ?_, fun σ hσ => hs σ ?_⟩
  · cases he
    have := hm md H m rfl
    simp only [List.length_append]; omega
  · simp only [Perennial.EtcdGrove.Skel.Model.hist, List.mem_append] at hσ ⊢
    rcases hσ with hσ | hσ
    · exact hσ
    · split at hσ
      · exact List.mem_of_getLast? (Option.mem_toList.1 hσ)
      · simp at hσ

/-- `WOk_dupLast` at the real state, through `αw` (`walOf`). -/
theorem WOk_walOf_dupLast {C : List LogEntry} {md : Robust.WalMeta} {H : List StorContents} {m : Nat} {A : List Nat}
    (b : Bool) (h : Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf (.made md H m)) A) :
    Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C
      (walOf (.made md (H ++ (if b then H.getLast?.toList else [])) m)) A := by
  have e : (H ++ (if b then H.getLast?.toList else [])).map rsOf =
      H.map rsOf ++ (if b then (H.map rsOf).getLast?.toList else []) := by
    rw [List.map_append, List.getLast?_map]
    cases b
    · rfl
    · cases H.getLast? <;> rfl
  simp only [walOf_made] at h ⊢
  rw [e]
  exact WOk_dupLast b h

end drop

section dropK
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The keep's facts hold after the last read is read once more** (I-W, I-S): the same bound, records and
certificates (`WOk_walOf_dupLast`). -/
theorem storeCertR_dupLast (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta) (H : List StorContents) (m : Nat)
    (b : Bool) :
    storeCertR cl sd (.made md H m) ⊢ storeCertR cl sd (.made md (H ++ (if b then H.getLast?.toList else [])) m) := by
  unfold storeCertR
  iintro ⟨%C, %A, #HC, %hW, #HA⟩
  iexists C, A
  iframe HC HA
  ipureintro; exact WOk_walOf_dupLast b hW

end dropK

/-! ## The dropped arm's crash (ledger piece 4 amendment 4, "Crash from `dropped`") -/

section dropCrash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The prefix facts of a whole history are its crash facts from its end. -/
theorem walOkFrom_full {H : WalHist} (hr : (walRead H).isSome) (hcl : walCommitLe H) (hmo : walCommitMono H)
    (hix : walIdxLe (2 ^ 61 - 1) H) (hsp : SnapPos H) : walOkFrom H.length H := by
  intro j h1 h2
  have hj : j = H.length := by omega
  subst hj
  rw [List.take_length]
  exact ⟨hr, hcl, hmo, hix, hsp⟩

/-- **The store's crash, from the fact every arm shares** (I-W; ledger 2026-12-12, piece 4 amendments 4-6, "Invariant
first"): a store whose abstract state is the history `H`'s at the synced mark `m` (`walAbsOfHist`), with a write
by `m` (`walNz (H.take m) ≠ []`) and each prefix from `m` on well formed (`walOkFrom m H`), whose files a crash left
at a prefix `j` in `[m, |H|]` (the continuation `walFilesK_crash`/`walHistH_crashK` give), is at rest at the state
the prefix reads (`walRestRep`'s saved arm, incarnation `0`), a `walAbsCrash` successor (`walReadsOf_take`: a
prefix's reads are the reads' prefix). This is the abstract half of the crash of every arm of `walRepRS`; the arms
differ only in where the files are (at rest, or the open handle's), which is the resource half.
Not closed here (#92 7656021947): whether K1's `recover` reads the successor right (a successor reading only
`[snap m]` with no state record) is the keep crash law's, under G10's founder exclusion. -/
theorem walRestRep_ofPrefix (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (H : WalHist)
    (m j : Nat) (hnz : Robust.walNz (H.take m) ≠ []) (hok : walOkFrom m H) (hj : m ≤ j ∧ j ≤ H.length) :
    (∀ σ' : StorContents, ⌜walRead (H.take j) = some σ' ∧ walCommitLe (H.take j) ∧ walCommitMono (H.take j) ∧
        walIdxLe (2 ^ 61 - 1) (H.take j) ∧ SnapPos (H.take j)⌝ -∗
      walFilesK { a with W := W' } id cid 0 σ' (H.take j) false) ⊢
      ∃ w', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' := by
  iintro Hf
  obtain ⟨hr', hcl', hmo', hix', hsp'⟩ := hok j hj.1 hj.2
  obtain ⟨σ', hσ'⟩ := Option.isSome_iff_exists.1 hr'
  ihave HK := Hf $$ %σ' []
  · ipureintro; exact ⟨hσ', hcl', hmo', hix', hsp'⟩
  have hmono' := Robust.walNz_take_mono H hj.1
  have hpos : 0 < (Robust.walReadsOf (H.take j)).length := by
    rw [Robust.walReadsOf_length]
    have := List.length_pos_iff.2 hnz
    omega
  obtain ⟨c, H', hcH⟩ : ∃ c H', Robust.walReadsOf (H.take j) = c :: H' := by
    cases hq : Robust.walReadsOf (H.take j) with
    | nil => rw [hq] at hpos; simp at hpos
    | cons c H' => exact ⟨c, H', rfl⟩
  iexists (.made (walMetaEnc id cid) (c :: H') (Robust.walNz (H.take j)).length)
  isplitr
  · ipureintro
    refine ⟨(Robust.walNz (H.take j)).length, hmono', ?_, ?_⟩
    · rw [Robust.walReadsOf_length]
      exact (Robust.walNz_prefix (List.take_prefix j _)).length_le
    · rw [← hcH, Robust.walReadsOf_take]
  simp only [WalU.walRestRep]
  iexists 0, σ', id, cid, (H.take j)
  iframe HK
  ipureintro
  exact ⟨rfl, rfl, hcH.symm⟩

/-- **The files at rest cross a crash** (I-W; the closed and dropped arms' resource half, one case: `dr` says whether
the drop record is committed): `walFilesK_crash` at the synced mark `|Hs|` keeps a prefix `j` of the files' history
(`Hs`, or `walRestartHist Hs` once dropped) with `|Hs| ≤ j`, and `walRestRep_ofPrefix` does the rest. -/
theorem walFilesK_crashR (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (i : Nat)
    (σ : StorContents) (Hs : WalHist) (dr : Bool) (hnz : Robust.walNz Hs ≠ []) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walFilesK a id cid i σ Hs dr ⊢
      ∃ w', ⌜Robust.walAbsCrash
          (walAbsOfHist (walMetaEnc id cid) (if dr then walRestartHist Hs else Hs) Hs.length) w'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, HK⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  obtain ⟨hfc, -, hpur⟩ := hf
  obtain ⟨e, hr, hcl, hmono, hidx, hmd, hsz, hes, hsp⟩ := hfc
  icases walFilesK_crash a W' i d Hs.length id cid hmd hsz hes hpur $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hf⟩
  · iframe Hcs Hd Hsy Hn
  irevert Hf
  rw [e]
  iintro Hf
  have hlen : d.H.length = (if dr then walRestartHist Hs else Hs).length := by rw [← e]; simp [walSrvHist]
  have hok : walOkFrom Hs.length (if dr then walRestartHist Hs else Hs) := by
    cases dr
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr hcl hmono hidx hsp ⊢
      exact walOkFrom_full (by rw [hr]; rfl) hcl hmono hidx hsp
    · simp only [↓reduceIte] at hr hcl hmono hidx hsp ⊢
      exact Robust.walOkFrom_restartHist (by rw [hr]; rfl) hcl hmono hidx hsp
  have hnz' : Robust.walNz ((if dr then walRestartHist Hs else Hs).take Hs.length) ≠ [] := by
    cases dr
    · simp only [Bool.false_eq_true, ↓reduceIte, List.take_length]; exact hnz
    · simp only [↓reduceIte]; rw [Robust.walRestartHist_take]; exact hnz
  iapply walRestRep_ofPrefix L2 a W' id cid _ Hs.length j hnz' hok ⟨hj.1, by omega⟩ $$ Hf

/-- **The dropped files cross a crash to a successor at rest** (I-W; ledger 2026-12-12, piece 4 amendment 4, "Crash
from `dropped`"; the store's crash law reads no code half): `walFilesK_crashR` at `dr = true` (the drop record lost:
the files `Hs`, the closed state; or kept: the post-drop reads). -/
theorem walDropRepAt_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (Hs : WalHist)
    (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walDropRepAt a i Hs w ⊢
      ∃ w', ⌜Robust.walAbsCrash w w'⌝ ∗ WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' := by
  iintro ⟨Hcs, Hr⟩
  iunfold walDropRepAt at Hr
  icases Hr with ⟨%σ, %id, %cid, %hw, HK⟩
  obtain ⟨-, hnz, rfl⟩ := hw
  have hc := walFilesK_crashR L2 a W' id cid i σ Hs true hnz
  simp only [↓reduceIte] at hc
  iapply hc
  iframe Hcs HK

/-- **The closed files cross a crash to a successor at rest** (I-W): `walFilesK_crashR` at `dr = false`, the closed
state being the history's at its end. -/
theorem walRestRepAt_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (Hs : WalHist)
    (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRestRepAt a i Hs w ⊢
      ∃ w', ⌜Robust.walAbsCrash w w'⌝ ∗ WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro ⟨-, H⟩; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro ⟨-, H⟩; iexfalso; iexact H
  simp only [walRestRepAt]
  iintro ⟨Hcs, ⟨%σ, %id, %cid, HK, %h⟩⟩
  obtain ⟨rfl, rfl, hcH⟩ := h
  have hnz : Robust.walNz Hs ≠ [] := by
    intro h0
    have hl := congrArg List.length hcH
    rw [Robust.walReadsOf_length, h0] at hl
    simp at hl
  have hw : WalAbs.made (walMetaEnc id cid) (c :: H) (Robust.walNz Hs).length =
      walAbsOfHist (walMetaEnc id cid) (if false = true then walRestartHist Hs else Hs) Hs.length := by
    simp only [Bool.false_eq_true, ↓reduceIte, walAbsOfHist, List.take_length, hcH]
  rw [hw]
  iapply walFilesK_crashR L2 a W' id cid i σ Hs false hnz
  iframe Hcs HK

end dropCrash

/-! ## The shared fact of every phase, and the WAL's commit lower bound (ledger piece 4 amendment 7; I-W) -/

section restOk
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The restart store's fact in every phase** (I-W; ledger 2026-12-12, piece 4 amendment 7, "Invariant first"): the
store's abstract state `w` is the history `H`'s at the synced mark `m` (`walAbsOfHist`), with a write by `m`, every
prefix from `m` on well formed (`walOkFrom`), and the history at rest `Hs0` (`histAtR`'s) a prefix of `H` synced by
`m`. At rest `H` is `Hs0` (or `walRestartHist Hs0` once the drop record is committed) and `m = |Hs0|`; at the open
handle `H` is the handle's history, `m` its synced mark. The crash is proved from it once (`walRestRep_ofPrefix`). -/
def walRestOkR (Hs0 : WalHist) (md : Robust.WalMeta) (H : WalHist) (m : Nat) (w : WalAbs) : Prop :=
  w = walAbsOfHist md H m ∧ walOkFrom m H ∧ Robust.walNz (H.take m) ≠ [] ∧ m ≤ H.length ∧ Hs0 <+: H ∧
    Hs0.length ≤ m

/-- **`WLb`'s law at a crash** (I-W, I-S; the data side's R2 form, `walKeep_crash.spec`'s `WLb` wand; STATED, to be
proved by the keep's crash law's realization): a bound `j` at most the commit the history at rest reads is a bound on
every read the store's state keeps from its synced mark on (`walDurCommitGe`, K1's), whatever the phase. -/
abbrev walRestOkR_durCommitGe.law : Prop :=
  ∀ (Hs0 : WalHist) (md : Robust.WalMeta) (H : WalHist) (m : Nat) (w : WalAbs) (j : Nat),
    walRestOkR Hs0 md H m w → j ≤ ((walRead Hs0).getD walFresh).commit →
    Perennial.EtcdGrove.Skel.Model.walDurCommitGe (walOf w) j

/-- **`WLb`'s second law at a crash** (I-W; STATED): a positive bound comes with a positive synced mark
(`walSyncedPos`, K1's). -/
abbrev walRestOkR_syncedPos.law : Prop :=
  ∀ (Hs0 : WalHist) (md : Robust.WalMeta) (H : WalHist) (m : Nat) (w : WalAbs),
    walRestOkR Hs0 md H m w → Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w)

end restOk

section wlb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The WAL's commit lower bound at a restart** (`MemberExtra.WLb`'s realization at the restart store; I-W, I-S;
R2, ledger 2026-12-12 piece 4 amendment 7): `j` is at most the commit the store's history at rest reads, and a
positive `j` has a write there. Persistent, read off the store's record `histAtR`: no new ghost. The store's
`walRestOkR` (`Hs0` a prefix synced by the mark in every phase) turns it into K1's `walDurCommitGe` and
`walSyncedPos` at a crash (`walRestOkR_durCommitGe.law`, `walRestOkR_syncedPos.law`). A live raise (`rnCommitLb`
after `RestartNode`) is not in it yet. -/
def walLbR (γw : GName) (j : Nat) : IProp GF :=
  iprop(∃ Hs0 : WalHist, histAtR γw Hs0 ∗
    ⌜j ≤ ((walRead Hs0).getD walFresh).commit ∧ (0 < j → Robust.walNz Hs0 ≠ [])⌝)

instance walLbR_persistent (γw : GName) (j : Nat) : Persistent (walLbR (GF := GF) γw j) := by
  unfold walLbR; infer_instance

end wlb

/-! ## The allocation at `walOpen` -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

include sem wal_sem in
/-- **The restart store's allocation from the WAL at rest** (I-W, I-S; `ImgR.Specs.walOpen`'s WAL half, ledger
amendment 2). It runs at the ghost open, before `wal.Open` (`bootstrap.go:848`). From the at-rest WAL `walRestW ℓ w`
at a saved `w`, with the keep's facts at `w` (`walOpen`'s `Clb C`, `WOk`, the certificates of `A`), it allocates:
- the auxiliary names, then `γw` among the names encoding them (`walU_alloc`'s scheme, so `WH = walHandedU γw`);
- the handed bit, fixed at `some (0, 0, [])`, whose quarter is the facade's `WH`;
- the record `sdAtR γw γd γf`;
- the record of the history at rest `histAtR γw Hs` (ledger piece 4 amendment 5), at the closed files' history, and
  of the torn status at rest `tornAtR γw a i` (amendment 6: the saved torn fact of the area and incarnation);
- the store's invariant in its closed arm.
It gives back the client's half of `w`, the crash token `(auxOf γw).1` (the keep's `tokW`), the area's persistent part
and per-call rows, and the pin's other half at the WAL's incarnation, closed (the code's; `openWALFromSnapshot`'s step
sets its tie), with the history's record. -/
theorem storeR_alloc (ℓ : WalU.WalLoc) (cl : Cluster) (sd : w64 → IProp GF) (γd γf : GName) (w : WalAbs)
    (C : List LogEntry) (A : List Nat) (E : CoPset) (hs : walSavedAbs w)
    (hW : Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A) :
    ⊢ WalU.walRestW (GF := GF) ℓ w -∗ skelClb (GF := GF) cl C -∗
      (□ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j) ={E}=∗
      ∃ (γw : GName) (a : WalA GF), walAbsU (GF := GF) γw (1 : Qp).half w ∗ WalU.walHandedU γw ∗
        token (GF := GF) (auxOf γw).1 ∗ sdAtR γw γd γf ∗ storeInvR a γw cl sd ∗ WalU.walAreaKeepU ℓ a ∗
        walAreaFreshAK a ℓ.dir ∗ ∃ (i : Nat) (Hs : WalHist),
          ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗ histAtR γw Hs ∗ tornAtR γw a i := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro Hr #HC #HA
  iunfold WalU.walRestW at Hr
  icases Hr with ⟨%a, Har, Hrep⟩
  iunfold WalU.walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases WalU.walAreaFreshAK_facts a ℓ.dir $$ Hak with ⟨%hfa, Hak⟩
  icases WalU.walAreaFreshAK_rb a ℓ.dir $$ Hak with ⟨%hrb, Hak⟩
  ihave Hrep : ∃ i Hs, walRestRepAt a i Hs w $$ [Hrep]
  · iapply (walRestRep_at (GF := GF) a w hs).1; iexact Hrep
  icases Hrep with ⟨%i, %Hs0, Hrep⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  imod (ghostVar_alloc (GF := GF) ((i, none) : PinR)) with ⟨%γs, Hs⟩
  imod (ghostVar_alloc (GF := GF) (some (0, 0, []) : HandV)) with ⟨%γc, Hc⟩
  imod (dghostVar_alloc (GF := GF) (γd, γf)) with ⟨%γk, Hk⟩
  imod (dghostVar_persist (GF := GF) γk 1 (γd, γf)) $$ Hk with #Hk
  imod (saved_prop_alloc (GF := GF)
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i)
      DFrac.discard DFrac.valid_discard) with ⟨%γtz, #Htz⟩
  imod (dghostVar_alloc (GF := GF) (Hs0, γtz)) with ⟨%γn, Hn⟩
  imod (dghostVar_persist (GF := GF) γn 1 (Hs0, γtz)) $$ Hn with #Hn
  imod (ghostVar_alloc_strong (GF := GF) w (WalU.encodes (γt, γs, γc, γk, γn))
      (WalU.encodes_infinite (γt, γs, γc, γk, γn))) with ⟨%γw, %hγ, Hw⟩
  have hx := WalU.auxOf_of_encodes hγ
  icases (ghostVar_split_half (GF := GF) γs 1 ((i, none) : PinR)).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases (ghostVar_split_half (GF := GF) γc 1 (some (0, 0, []) : HandV)).1 $$ Hc with ⟨Hc1, -⟩
  icases (ghostVar_split_half (GF := GF) γc (1 : Qp).half (some (0, 0, []) : HandV)).1 $$ Hc1 with ⟨Hc1, -⟩
  icases (ghostVar_split_half (GF := GF) γw 1 w).1 $$ Hw with ⟨Hw1, Hw2⟩
  ihave #HnR : histAtR γw Hs0 $$ []
  · iunfold histAtR; iexists γtz; iunfold histRecR; rw [hx]; iexact Hn
  ihave #HtR : tornAtR γw a i $$ []
  · iunfold tornAtR; iexists Hs0, γtz; iframe Htz; iunfold histRecR; rw [hx]; iexact Hn
  ihave Hinvu : |={E}=> storeInvR a γw cl sd $$ [Hw1 Hrep Hct Hs1]
  · iunfold storeInvR
    iapply inv_alloc
    inext
    ileft
    iunfold storeCoreR
    iexists w, ((i, none) : PinR), Hs0
    iframe HnR
    rw [hx]
    iframe Hct Hs1
    isplitl [Hw1]
    · iunfold walAbsU; iexact Hw1
    isplitl [Hrep]
    · iunfold walRepRS
      ileft
      iframe Hrep
      ipureintro; exact ⟨rfl, hs⟩
    · iunfold storeCertR
      iexists C, A
      iframe HC HA
      ipureintro; exact hW
  imod Hinvu with #Hinv
  imodintro
  iexists γw, a
  isplitl [Hw2]
  · iunfold walAbsU; iexact Hw2
  isplitl [Hc1]
  · iunfold WalU.walHandedU
    rw [hx]
    iexists ((0, 0, []) : Nat × GName × List w8)
    iexact Hc1
  isplitl [Ht]
  · rw [hx]; iexact Ht
  isplitr
  · iunfold sdAtR; rw [hx]; iexact Hk
  isplitr
  · iexact Hinv
  isplitr
  · iunfold WalU.walAreaKeepU
    iframe Hai
    ipureintro; exact ⟨hp.1, hp.2, hfa, hrb⟩
  isplitl [Hak]
  · iexact Hak
  · iexists i, Hs0
    iframe HnR HtR
    rw [hx]; iexact Hs2

end alloc

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
