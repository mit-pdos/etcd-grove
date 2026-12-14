/- Lean-first (no Rocq counterpart).

The restart WAL store (I-W, I-R, ledger 45cb1bc848c and 2d775dabfc9).
At rest the store holds the closed files and both halves of the named history.
The drop updates the shares together. The handle step installs the generic
owner at that same name with the physical history and the abstract companion.

Until the durability handoff, storePreR carries the client half, the per-cut
tie and walRestOkR. Raft's restart state remains in storeRaftR. The handoff
leaves a receipt in the store and the client half goes to raft's durability.
The store's crash token and the pin remain fixed. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepImg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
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
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walOkFrom)
open WalU (auxOf HandV walRestRep)

/-! ## The shared fact of every phase, and the WAL's commit lower bound (ledger piece 4 amendment 7; I-W) -/

section restOk
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- I-W. The metadata never changes on a saved WAL. -/
def savedMetaR : WalAbs → Robust.WalMeta
  | .none => []
  | .made md _ _ => md

@[simp] theorem savedMetaR_hist (md : Robust.WalMeta) (H : WalHist) (m : Nat) :
    savedMetaR (walAbsOfHist md H m) = md := rfl

/-- I-W. A saved cut belongs to its member and includes the boot commit.
No requirement is placed on blank files. -/
def savedBootR (cl : Cluster) (id : w64) (w : WalAbs) : Prop :=
  ∀ σ, w.contents? = some σ →
    (∃ cid, savedMetaR w = walMetaEnc id cid) ∧ cl.bootLen ≤ σ.commit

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

/-- (WAL lead 81) A saved `w` is not blank (the converse of `walSavedAbs_of_notBlank`; `ImgR.Specs.nrBlank`'s fact). -/
theorem notBlank_of_walSavedAbs {w : WalAbs} (h : walSavedAbs w) :
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank skelP (Perennial.EtcdGrove.Skel.Model.hist (walOf w)) := by
  unfold Perennial.EtcdGrove.Skel.Model.allBlank
  intro hb
  rcases walOf_hist_nil.1 hb with rfl | ⟨md, m, rfl⟩ <;> simp [walSavedAbs] at h

/-- `walOpen`'s premise (`¬ allBlank (hist (αw w))`, an image's WAL) gives a saved `w`: the allocation's fact. -/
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

/-- A saved at-rest WAL's state is its history's at the files' synced mark (amendment 10: `storeR_allocW33`'s fact). -/
theorem walRestRepAt_abs (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    walRestRepAt a i Hs w ⊢ ⌜∃ md, w = walAbsOfHist md Hs Hs.length⌝ ∗ walRestRepAt a i Hs w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  simp only [walRestRepAt]
  iintro ⟨%σ, %id, %cid, HK, %h⟩
  isplitr
  · ipureintro
    obtain ⟨-, rfl, hcH⟩ := h
    exact ⟨md, by simp only [walAbsOfHist, List.take_length, hcH]⟩
  iexists σ, id, cid
  iframe HK
  ipureintro; exact h

/-- **The keep's facts at the store's state `w`** (I-W, I-S; ledger amendment 2; what `walKeep_crash.spec`'s post gives
of the state before the crash): a committed bound `C` of cluster `cl`, K1's WAL slice `WOk C (αw w) A`, and the
certificates `sd` of the records `A`. `walOpen` gives them at the at-rest `w`; the store keeps them at rest only (ledger
2026-12-12, step 4 as built: no consumer reads them once the WAL is open). -/
def storeCertR (cl : Cluster) (sd : w64 → IProp GF) (w : WalAbs) : IProp GF :=
  iprop(∃ (C : List LogEntry) (A : List Nat), skelClb cl C ∗
    ⌜Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A⌝ ∗
    □ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j)

instance storeCertR_persistent (cl : Cluster) (sd : w64 → IProp GF) (w : WalAbs) :
    Persistent (storeCertR cl sd w) := by
  unfold storeCertR; infer_instance

/-- **The restart store's representation, what differs by phase** (I-W; ledger 2026-12-12, piece 4 amendments 7-8 and
v6 §2.2 step 4 as built), at the pin `p`, the share `γs` of the WAL's history, the history at rest `Hs0`, the metadata
`walMetaEnc id cid`, the store's history `H` and its synced mark `m` (bound once in `storeCoreR`; the phase-independent
fact about them is `storePreR`'s, in raft's conjunct):
- **at rest** (`p = (i, none)`): the kept files at incarnation `i`, synced at `m = |Hs0|`, their facts at `H = Hs0` or,
  with the drop record committed (`dr`, only when a drop is pending), at `H = walRestartHist Hs0`; the owner's half of
  the share at `H`; the store's half of the abstract state at `walAbsOfHist md H m`, and the keep's facts there;
- **at the handle** (`p` names the open WAL `h`, at the metadata): the slice's certificates and `h`'s synced bound `m`. The history's authority, the
  owner's half of the share and the store's half of the abstract state are the generic owner's (`walHistInvK`, named by
  `storeOwnerR`), handed over once at the handle step.
These are two different resources (the files with their owner's parts, or the handle's synced mark), not two copies of
a fact. -/
def walRepRS (a : WalA GF) (γw γs : GName) (cl : Cluster) (sd : w64 → IProp GF) (p : PinR) (Hs0 : WalHist)
    (id cid : w64) (H : WalHist) (m : Nat) : IProp GF :=
  iprop((∃ (σ : StorContents) (dr : Bool), ⌜p.2 = none ∧ m = Hs0.length ∧
        H = (if dr then walRestartHist Hs0 else Hs0) ∧ (dr = true → walNeedsDrop Hs0 = true)⌝ ∗
        walFilesK a id cid p.1 σ Hs0 dr ∗ walHistShK γs (1 : Qp).half H ∗
        walAbsU (GF := GF) γw (1 : Qp).half (walAbsOfHist (walMetaEnc id cid) H m) ∗
        storeCertR cl sd (walAbsOfHist (walMetaEnc id cid) H m)) ∨
      ⌜p.2 ≠ none ∧ ∀ i g md, p.2 = some (i, g, md) → md = walMetaEnc id cid⌝ ∗
      storeCertR cl sd (walAbsOfHist (walMetaEnc id cid) H m))

/-- **The open WAL's owner, named by the pin** (I-W; v6 §2.2 step 4 as built): at a pin with a handle, the generic owner
`walHistInvK` of the pinned handle's history, at the store's share `γs` with the abstract state's half as companion.
Persistent knowledge (an `inv`, not `Timeless`: the store's openings keep it under `▷`); the code has its own copy from
the handle step. -/
def storeOwnerR (a : WalA GF) (γw γs : GName) (p : PinR) (m : Nat) : IProp GF :=
  iprop(⌜p.2 = none⌝ ∨ ∃ h : WalH GF, ⌜p = (h.γ.inc, some (h.γ.inc, h.γh, h.md)) ∧ h.toWalA = a⌝ ∗
    WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m ∗ walHistInvK h γs (walAbsPartK γw h.md))

instance storeOwnerR_persistent (a : WalA GF) (γw γs : GName) (p : PinR) (m : Nat) :
    Persistent (storeOwnerR (GF := GF) a γw γs p m) := by
  unfold storeOwnerR; infer_instance

/-- **The restart store's record at rest, raw** (I-W, I-R; ledger 2026-12-12, piece 4 amendments 5, 6 and 11-12): the
history `Hs` of the WAL `walOpen` found, raft's restart state `S0` (`walOpen`'s image's `x.S`, which does not move until
the restart allocation: C12's handle laws keep it), the name `γt` of the store's saved torn fact (`tornAtR`) and the
name `γa` of the one-shot of raft's state's handoff (`allocPendR`/`allocatedR`) and (v6 §2.2 step 4 as built) the name
`γs` of the WAL history's share (`walHistShK`: the client's half in raft's conjunct, the owner's at rest or in the
generic owner), fixed at `storeR_allocW33` (persistent: a discarded `dghostVar`). Its slot is the fifth auxiliary name `(auxOf γw).2.2.2.2`, which m1's fresh store uses for its
`lendArm` token; the restart store lends nothing through it: this record is its only use there. -/
def histRecR (γw : GName) (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName) : IProp GF :=
  dghostVar (GF := GF) (auxOf γw).2.2.2.2 .discard (Hs, S0, γt, γa, γs)

instance histRecR_persistent (γw : GName) (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName) :
    Persistent (histRecR (GF := GF) γw Hs S0 γt γa γs) := by
  unfold histRecR; infer_instance

instance histRecR_timeless (γw : GName) (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName) :
    Timeless (histRecR (GF := GF) γw Hs S0 γt γa γs) := by
  unfold histRecR; infer_instance

/-- Two raw records of one store agree. -/
theorem histRecR_agree (γw : GName) (Hs Hs' : WalHist) (S0 S0' : RaftState) (γt γt' γa γa' γs γs' : GName) :
    ⊢ histRecR (GF := GF) γw Hs S0 γt γa γs -∗ histRecR γw Hs' S0' γt' γa' γs' -∗
      ⌜Hs = Hs' ∧ S0 = S0' ∧ γt = γt' ∧ γa = γa' ∧ γs = γs'⌝ := by
  iintro H1 H2
  iunfold histRecR at H1 H2
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.2 (Hs, S0, γt, γa, γs) _ (Hs', S0', γt', γa', γs') _ $$ H1 H2
  ipureintro
  simp only [Prod.mk.injEq] at h
  exact h

/-- **The restart store's record of its history at rest** (I-W; ledger 2026-12-12, piece 4 amendment 5): the
history `Hs` of the WAL `walOpen` found, fixed at `storeR_allocW33` (`histRecR`'s first component). `walRepRS` at rest is at
it (at the handle it is a synced prefix, `walRestOkR`), so the open's calls (`Open`, `ReadAll`, `RecordSnapshotDrop`,
the handle step) see one history, with its snapshot records (which the abstract state's reads do not fix). -/
def histAtR (γw : GName) (Hs : WalHist) : IProp GF :=
  iprop(∃ (S0 : RaftState) (γt γa γs : GName), histRecR γw Hs S0 γt γa γs)

instance histAtR_persistent (γw : GName) (Hs : WalHist) : Persistent (histAtR (GF := GF) γw Hs) := by
  unfold histAtR; infer_instance

instance histAtR_timeless (γw : GName) (Hs : WalHist) : Timeless (histAtR (GF := GF) γw Hs) := by
  unfold histAtR; infer_instance

/-- Two records of one store agree. -/
theorem histAtR_agree (γw : GName) (Hs Hs' : WalHist) :
    ⊢ histAtR (GF := GF) γw Hs -∗ histAtR γw Hs' -∗ ⌜Hs = Hs'⌝ := by
  iintro H1 H2
  iunfold histAtR at H1 H2
  icases H1 with ⟨%S0, %γt, %γa, %γs, H1⟩
  icases H2 with ⟨%S0', %γt', %γa', %γs', H2⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' γs γs' $$ H1 H2
  ipureintro; exact h.1

/-- **The store's record with raft's restart state** (I-W, I-R; ledger piece 4 amendments 11-12): `histRecR`'s history
at rest and raft's state `S0`. Persistent. -/
def histSR (γw : GName) (Hs : WalHist) (S0 : RaftState) : IProp GF :=
  iprop(∃ γt γa γs : GName, histRecR γw Hs S0 γt γa γs)

instance histSR_persistent (γw : GName) (Hs : WalHist) (S0 : RaftState) : Persistent (histSR (GF := GF) γw Hs S0) := by
  unfold histSR; infer_instance

instance histSR_timeless (γw : GName) (Hs : WalHist) (S0 : RaftState) : Timeless (histSR (GF := GF) γw Hs S0) := by
  unfold histSR; infer_instance

theorem histSR_histAtR (γw : GName) (Hs : WalHist) (S0 : RaftState) :
    histSR (GF := GF) γw Hs S0 ⊢ histAtR γw Hs := by
  iintro H
  iunfold histSR at H
  icases H with ⟨%γt, %γa, %γs, H⟩
  iunfold histAtR
  iexists S0, γt, γa, γs
  iexact H

/-- Two records with raft's state agree. -/
theorem histSR_agree (γw : GName) (Hs Hs' : WalHist) (S0 S0' : RaftState) :
    ⊢ histSR (GF := GF) γw Hs S0 -∗ histSR γw Hs' S0' -∗ ⌜Hs = Hs' ∧ S0 = S0'⌝ := by
  iintro H1 H2
  iunfold histSR at H1 H2
  icases H1 with ⟨%γt, %γa, %γs, H1⟩
  icases H2 with ⟨%γt', %γa', %γs', H2⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' γs γs' $$ H1 H2
  ipureintro; exact ⟨h.1, h.2.1⟩

/-- I-W. Split the closed history independently of the server package.
Read-only probes run before the server package is required. -/
theorem closedHistory_split (γs : GName) (H : WalHist) :
    monoListAuthOwn (GF := GF) γs 1 H ⊣⊢
      walHistShK γs (1 : Qp).half H ∗ walHistShK γs (1 : Qp).half H := by
  unfold walHistShK
  conv => lhs; rw [← Qp.half_add_half (1 : Qp)]
  exact (monoListAuthOwn_fractional γs H).fractional _ _

/-- **The store's share name** (I-W; v6 §2.2 step 4 as built): `histRecR`'s `γs`. Persistent. -/
def histGsR (γw γs : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa : GName), histRecR γw Hs S0 γt γa γs)

instance histGsR_persistent (γw γs : GName) : Persistent (histGsR (GF := GF) γw γs) := by
  unfold histGsR; infer_instance

instance histGsR_timeless (γw γs : GName) : Timeless (histGsR (GF := GF) γw γs) := by
  unfold histGsR; infer_instance

/-- Two share names of one store agree. -/
theorem histGsR_agree (γw γs γs' : GName) :
    ⊢ histGsR (GF := GF) γw γs -∗ histGsR γw γs' -∗ ⌜γs = γs'⌝ := by
  iintro H1 H2
  iunfold histGsR at H1 H2
  icases H1 with ⟨%Hs, %S0, %γt, %γa, H1⟩
  icases H2 with ⟨%Hs', %S0', %γt', %γa', H2⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' γs γs' $$ H1 H2
  ipureintro; exact h.2.2.2.2

/-- **Raft's state not yet handed off, at fraction `q`** (I-R, I-W; ledger piece 4 amendments 11-12 (b)): the pending
state of the store's one-shot `γa` (named by its record). The store's raft conjunct holds `½`; `storeR_allocW33` gives the
code the other `½`, its one-use right to hand raft's state off at `newRaftNode`, consumed by the shot. -/
def allocPendR (γw : GName) (q : Qp) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName), histRecR γw Hs S0 γt γa γs ∗
    dghostVar (GF := GF) γa (DFrac.own q) false)

/-- **Raft's state handed off** (I-R, I-W; ledger piece 4 amendments 11-12): the store's one-shot shot, persistent; only
the whole pending state makes it, so it is the unforgeable receipt that raft's state `S0` now belongs to the
durability owner allocated for this incarnation. -/
def allocatedR (γw : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName), histRecR γw Hs S0 γt γa γs ∗
    dghostVar (GF := GF) γa DFrac.discard true)

instance allocPendR_timeless (γw : GName) (q : Qp) : Timeless (allocPendR (GF := GF) γw q) := by
  unfold allocPendR; infer_instance

instance allocatedR_persistent (γw : GName) : Persistent (allocatedR (GF := GF) γw) := by
  unfold allocatedR; infer_instance

instance allocatedR_timeless (γw : GName) : Timeless (allocatedR (GF := GF) γw) := by
  unfold allocatedR; infer_instance

/-- A pending part and the receipt exclude each other. -/
theorem allocPendR_allocatedR (γw : GName) (q : Qp) :
    ⊢ allocPendR (GF := GF) γw q -∗ allocatedR γw -∗ False := by
  iintro Hp Ha
  iunfold allocPendR at Hp
  iunfold allocatedR at Ha
  icases Hp with ⟨%Hs, %S0, %γt, %γa, %γs, #Hr, Hp⟩
  icases Ha with ⟨%Hs', %S0', %γt', %γa', %γs', #Hr', Ha⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' γs γs' $$ Hr Hr'
  obtain ⟨-, -, -, rfl, -⟩ := h
  ihave %h2 := dghostVar_agree (GF := GF) γa false _ true _ $$ Hp Ha
  exact absurd h2 (by decide)

/-- **The shot** (I-R, I-W): both halves of the pending state make the receipt. -/
theorem allocPendR_shoot (γw : GName) :
    ⊢ allocPendR (GF := GF) γw (1 : Qp).half -∗ allocPendR γw (1 : Qp).half ==∗ allocatedR γw := by
  iintro Hp Hp'
  iunfold allocPendR at Hp Hp'
  icases Hp with ⟨%Hs, %S0, %γt, %γa, %γs, #Hr, Hp⟩
  icases Hp' with ⟨%Hs', %S0', %γt', %γa', %γs', #Hr', Hp'⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' γs γs' $$ Hr Hr'
  obtain ⟨-, -, -, rfl, -⟩ := h
  imod (dghostVar_update_halves (GF := GF) true γa false false) $$ Hp Hp' with ⟨Hp, -⟩
  imod (dghostVar_persist (GF := GF) γa (1 : Qp).half true) $$ Hp with #Hw
  imodintro
  iunfold allocatedR
  iexists Hs, S0, γt, γa, γs
  iframe Hr Hw

/-- I-W, I-R. The same discarded record as `sdAtR` fixes the commit and crash names; (I-W, I-S; WAL lead 78) its list
starts with the member's torn flag `γT` and the store's mint permit `γm` (`tornNmR`). -/
def storeBindR (γw γb : GName) (x : CrashNames) : IProp GF :=
  iprop(∃ (γd γf γT γm : GName), dghostVar (GF := GF) (auxOf γw).2.2.2.1 .discard (γd, γf, γb, γT :: γm :: x.toList))

instance storeBindR_persistent (γw γb : GName) (x : CrashNames) :
    Persistent (storeBindR (GF := GF) γw γb x) := by
  unfold storeBindR; infer_instance

instance storeBindR_timeless (γw γb : GName) (x : CrashNames) :
    Timeless (storeBindR (GF := GF) γw γb x) := by
  unfold storeBindR; infer_instance

theorem storeBindR_agree (γw γb γb' : GName) (x x' : CrashNames) :
    ⊢ storeBindR (GF := GF) γw γb x -∗ storeBindR γw γb' x' -∗ ⌜γb = γb' ∧ x = x'⌝ := by
  iintro H1 H2
  iunfold storeBindR at H1 H2
  icases H1 with ⟨%γd, %γf, %γT, %γm, H1⟩
  icases H2 with ⟨%γd', %γf', %γT', %γm', H2⟩
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.1 (γd, γf, γb, γT :: γm :: x.toList) _
    (γd', γf', γb', γT' :: γm' :: x'.toList) _ $$ H1 H2
  ipureintro
  simp only [Prod.mk.injEq, List.cons.injEq] at h
  exact ⟨h.2.2.1, CrashNames.toList_inj h.2.2.2.2.2⟩

/-- (I-W, I-S; WAL lead 78) **The store's names of the member's torn flag `γT` and of its mint permit `γm`**: the head
of the bind record's list (`storeBindR`'s, the commit and crash names hidden). Persistent. -/
def tornNmR (γw γT γm : GName) : IProp GF :=
  iprop(∃ (γd γf γb : GName) (l : List GName),
    dghostVar (GF := GF) (auxOf γw).2.2.2.1 .discard (γd, γf, γb, γT :: γm :: l))

instance tornNmR_persistent (γw γT γm : GName) : Persistent (tornNmR (GF := GF) γw γT γm) := by
  unfold tornNmR; infer_instance

instance tornNmR_timeless (γw γT γm : GName) : Timeless (tornNmR (GF := GF) γw γT γm) := by
  unfold tornNmR; infer_instance

/-- The store names one flag and one permit. -/
theorem tornNmR_agree (γw γT γT' γm γm' : GName) :
    ⊢ tornNmR (GF := GF) γw γT γm -∗ tornNmR γw γT' γm' -∗ ⌜γT = γT' ∧ γm = γm'⌝ := by
  iintro H1 H2
  iunfold tornNmR at H1 H2
  icases H1 with ⟨%γd, %γf, %γb, %l, H1⟩
  icases H2 with ⟨%γd', %γf', %γb', %l', H2⟩
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.1 (γd, γf, γb, γT :: γm :: l) _
    (γd', γf', γb', γT' :: γm' :: l') _ $$ H1 H2
  ipureintro
  simp only [Prod.mk.injEq, List.cons.injEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- The bind record names the flag and the permit. -/
theorem storeBindR_tornNm (γw γb : GName) (x : CrashNames) :
    ⊢ storeBindR (GF := GF) γw γb x -∗ ∃ γT γm, tornNmR γw γT γm := by
  iintro H
  iunfold storeBindR at H
  icases H with ⟨%γd, %γf, %γT, %γm, H⟩
  iexists γT, γm
  iunfold tornNmR
  iexists γd, γf, γb, x.toList
  iexact H

section storeFlag
open Perennial.EtcdGrove.Robust (walNz)

/-- `walTornI` is timeless (a persistent ghost-map element). -/
instance walTornI_timelessR (Wg : WalFs.WalGS GF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (dir : GoString) (i : Nat) : Timeless (WalFs.walTornI (W := Wg) dir i) := by
  unfold WalFs.walTornI; infer_instance


/-- **The T3 torn flag's authority with its invariant** (I-W, I-S): the flag `γT` is clear (`0`) or set (`1`); set, the
incarnation `i` of the area `a` is torn and the history `Hc` wrote something (`walNz Hc ≠ []`, codex-1's strengthening:
it excludes `walRestRepH`'s blank arms). Held by the WAL's owner beside the files at the same `a`, `i`, `Hc`. -/
def tornFlagR (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γT 1 n ∗ ⌜n ≤ 1⌝ ∗
    (⌜n = 1⌝ → (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗
      ⌜walNz Hc ≠ []⌝))

instance tornFlagR_timeless (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    Timeless (tornFlagR γT a i Hc) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold tornFlagR; infer_instance

omit sem wal_sem in
/-- **The clear flag at any area, incarnation and history** (the fresh boot's: `memberShareD`'s
`monoNatAuthOwn (c.tornF id) 1 0`, and a clear flag across a crash). -/
theorem tornFlagR_clear (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    monoNatAuthOwn (GF := GF) γT 1 0 ⊢ tornFlagR γT a i Hc := by
  iintro Ha
  iunfold tornFlagR
  iexists 0
  iframe Ha
  isplitr
  · ipureintro; omega
  iintro %h; exact absurd h (by omega)

omit sem wal_sem in
/-- **The flag is clear, or set with its facts** (the two cases are different facts: a torn incarnation or not). -/
theorem tornFlagR_cases (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    tornFlagR (GF := GF) γT a i Hc ⊢ monoNatAuthOwn γT 1 0 ∨
      monoNatAuthOwn γT 1 1 ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗
        ⌜walNz Hc ≠ []⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro H
  iunfold tornFlagR at H
  icases H with ⟨%n, Ha, %hn, Hs⟩
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · ileft; iexact Ha
  · iright
    icases Hs $$ %rfl with ⟨Ht, %hz⟩
    iframe Ha Ht
    ipureintro; exact hz

/-- **The mint** (`walKeepR_vse`'s torn arm): a torn incarnation with a nonempty writing history sets the flag, and
gives its lower bound (the non-return witness). -/
theorem tornFlagR_mint (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) (hz : walNz Hc ≠ []) :
    ⊢ tornFlagR (GF := GF) γT a i Hc -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ==∗
      tornFlagR γT a i Hc ∗ monoNatLbOwn γT 1 := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro H #Ht
  iunfold tornFlagR at H
  icases H with ⟨%n, Ha, %hn, -⟩
  imod mono_nat_own_update (γ := γT) 1 hn $$ Ha with ⟨Ha, #Hlb⟩
  imodintro
  iframe Hlb
  iunfold tornFlagR
  iexists 1
  iframe Ha
  isplitr
  · ipureintro; omega
  iintro -
  iframe Ht
  ipureintro; exact hz

omit sem wal_sem in
/-- **The set flag read at its lower bound** (the open's `nr = true` arm and the owner-side `nrBlank`): the torn fact and
the nonempty history, the flag handed back. -/
theorem tornFlagR_lb (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) :
    ⊢ tornFlagR (GF := GF) γT a i Hc -∗ monoNatLbOwn γT 1 -∗
      tornFlagR γT a i Hc ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗
        ⌜walNz Hc ≠ []⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro H #Hlb
  iunfold tornFlagR at H
  icases H with ⟨%n, Ha, %hn, Hs⟩
  ihave %hv := monoNatLbOwn_valid γT 1 n 1 $$ Ha Hlb
  have h1 : n = 1 := by omega
  ihave ⟨#Ht, %hz⟩ := Hs $$ %h1
  iframe Ht
  isplitl
  · iunfold tornFlagR
    iexists n
    iframe Ha
    isplitr
    · ipureintro; exact hn
    iintro -
    iframe Ht
    ipureintro; exact hz
  ipureintro; exact hz

/-- **The restart store's flag** (I-W, I-S; WAL lead 78): the member's flag `γT` that the store names (`tornNmR`), clear
or set; set only before the handle step (`p.2 = none`), with the files at rest (`H = Hs0`, no drop record), a history
that wrote something, the store's incarnation `p.1` torn, and the mint permit `γm` deposited here. One fact in every
phase of the store; `n = 0` after the handle step. -/
def storeFlagR (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) : IProp GF :=
  iprop(∃ (γT γm : GName) (n : Nat), tornNmR γw γT γm ∗ monoNatAuthOwn γT 1 n ∗ ⌜n ≤ 1⌝ ∗
    (⌜n = 1⌝ → ⌜p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []⌝ ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1) ∗ token γm))

instance storeFlagR_timeless (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) :
    Timeless (storeFlagR a γw p Hs0 H) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold storeFlagR; infer_instance

/-- **The code's side of the flag** (I-W, I-S; WAL lead 78): the store's names, and the mint permit (the flag is clear
and stays clear: setting it takes the permit) or the flag's lower bound. -/
def codeFlagR (γw : GName) : IProp GF :=
  iprop(∃ (γT γm : GName), tornNmR γw γT γm ∗ (token γm ∨ monoNatLbOwn γT 1))

instance codeFlagR_timeless (γw : GName) : Timeless (codeFlagR (GF := GF) γw) := by
  unfold codeFlagR; infer_instance

/-- **The permit keeps the flag clear** (I-W, I-S): with the permit, the store's flag is `0`, so it holds at any pin and
history (the drop record, the handle step). -/
theorem storeFlagR_permit (a a' : WalA GF) (γw γT γm : GName) (p p' : PinR) (Hs0 Hs0' H H' : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ token γm -∗
      storeFlagR a' γw p' Hs0' H' ∗ token γm := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn Htk
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨_, rfl⟩ := hnm
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · iframe Htk
    iunfold storeFlagR
    iexists γT', γm, 0
    iframe Hn' Ha
    isplitr
    · ipureintro; omega
    iintro %h; exact absurd h (by omega)
  · icases Hs $$ %rfl with ⟨-, -, Htk'⟩
    iexfalso; iapply token_exclusive γm $$ Htk Htk'

/-- **The mint** (`walKeepR_vse`'s torn arm, WAL lead 78): the permit, the store's incarnation torn and the files at rest
set the flag; the permit goes into the store and the code gets the lower bound. -/
theorem storeFlagR_mint (a : WalA GF) (γw γT γm : GName) (p : PinR) (Hs0 H : WalHist)
    (hp : p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ token γm -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1) ==∗
      storeFlagR a γw p Hs0 H ∗ monoNatLbOwn γT 1 := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn Htk #Ht
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨rfl, rfl⟩ := hnm
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · imod mono_nat_own_update (γ := γT) 1 (by omega : 0 ≤ 1) $$ Ha with ⟨Ha, #Hlb⟩
    imodintro
    iframe Hlb
    iunfold storeFlagR
    iexists γT, γm, 1
    iframe Hn Ha
    isplitr
    · ipureintro; omega
    iintro -
    iframe Ht Htk
    ipureintro; exact hp
  · icases Hs $$ %rfl with ⟨-, -, Htk'⟩
    iexfalso; iapply token_exclusive γm $$ Htk Htk'

/-- **The set flag read at its lower bound** (the open's lower-bound case): the store's incarnation torn, before the
handle step, at the files at rest. -/
theorem storeFlagR_lb (a : WalA GF) (γw γT γm : GName) (p : PinR) (Hs0 H : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ monoNatLbOwn γT 1 -∗
      storeFlagR a γw p Hs0 H ∗ ⌜p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []⌝ ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn #Hlb
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨rfl, rfl⟩ := hnm
  ihave %hv := monoNatLbOwn_valid γT 1 n 1 $$ Ha Hlb
  have h1 : n = 1 := by omega
  subst h1
  icases Hs $$ %rfl with ⟨%hp, #Ht, Htk⟩
  iframe Ht
  isplitl
  · iunfold storeFlagR
    iexists γT, γm, 1
    iframe Hn Ha
    isplitr
    · ipureintro; omega
    iintro -
    iframe Ht Htk
    ipureintro; exact hp
  ipureintro; exact hp

/-- **The code's lower bound refutes the permit** (`walKeepR_open` at `nr = true`): the store holds the permit once the
flag is set. -/
theorem storeFlagR_lb_permit (a : WalA GF) (γw γT γm : GName) (p : PinR) (Hs0 H : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ monoNatLbOwn γT 1 -∗ token γm -∗ False := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn #Hlb Htk
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT', %γm', %n, #Hn', Ha, %hn, Hs⟩
  ihave %hnm := tornNmR_agree γw γT γT' γm γm' $$ Hn Hn'
  obtain ⟨rfl, rfl⟩ := hnm
  ihave %hv := monoNatLbOwn_valid γT 1 n 1 $$ Ha Hlb
  icases Hs $$ %(by omega) with ⟨-, -, Htk'⟩
  iapply token_exclusive γm $$ Htk Htk'

/-- **The store's flag across a crash** (I-W, I-S): its authority, clear, or set with the store's incarnation torn,
before the handle step and at the files at rest (`tornFlagR_crash_set`'s premises). -/
theorem storeFlagR_cases (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ ∃ γT γm, tornNmR γw γT γm ∗
      (monoNatAuthOwn γT 1 0 ∨ monoNatAuthOwn γT 1 1 ∗ ⌜p.2 = none ∧ H = Hs0 ∧ walNz Hs0 ≠ []⌝ ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir p.1)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf
  iunfold storeFlagR at Hf
  icases Hf with ⟨%γT, %γm, %n, #Hn, Ha, %hn, Hs⟩
  iexists γT, γm
  iframe Hn
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · ileft; iexact Ha
  · icases Hs $$ %rfl with ⟨%hp, #Ht, -⟩
    iright
    iframe Ha Ht
    ipureintro; exact hp

/-- **A handed store's flag is clear** (the post-handoff crash). -/
theorem storeFlagR_handed (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) (hp : p.2 ≠ none) :
    ⊢ storeFlagR (GF := GF) a γw p Hs0 H -∗ ∃ γT γm, tornNmR γw γT γm ∗ monoNatAuthOwn γT 1 0 := by
  iintro Hf
  icases storeFlagR_cases a γw p Hs0 H $$ Hf with ⟨%γT, %γm, #Hn, (Ha | ⟨-, %h, -⟩)⟩
  · iexists γT, γm; iframe Hn Ha
  · exact absurd h.1 hp

/-- **The store's flag from the flag at rest** (`storeR_allocW33`'s): the flag's authority at the files' incarnation
`i` and history `Hs0`, the store's names and a fresh permit give the store's flag at the closed pin `(i, none)` and the
code's side: the permit if the flag is clear, the lower bound (the permit in the store) if it is set. -/
theorem storeFlagR_alloc (a : WalA GF) (γw γT γm : GName) (i : Nat) (Hs0 : WalHist) :
    ⊢ tornFlagR (GF := GF) γT a i Hs0 -∗ tornNmR γw γT γm -∗ token γm -∗
      storeFlagR a γw ((i, none) : PinR) Hs0 Hs0 ∗ codeFlagR γw := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hf #Hn Htk
  icases tornFlagR_cases γT a i Hs0 $$ Hf with (Ha | ⟨Ha, #Ht, %hz⟩)
  · isplitl [Ha]
    · iunfold storeFlagR
      iexists γT, γm, 0
      iframe Hn Ha
      isplitr
      · ipureintro; omega
      iintro %h; exact absurd h (by omega)
    · iunfold codeFlagR
      iexists γT, γm
      iframe Hn
      ileft; iexact Htk
  · ihave #Hlb := monoNatLbOwn_get γT 1 1 $$ Ha
    isplitl [Ha Htk]
    · iunfold storeFlagR
      iexists γT, γm, 1
      iframe Hn Ha
      isplitr
      · ipureintro; omega
      iintro -
      iframe Ht Htk
      ipureintro; exact ⟨rfl, rfl, hz⟩
    · iunfold codeFlagR
      iexists γT, γm
      iframe Hn
      iright; iexact Hlb


end storeFlag

/-- I-W. The pending half and the boot commit authority travel together up to handoff. -/
def storePendingR (γw : GName) (Hs0 : WalHist) : IProp GF :=
  iprop(allocPendR γw (1 : Qp).half ∗ ∃ (γb : GName) (x : CrashNames),
    storeBindR γw γb x ∗ monoNatAuthOwn γb 1 ((walRead Hs0).getD walFresh).commit)

instance storePendingR_timeless (γw : GName) (Hs0 : WalHist) :
    Timeless (storePendingR (GF := GF) γw Hs0) := by
  unfold storePendingR; infer_instance

/-- I-W. Evidence established at the original recovered cut stays with
the pending authority through Open and all catch-up calls. -/
def bootPendingR (γw : GName) (cl : Cluster) (id : w64) (Hs0 : WalHist) (md : Robust.WalMeta) : IProp GF :=
  iprop(storePendingR γw Hs0 ∗
    ⌜(∃ cid, md = walMetaEnc id cid) ∧ cl.bootLen ≤ ((walRead Hs0).getD walFresh).commit⌝)

instance bootPendingR_timeless (γw : GName) (cl : Cluster) (id : w64) (Hs0 : WalHist) (md : Robust.WalMeta) :
    Timeless (bootPendingR (GF := GF) γw cl id Hs0 md) := by unfold bootPendingR; infer_instance

/-- (I-W; WI-2 (c) owner arm O, WAL lead 21's design, ledger 2026-12-13) **The restart store's certificates of the history
it writes past its history at rest `Hs0`**: the read of `Hs0` with its snapshot's index durable at the store's hook `sd`
(`walSnapDur`), and every record of the store's history `H` after `Hs0` certified (`walHistCerts`: catch-up's snapshot
record valid, its index at `sd`). The base of the scan record (`walHistCertsKQ`) that the owner's crash gives the next
generation, at `|Hs0|`. The same in every phase: at rest the tail is `[]` or the drop record. Persistent. -/
def storeCertsR (cl : Cluster) (sd : w64 → IProp GF) (Hs0 H : WalHist) : IProp GF :=
  iprop(∃ σ0 : StorContents, ⌜walRead Hs0 = some σ0⌝ ∗ walSnapDur sd σ0 ∗
    walHistCerts cl sd (H.drop Hs0.length))

instance storeCertsR_persistent (cl : Cluster) (sd : w64 → IProp GF) (Hs0 H : WalHist) :
    Persistent (storeCertsR cl sd Hs0 H) := by
  unfold storeCertsR; infer_instance

instance storeCertsR_timeless (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (Hs0 H : WalHist) :
    Timeless (storeCertsR cl sd Hs0 H) := by
  have : ∀ o, Timeless (walOpCert (GF := GF) cl sd o) := by
    intro o; cases o <;> unfold walOpCert <;> infer_instance
  unfold storeCertsR walHistCerts walSnapDur; infer_instance

/-- A positive index's `SDK` is the hook itself. -/
theorem SDK_pos (sd : w64 → IProp GF) (x : w64) (hx : 0 < uint.nat x) :
    Perennial.EtcdGrove.Robust.SDK sd (uint.nat x) ⊢ □ sd x := by
  iintro H
  iunfold Perennial.EtcdGrove.Robust.SDK at H
  icases H with (%h0 | ⟨%y, %hy, #Hy⟩)
  · exact absurd h0 (by omega)
  have : y = x := by word
  subst this
  iexact Hy

/-- (I-W) **The store's certificate covers the read of its history at rest**, at the hook `sd` itself: `storeCertR`
holds `SDK sd` of every read of the store's history (`pendingRead`'s argument), and the read's snapshot is a record of
`Hs`, so its index is positive (`SnapPos`). -/
theorem storeCertR_snapDur (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta) (Hs H : WalHist) (m : Nat)
    (σ : StorContents) (hpre : Hs <+: H) (hnz : Robust.walNz Hs ≠ []) (hr : walRead Hs = some σ)
    (hsp : SnapPos Hs) :
    storeCertR cl sd (walAbsOfHist md H m) ⊢ walSnapDur sd σ := by
  have hmem : rsOf σ ∈ Perennial.EtcdGrove.Skel.Model.hist (walOf (walAbsOfHist md H m)) := by
    have hσ : σ ∈ Robust.walReadsOf Hs := List.mem_of_getLast? (Robust.walReadsOf_getLast? hnz hr)
    rw [List.prefix_iff_eq_take.1 hpre, Robust.walReadsOf_take] at hσ
    simp only [walAbsOfHist, walOf_made, Perennial.EtcdGrove.Skel.Model.hist]
    exact List.mem_map_of_mem (List.mem_of_mem_take hσ)
  iunfold storeCertR
  iintro ⟨%C, %A, -, %hW, #HA⟩
  obtain ⟨-, hrecs⟩ := hW.2 _ hmem
  iunfold walSnapDur
  rcases walRead_snapSrc hr with ⟨-, hn⟩ | ⟨sm, al, hin, hm, hb⟩
  · ileft; ipureintro; exact hn
  iright; iexists sm
  isplitr; · ipureintro; exact hm
  iapply SDK_pos sd sm.Index' (hsp sm al hin)
  iapply HA $$ %(uint.nat sm.Index')
  ipureintro
  rw [hb]
  exact hrecs σ.b (by simp [rsOf])

/-- (I-W) **At rest, the store's certificates follow from its certificate and its facts** (the producer at allocation
and at every closing at rest, `storeRest_intro`): the synced mark is `|Hs0|`, so `walOkFrom` reads `Hs0` with its
snapshot records positive, and the tail is `[]` or the drop record (certificate `True`). -/
theorem storeCertsR_rest (cl : Cluster) (sd : w64 → IProp GF) (Hs0 : WalHist) (md : Robust.WalMeta) (H : WalHist)
    (w : WalAbs) (dr : Bool) (hok : walRestOkR Hs0 md H Hs0.length w)
    (hH : H = (if dr then walRestartHist Hs0 else Hs0)) :
    storeCertR cl sd (walAbsOfHist md H Hs0.length) ⊢ storeCertsR cl sd Hs0 H := by
  obtain ⟨-, hfrom, hnz, hlen, hpre, -⟩ := hok
  have htk : H.take Hs0.length = Hs0 := (List.prefix_iff_eq_take.1 hpre).symm
  obtain ⟨hsome, -, -, -, hsp⟩ := hfrom Hs0.length (Nat.le_refl _) hlen
  rw [htk] at hsome hsp hnz
  obtain ⟨σ0, hr⟩ := Option.isSome_iff_exists.1 hsome
  iintro #Hc
  iunfold storeCertsR
  iexists σ0
  isplitr; · ipureintro; exact hr
  isplitr
  · iapply storeCertR_snapDur cl sd md Hs0 H Hs0.length σ0 hpre hnz hr hsp $$ Hc
  have htail : H.drop Hs0.length = [] ∨ ∃ hs, H.drop Hs0.length = ([] : WalHist) ++ [.drop hs] := by
    rw [hH]
    split
    · unfold walRestartHist
      split
      · right; exact ⟨walLastHS Hs0, by simp⟩
      · left; simp
    · left; simp
  have hnil : ⊢ walHistCerts (GF := GF) cl sd [] := by
    iunfold walHistCerts
    iapply BigSepL.bigSepL_nil.2; iempintro
  rcases htail with ht | ⟨hs, ht⟩ <;> rw [ht]
  · iapply hnil
  iunfold walHistCerts
  iapply (BigSepL.bigSepL_snoc (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o)).2
  isplitl
  · iapply BigSepL.bigSepL_nil.2; iempintro
  · iunfold walOpCert; ipureintro; trivial

/-- (I-W) **An appended record's certificate extends the store's certificates.** -/
theorem storeCertsR_snoc (cl : Cluster) (sd : w64 → IProp GF) (Hs0 H : WalHist) (o : WalOp)
    (hle : Hs0.length ≤ H.length) :
    storeCertsR cl sd Hs0 H ∗ walOpCert cl sd o ⊢ storeCertsR cl sd Hs0 (H ++ [o]) := by
  iintro ⟨#Hc, #Ho⟩
  iunfold storeCertsR at Hc
  icases Hc with ⟨%σ0, %hr, #Hd, #Ht⟩
  iunfold storeCertsR
  iexists σ0
  iframe Hd
  isplitr; · ipureintro; exact hr
  rw [List.drop_append_of_le_length hle]
  iunfold walHistCerts at Ht
  iunfold walHistCerts
  iapply (BigSepL.bigSepL_snoc (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o)).2
  isplitl
  · iexact Ht
  · iexact Ho

/-- **The store's one fact before the handoff** (I-W, I-CU, I-R; v6 §2.2 step 4 as built, "Invariant first"), the same
in every phase (at rest, dropped, open at the handle): the store's pending half of raft's handoff; the client's half
of the WAL history's share at the store's history `H`; the per-cut image `keepTie cl S0 H m` (every cut a crash may
keep, from the synced mark `m` on, reads records holding raft's restart state `S0`, or `S0` moved by raft's boot law
after C12's raised `Save`); and the shared fact `walRestOkR` (the history at rest `Hs0` a synced prefix of `H`, every
prefix from `m` on well formed, a write by `m`). Its other half of the share is the owner's (`walRepRS` at rest,
`walHistInvK` at the handle), so `H` is the WAL's history. `Timeless`. -/
def storePreR (γw γs : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) (S0 : RaftState) (Hs0 : WalHist)
    (md : Robust.WalMeta) (H : WalHist) (m : Nat) : IProp GF :=
  iprop(bootPendingR γw cl id Hs0 md ∗ walHistShK γs (1 : Qp).half H ∗
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S0 H m ∗ storeCertsR cl sd Hs0 H ∗
    ⌜walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝)

/-- I-W, I-R. The durability handoff deposits its invariant, receipt, tokens,
synced lower bound and one step credit. The boot authority is reused by the
live invariant. Its bound therefore has the same name in both phases. The anchor records the
known deposit facts. W33 retains its synced write and boot bound. Create
pins the initial kit at mark zero with a zero commit lower bound. -/
def storeDurR (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF)
    (bound : Nat := cl.bootLen)
    (anchor : SrvRaft → WalNamesK GF → WalH GF → Robust.WalMeta → WalHist → Nat → Prop :=
      fun _ _ _ _ Hp n => Robust.walNz (Hp.take n) ≠ []) : IProp GF :=
  letI : CrashGS GF := hG.goose_localGS.goose_crashGS
  iprop(∃ (asm : go_etcd_io.etcd.server.v3.etcdserver.Assumptions) (γn : SrvRaft) (νk : WalNamesK GF) (h : WalH GF) (md : Robust.WalMeta) (Hp : WalHist) (n : Nat),
    ⌜h.toWalA = a ∧ γn.cl = cl ∧ νk.sd = sd ∧ νk.rk = 0 ∧ n ≤ Hp.length ∧
      anchor γn νk h md Hp n ∧ ∃ cid, h.md = walMetaEnc id cid⌝ ∗
    storeBindR γw νk.γc νk.x ∗
    (letI := asm; rnDurInvK γn id νk h) ∗ walHandedK νk γw md ∗ token νk.tk ∗ token νk.ν.stop ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc n) ∗
    walHistLb h Hp ∗ £ 1 ∗ rnCommitLb νk.γc bound)

/-- **The restart store's anchor at the handoff** (I-W; WI-2 (c), WAL lead 10, the carry of #92 7674182492 ruled a
rule-2 carry): `storeDurR`'s anchor, at the store's history at rest `Hs0`: the synced prefix `Hp.take n` of the lent
handle's history has a record and extends `Hs0`, so the cross-generation record stated at `Hs0` holds at the handle;
and (WAL lead 12, the coordinator's ruling on lead 10's option (a)) the node's snapshot location is the member's `sl`,
so the lent history's certificates convert to the member's cross-generation form; and (WAL lead 77, codex-1 #92
7680658731) the cluster's boot log is non-empty (`0 < γn.cl.bootLen`, the restart rows' `hb`, carried), so the keep's
boot bound gives a synced record at the crash (`hBoot.2 hb`). -/
def storeAnchorR (Hs0 : WalHist) (id : w64) (sl : Option GName) :
    SrvRaft → WalNamesK GF → WalH GF → Robust.WalMeta → WalHist → Nat → Prop :=
  fun γn _ _ _ Hp n => γn.snapLoc id = sl ∧ Robust.walNz (Hp.take n) ≠ [] ∧ Hs0 <+: Hp.take n ∧ 0 < γn.cl.bootLen

/-- The anchor at any synced mark `n` past the store's own mark `m` (`walRestOkR`'s facts at `m`). -/
theorem storeAnchorR_of {Hs0 H : WalHist} {m n : Nat} (hnz : Robust.walNz (H.take m) ≠ []) (hpre : Hs0 <+: H)
    (hs : Hs0.length ≤ m) (hmn : m ≤ n) : Robust.walNz (H.take n) ≠ [] ∧ Hs0 <+: H.take n := by
  have htk : ∀ a b, a ≤ b → H.take a <+: H.take b := by
    intro a b hab
    have e : H.take a = (H.take b).take a := by rw [List.take_take]; congr 1; omega
    rw [e]; exact List.take_prefix _ _
  refine ⟨?_, ?_⟩
  · intro e
    have := (Robust.walNz_prefix (htk m n hmn)).length_le
    rw [e] at this
    exact hnz (List.eq_nil_of_length_eq_zero (by simpa using this))
  · have e : Hs0 = H.take Hs0.length := by obtain ⟨t, rfl⟩ := hpre; simp
    rw [e]; exact htk _ _ (by omega)

/-- **The store's raft conjunct** (I-R, I-W; ledger piece 4 amendments 11-12, v6 §2.2 step 4 as built): raft's restart
state `S0` with the store's one fact `storePreR` until the handoff at `newRaftNode`, the receipt after. Stated reason
for the disjunction: whether `newRaftNode` has run is a program fact; the move is one-way (nothing moves back), and
after it raft's durability vouches for the history (`rnDurInvK`), not the store. -/
def storeRaftR (a : WalA GF) (sd : w64 → IProp GF) (sloc : Option GName) (p : PinR) (γw γs : GName) (cl : Cluster) (id : w64) (S0 : RaftState) (Hs0 : WalHist) (md : Robust.WalMeta)
    (H : WalHist) (m : Nat) : IProp GF :=
  iprop((raftState cl id S0 ∗ storePreR γw γs cl id sd S0 Hs0 md H m) ∨ ⌜p.2 ≠ none⌝ ∗ □ allocatedR γw ∗
    storeDurR a γw cl id sd cl.bootLen (storeAnchorR Hs0 id sloc))

/-- **The restart store's record of its torn status at rest** (I-W; ledger 2026-12-12, piece 4 amendment 6): the
store's record (`histRecR`) names a discarded saved proposition, allocated by `storeR_allocW33`, whose content is the
torn fact of the store's own area `a` and incarnation `i` (`walTornI a.dir i` at `a`'s instances). Fixed at
allocation, as `histAtR` and `sdAtR` are; it records no state that changes, so it is neither an overlay ghost nor a
lent mode. It is how a torn fact found by a read at the code's area (`RestartWI.tornR`'s realization, `tornRR`) is
known again at the code's area later, from `γw` alone (`tornRR_at`). Persistent. -/
def tornAtR (γw : GName) (a : WalA GF) (i : Nat) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName), histRecR γw Hs S0 γt γa γs ∗
    savedPropOwn (GF := GF) γt .discard
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i))

instance tornAtR_persistent (γw : GName) (a : WalA GF) (i : Nat) : Persistent (tornAtR (GF := GF) γw a i) := by
  unfold tornAtR; infer_instance

/-- **`RestartWI.tornR`'s realization: the WAL met a torn record** (I-W; ledger 2026-12-12, piece 4 amendment 6): the
store's saved torn fact (`tornAtR`'s proposition, named by the store's record) holds. Persistent. -/
def tornRR (γw : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa γs : GName) (P : IProp GF), histRecR γw Hs S0 γt γa γs ∗
    savedPropOwn (GF := GF) γt .discard P ∗ □ P)

instance tornRR_persistent (γw : GName) : Persistent (tornRR (GF := GF) γw) := by
  unfold tornRR; infer_instance

/-- A torn fact at the store's area and incarnation is the store's torn record. -/
theorem tornRR_intro (γw : GName) (a : WalA GF) (i : Nat) :
    ⊢ tornAtR (GF := GF) γw a i -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) -∗ tornRR γw := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha #Ht
  iunfold tornAtR at Ha
  icases Ha with ⟨%Hs, %S0, %γt, %γa, %γs, #Hr, #Hp⟩
  iunfold tornRR
  iexists Hs, S0, γt, γa, γs, (WalFs.walTornI a.dir i)
  iframe Hr Hp
  iexact Ht

/-- **The restart's torn result** (I-W, I-S; WAL lead 85, ledger "The restart's torn result carries the flag's lower
bound"): the store's saved torn fact (`tornRR`) with the store's torn flag's lower bound at the store's names, which
the scan's torn arm minted (`walKeepR_vse`). The member's `RestartWI.tornR`; with the code's names of the flag and its
boot pin it is the non-return witness (`codeW_tornNR`). Persistent. -/
def tornLbR (γw : GName) : IProp GF :=
  iprop(tornRR γw ∗ ∃ γT γm : GName, tornNmR γw γT γm ∗ monoNatLbOwn γT 1)

instance tornLbR_persistent (γw : GName) : Persistent (tornLbR (GF := GF) γw) := by
  unfold tornLbR; infer_instance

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
  icases Hn with ⟨%Hs, %S0, %γt, %γa, %γs, %P, #Hr, #Hp, #HP⟩
  icases Ha with ⟨%Hs', %S0', %γt', %γa', %γs', #Hr', #Hp'⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' γs γs' $$ Hr Hr'
  obtain ⟨-, -, rfl, -⟩ := h
  ihave #Heq := saved_prop_agree γt DFrac.discard DFrac.discard P (WalFs.walTornI a.dir i) $$ Hp Hp'
  ihave Ht : ▷ WalFs.walTornI a.dir i $$ [HP]
  · inext
    ihave Hiff := internalEq_iff _ _ $$ Heq
    icases Hiff with ⟨Hiff, -⟩
    iapply Hiff $$ HP
  iapply (Timeless.timeless (P := WalFs.walTornI a.dir i)) $$ Ht

/-- **The area's crash token and the member's torn flag** (I-W, I-S; WAL lead 78): the store's per-incarnation resources
at the pin `p`, the history at rest `Hs0` and the store's history `H` (`storeFlagR`). Grouped so that a step that keeps
the pin and the history passes them on whole. Timeless. -/
def storeCtR (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(WalFs.walCrashTok ∗ storeFlagR a γw p Hs0 H)

instance storeCtR_timeless (a : WalA GF) (γw : GName) (p : PinR) (Hs0 H : WalHist) :
    Timeless (storeCtR a γw p Hs0 H) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeCtR; infer_instance

/-- **The flag kept clear by the permit** moves to any pin and history (`storeFlagR_permit`). -/
theorem storeCtR_permit (a : WalA GF) (γw γT γm : GName) (p p' : PinR) (Hs0 H H' : WalHist) :
    ⊢ storeCtR (GF := GF) a γw p Hs0 H -∗ tornNmR γw γT γm -∗ token γm -∗ storeCtR a γw p' Hs0 H' ∗ token γm := by
  iintro Hc #Hn Htk
  iunfold storeCtR at Hc
  icases Hc with ⟨Hct, Hf⟩
  icases storeFlagR_permit a a γw γT γm p p' Hs0 Hs0 H H' $$ Hf Hn Htk with ⟨Hf, Htk⟩
  iframe Htk
  iunfold storeCtR
  iframe Hct Hf

/-- **A handed store's flag is clear**: it moves to any history and handed pin. -/
theorem storeCtR_handed (a : WalA GF) (γw : GName) (p p' : PinR) (Hs0 H H' : WalHist) (hp : p.2 ≠ none) :
    ⊢ storeCtR (GF := GF) a γw p Hs0 H -∗ storeCtR a γw p' Hs0 H' := by
  iintro Hc
  iunfold storeCtR at Hc
  icases Hc with ⟨Hct, Hf⟩
  icases storeFlagR_handed a γw p Hs0 H hp $$ Hf with ⟨%γT, %γm, #Hn, Ha⟩
  iunfold storeCtR
  iframe Hct
  iunfold storeFlagR
  iexists γT, γm, 0
  iframe Hn Ha
  isplitr
  · ipureintro; omega
  iintro %h; exact absurd h (by omega)

/-- **The restart store's core without raft's state and the owner** (I-W, I-S; `Timeless` at timeless certificates):
the representation `walRepRS` at the pin `p`, the share `γs`, the history at rest `Hs0`, the metadata `walMetaEnc mid
mcid`, the store's history `H` and mark `m`; the store's records (`histSR` with raft's restart state `S0`, `histGsR`
with the share's name); the area's crash token; the pin's half (the code's handle holds the other). -/
def storeCoreTR (a : WalA GF) (γw γs : GName) (cl : Cluster) (sd : w64 → IProp GF) (p : PinR) (Hs0 : WalHist)
    (S0 : RaftState) (mid mcid : w64) (H : WalHist) (m : Nat) : IProp GF :=
  iprop(walRepRS a γw γs cl sd p Hs0 mid mcid H m ∗ histSR γw Hs0 S0 ∗ histGsR γw γs ∗ storeCtR a γw p Hs0 H ∗
    ghostVar (auxOf γw).2.1 (1 : Qp).half p)

/-- **The restart store's core** (I-W, I-S, I-R; ledger piece 4 amendments 11-12, v6 §2.2 step 4 as built): the pin,
the history at rest, raft's restart state, the share's name, the metadata, the store's history and mark, bound once;
`storeCoreTR` at them, the owner named by the pin (`storeOwnerR`), and raft's conjunct `storeRaftR` (raft's state with
the store's one fact until the handoff at `newRaftNode`, the receipt after). -/
def storeCoreR (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) (sloc : Option GName) :
    IProp GF :=
  iprop(∃ (p : PinR) (Hs0 : WalHist) (S0 : RaftState) (γs : GName) (mid mcid : w64) (H : WalHist) (m : Nat),
    storeCoreTR a γw γs cl sd p Hs0 S0 mid mcid H m ∗ storeOwnerR a γw γs p m ∗
    storeRaftR a sd sloc p γw γs cl id S0 Hs0 (walMetaEnc mid mcid) H m)

-- The restart store's namespace is `Skel.walStoreRN` (`restart/Ops.lean`, ledger `7a924ef013f`; disjoint from m1's
-- `walStoreUN`, `memberUN`, `freshCellN`).

/-- **I-W at a restart: the restart store's invariant** (see the module's docstring), at the member's cluster `cl`,
the certificates `sd` of the WAL's snapshot records and the member's snapshot location `sloc` (WAL lead 12: the
handoff's `storeAnchorR` ties the lent node's to it). Its body is the core (v6 §2.2 step 4 as built: no lent arm; the
open WAL's history is the generic owner's from the handle step on); after a crash, the crash token `(auxOf γw).1`
(the keep's `tokW`). -/
def storeInvR (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) (sloc : Option GName) :
    IProp GF :=
  inv walStoreRN iprop(storeCoreR a γw cl id sd sloc ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1)

instance storeInvR_persistent (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) :
    Persistent (storeInvR a γw cl id sd sloc) := by
  unfold storeInvR; infer_instance

instance crashImageR_timelessR (cl : Cluster) (S : RaftState) (σ : StorContents) :
    Timeless (wal.crashImageR (GF := GF) cl S σ) := by
  unfold wal.crashImageR; infer_instance

instance bootFixOf_timelessR (cl : Cluster) (S : RaftState) (σ : StorContents) :
    Timeless (Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf (GF := GF) cl S σ) := by
  unfold Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf; infer_instance

instance keepTie_timelessR (cl : Cluster) (S : RaftState) (H : WalHist) (m : Nat) :
    Timeless (Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S H m) := by
  unfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie; infer_instance

/-- The keep's facts are timeless at timeless certificates (`srvSnapSd`'s are own-based), so the store's steps open
it without a later. -/
instance storeCertR_timeless (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (w : WalAbs) :
    Timeless (storeCertR cl sd w) := by
  unfold storeCertR Perennial.EtcdGrove.Robust.SDK; infer_instance

instance walRepRS_timeless (a : WalA GF) (γw γs : GName) (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (p : PinR) (Hs0 : WalHist) (mid mcid : w64) (H : WalHist) (m : Nat) :
    Timeless (walRepRS a γw γs cl sd p Hs0 mid mcid H m) := by
  unfold walRepRS walAbsU; infer_instance

instance storeCoreTR_timeless (a : WalA GF) (γw γs : GName) (cl : Cluster) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (p : PinR) (Hs0 : WalHist) (S0 : RaftState) (mid mcid : w64) (H : WalHist) (m : Nat) :
    Timeless (storeCoreTR a γw γs cl sd p Hs0 S0 mid mcid H m) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeCoreTR; infer_instance

instance storePreR_timeless (γw γs : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (S0 : RaftState) (Hs0 : WalHist) (md : Robust.WalMeta)
    (H : WalHist) (m : Nat) : Timeless (storePreR (GF := GF) γw γs cl id sd S0 Hs0 md H m) := by
  unfold storePreR; infer_instance

/-- **Raft's conjunct, opened** (I-R, I-W): `storeRaftR` with the later stripped from the timeless parts; raft's state
keeps its `▷` (sealed, its body holds an `inv`). -/
def storeRaftRL (a : WalA GF) (sd : w64 → IProp GF) (sloc : Option GName) (p : PinR) (γw γs : GName) (cl : Cluster) (id : w64) (S0 : RaftState) (Hs0 : WalHist) (md : Robust.WalMeta)
    (H : WalHist) (m : Nat) : IProp GF :=
  iprop((▷ raftState cl id S0 ∗ storePreR γw γs cl id sd S0 Hs0 md H m) ∨ ⌜p.2 ≠ none⌝ ∗ □ allocatedR γw ∗
    ▷ storeDurR a γw cl id sd cl.bootLen (storeAnchorR Hs0 id sloc))

/-- **Opening the store's body** (I-W, I-R; ledger piece 4 amendment 12 (c), v6 §2.2 step 4 as built): raft's state is
not `Timeless` (sealed, its body holds an `inv`), nor is the owner's invariant, so an opening strips the later from the
core's other conjuncts (`storeCoreTR`, `storePreR`, the receipt: timeless) and keeps `▷` on raft's state and on the
owner, which the closing (`storeBody_intro`) puts back unchanged. -/
theorem storeBody_elim (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] :
    ▷ (storeCoreR a γw cl id sd sloc ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1) ⊢
      ◇ ((∃ (p : PinR) (Hs0 : WalHist) (S0 : RaftState) (γs : GName) (mid mcid : w64) (H : WalHist) (m : Nat),
          storeCoreTR a γw γs cl sd p Hs0 S0 mid mcid H m ∗ ▷ storeOwnerR a γw γs p m ∗
          storeRaftRL a sd sloc p γw γs cl id S0 Hs0 (walMetaEnc mid mcid) H m) ∨
        crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1) := by
  iintro H
  icases H with (Hb | Hc)
  · iunfold storeCoreR at Hb
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%p, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs0, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%S0, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%γs, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%mid, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%mcid, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%H, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%m, Hb⟩
    icases Hb with ⟨Ht, Ho, Hr⟩
    imod Ht
    iunfold storeRaftR at Hr
    icases Hr with (⟨Hs, Hp⟩ | ⟨Hx, Ha, Hd⟩)
    · imod Hp
      imodintro
      ileft
      iexists p, Hs0, S0, γs, mid, mcid, H, m
      iframe Ht Ho
      iunfold storeRaftRL
      ileft; iframe Hs Hp
    · imod Ha
      imod Hx
      imodintro
      ileft
      iexists p, Hs0, S0, γs, mid, mcid, H, m
      iframe Ht Ho
      iunfold storeRaftRL
      iright; iframe Hx Ha Hd
  · imod Hc
    imodintro
    iright; iexact Hc

/-- **Closing the store's body** (I-W, I-R): the opened parts, as `storeBody_elim` gives them, are the core. -/
theorem storeBody_intro (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) (p : PinR)
    (Hs0 : WalHist) (S0 : RaftState) (γs : GName) (mid mcid : w64) (H : WalHist) (m : Nat) :
    storeCoreTR a γw γs cl sd p Hs0 S0 mid mcid H m ∗ ▷ storeOwnerR a γw γs p m ∗
        storeRaftRL a sd sloc p γw γs cl id S0 Hs0 (walMetaEnc mid mcid) H m ⊢
      ▷ (storeCoreR a γw cl id sd sloc ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1) := by
  iintro ⟨Ht, Ho, Hr⟩
  iunfold storeRaftRL at Hr
  icases Hr with (⟨Hs, Hp⟩ | ⟨Hx, Ha, Hd⟩)
  all_goals
    inext; ileft
    iunfold storeCoreR
    iexists p, Hs0, S0, γs, mid, mcid, H, m
    iframe Ht Ho
    iunfold storeRaftR
  · ileft; iframe Hs Hp
  · iright; iframe Hx Ha Hd

/-- **The keep's record** (`RestartWI.sdAt`; I-W, I-S; ledger amendment 2): the store `γw` is at the data store's
names `γd γf` (its certificates are `srvSnapSd γd γf`'s). Persistent: the record slot `(auxOf γw).2.2.2.1`,
discarded. -/
def sdAtR (γw γd γf : GName) : IProp GF :=
  iprop(∃ (γb : GName) (v : List GName), dghostVar (GF := GF) (auxOf γw).2.2.2.1 .discard (γd, γf, γb, v))

instance sdAtR_persistent (γw γd γf : GName) : Persistent (sdAtR (GF := GF) γw γd γf) := by
  unfold sdAtR; infer_instance

/-- Two records of one store agree. -/
theorem sdAtR_agree (γw γd γf γd' γf' : GName) :
    ⊢ sdAtR (GF := GF) γw γd γf -∗ sdAtR γw γd' γf' -∗ ⌜γd = γd' ∧ γf = γf'⌝ := by
  iintro H1 H2
  iunfold sdAtR at H1 H2
  icases H1 with ⟨%γb, %v, H1⟩
  icases H2 with ⟨%γb', %v', H2⟩
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.1
    (γd, γf, γb, v) _ (γd', γf', γb', v') _ $$ H1 H2
  ipureintro
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1⟩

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
    rw [ite_eq_left hd] at hr ⊢
    rw [ite_eq_left hd, Robust.walReadsOf_snoc_writes Hs (o := .drop (walLastHS Hs)) rfl, hr]
    congr 1
    unfold Robust.walReadsOf
    have hl : (Robust.walReadsOfOps (Robust.walNz Hs)).length = (Robust.walNz Hs).length := Robust.walReadsOfOps_length _
    have hpos : 0 < (Robust.walNz Hs).length := List.length_pos_iff.2 hnz
    rw [List.getLast?_eq_getElem?, hl, Robust.walReadsOfOps_getElem?, ite_eq_left (by omega),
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

/-! ## The per-cut tie across histories whose cuts read alike (ledger piece 4 amendment 12 (a); I-CU) -/

section tieCuts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The tie moves between histories whose cuts from the mark all read alike** (I-CU): if every cut of `H` and of `H'`
from `m` on reads `r`, a tie of one is a tie of the other. -/
theorem keepTie_cuts_eq (cl : Cluster) (S : RaftState) {H H' : WalHist} {m : Nat} {r : Option StorContents}
    (hm : m ≤ H.length) (hc : ∀ j, m ≤ j → j ≤ H.length → walRead (H.take j) = r)
    (hc' : ∀ j, m ≤ j → j ≤ H'.length → walRead (H'.take j) = r) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S H m ⊢
      Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S H' m := by
  iintro #Ht
  iunfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie at Ht
  iunfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie
  imodintro
  iintro %j %hj
  have hmm : m ≤ m ∧ m ≤ H.length := ⟨Nat.le_refl _, hm⟩
  ihave Hm := Ht $$ %m %hmm
  rw [hc' j hj.1 hj.2, ← hc m (Nat.le_refl _) hm]
  iexact Hm

/-- Every cut of the restart's history from the history at rest's length reads the history at rest (the drop record
reads back the last state, `walRead_restartHist`). -/
theorem restartHist_cuts (Hs : WalHist) (dr : Bool) (j : Nat) (h1 : Hs.length ≤ j)
    (h2 : j ≤ (if dr then walRestartHist Hs else Hs).length) :
    walRead ((if dr then walRestartHist Hs else Hs).take j) = walRead Hs := by
  cases dr
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    rw [List.take_of_length_le h1]
  · simp only [↓reduceIte] at h2 ⊢
    by_cases hj : j = Hs.length
    · subst hj; rw [Robust.walRestartHist_take]
    · have hl := Robust.walRestartHist_length_le Hs
      rw [List.take_of_length_le (by omega), walRead_restartHist]

/-- **The tie at rest, with or without the drop record** (I-CU): the history at rest's tie at its length is the
restart history's (`dr`), and back. -/
theorem keepTie_restart (cl : Cluster) (S : RaftState) (Hs : WalHist) (dr : Bool) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S Hs Hs.length ⊣⊢
      Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S (if dr then walRestartHist Hs else Hs) Hs.length := by
  have h0 : ∀ j, Hs.length ≤ j → j ≤ Hs.length → walRead (Hs.take j) = walRead Hs := by
    intro j h1 h2
    rw [List.take_of_length_le h1]
  constructor
  · exact keepTie_cuts_eq cl S (Nat.le_refl _) h0 (restartHist_cuts Hs dr)
  · refine keepTie_cuts_eq cl S ?_ (restartHist_cuts Hs dr) h0
    cases dr
    · simp
    · simp only [↓reduceIte]; exact Robust.walRestartHist_length_ge Hs

end tieCuts

/-! ## The store's crash, from the shared fact (ledger piece 4 amendments 7-8) -/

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
      ∃ w' σ', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ walRead (H.take j) = some σ' ∧
          w'.contents? = some σ'⌝ ∗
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
  iexists (.made (walMetaEnc id cid) (c :: H') (Robust.walNz (H.take j)).length), σ'
  isplitr
  · ipureintro
    refine ⟨⟨(Robust.walNz (H.take j)).length, hmono', ?_, ?_⟩, hσ', ?_⟩
    · rw [Robust.walReadsOf_length]
      exact (Robust.walNz_prefix (List.take_prefix j _)).length_le
    · rw [← hcH, Robust.walReadsOf_take]
    · simp only [Robust.WalAbs.contents?]
      rw [← hcH]
      exact Robust.walReadsOf_getLast? (by
        have h0 := List.length_pos_iff.2 hnz
        exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le h0 hmono')) hσ'
  simp only [WalU.walRestRep]
  iexists 0, σ', id, cid, (H.take j)
  iframe HK
  ipureintro
  exact ⟨rfl, rfl, hcH.symm⟩

/-- **The crash's image at the kept cut** (I-W, I-CU; ledger piece 4 amendment 12 (a)): `walRestRep_ofPrefix` with
the store's per-cut tie `keepTie cl S0 H m` read at the kept cut `j`: the records the successor reads hold raft's
restart state `S0`, or `S0` moved by raft's boot law (`bootFixOf`, after C12's raised `Save`; the member's crash applies
`bootFixOf_crash`). -/
theorem walRestRep_ofPrefixT (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (cl : Cluster)
    (S0 : RaftState) (H : WalHist) (m j : Nat) (hnz : Robust.walNz (H.take m) ≠ []) (hok : walOkFrom m H)
    (hj : m ≤ j ∧ j ≤ H.length) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S0 H m ∗
      (∀ σ' : StorContents, ⌜walRead (H.take j) = some σ' ∧ walCommitLe (H.take j) ∧ walCommitMono (H.take j) ∧
        walIdxLe (2 ^ 61 - 1) (H.take j) ∧ SnapPos (H.take j)⌝ -∗
      walFilesK { a with W := W' } id cid 0 σ' (H.take j) false) ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ w'.contents? = some σ'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' ∗
        (wal.crashImageR (GF := GF) cl S0 σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S0 σ') := by
  iintro ⟨#Ht, Hf⟩
  icases walRestRep_ofPrefix L2 a W' id cid H m j hnz hok hj $$ Hf with ⟨%w', %σ', %hw, Hr⟩
  iunfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie at Ht
  icases Ht $$ %j %hj with ⟨%σ0, %hσ0, #Hd⟩
  have he : σ0 = σ' := Option.some.inj (hσ0.symm.trans hw.2.1)
  subst he
  iexists w', σ0
  iframe Hr Hd
  ipureintro; exact ⟨hw.1, hw.2.2⟩

/-- **The kept files' facts are the shared fact at rest** (I-W; ledger piece 4 amendments 7-8): files kept at the
history at rest `Hs` (with the drop record committed or not, `dr`), whose history wrote a record, are at the state
their history reads at the synced mark `|Hs|`, with `walRestOkR` there. -/
theorem walFilesK_restOk (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) (Hs : WalHist) (dr : Bool)
    (hnz : Robust.walNz Hs ≠ []) :
    walFilesK a id cid i σ Hs dr ⊢ ⌜walRestOkR Hs (walMetaEnc id cid) (if dr then walRestartHist Hs else Hs) Hs.length
      (walAbsOfHist (walMetaEnc id cid) (if dr then walRestartHist Hs else Hs) Hs.length)⌝ ∗
      walFilesK a id cid i σ Hs dr := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro HK
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  have hf0 := hf
  obtain ⟨hfc, -, -⟩ := hf0
  obtain ⟨-, hr, hcl, hmono, hidx, -, -, -, hsp⟩ := hfc
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, ?_, ?_, ?_, Nat.le_refl _⟩
    · cases dr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr hcl hmono hidx hsp ⊢
        exact walOkFrom_full (by rw [hr]; rfl) hcl hmono hidx hsp
      · simp only [↓reduceIte] at hr hcl hmono hidx hsp ⊢
        exact Robust.walOkFrom_restartHist (by rw [hr]; rfl) hcl hmono hidx hsp
    · cases dr
      · simp only [Bool.false_eq_true, ↓reduceIte, List.take_length]; exact hnz
      · simp only [↓reduceIte]; rw [Robust.walRestartHist_take]; exact hnz
    · cases dr
      · simp
      · simp only [↓reduceIte]; exact Robust.walRestartHist_length_ge Hs
    · cases dr
      · exact List.prefix_refl _
      · simp only [↓reduceIte]
        exact List.prefix_iff_eq_take.2 (Robust.walRestartHist_take Hs).symm
  iunfold walFilesK
  iexists d
  iframe Hd Hn Hsy
  ipureintro; exact hf

/-- **The files at rest cross a crash, as a continuation** (I-W; the at-rest arm's resource half): `walFilesK_crash`
at the synced mark `|Hs|` keeps a prefix `j ≥ |Hs|` of the files' history (`Hs`, or `walRestartHist Hs` once the drop
record is committed), whose files at the new generation are `walFilesK` at incarnation `0` once its facts are given. -/
theorem walFilesK_crashP (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (i : Nat) (σ : StorContents)
    (Hs : WalHist) (dr : Bool) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walFilesK a id cid i σ Hs dr ⊢
      ∃ j : Nat, ⌜Hs.length ≤ j ∧ j ≤ (if dr then walRestartHist Hs else Hs).length⌝ ∗
        ∀ σ' : StorContents, ⌜walRead ((if dr then walRestartHist Hs else Hs).take j) = some σ' ∧
            walCommitLe ((if dr then walRestartHist Hs else Hs).take j) ∧
            walCommitMono ((if dr then walRestartHist Hs else Hs).take j) ∧
            walIdxLe (2 ^ 61 - 1) ((if dr then walRestartHist Hs else Hs).take j) ∧
            SnapPos ((if dr then walRestartHist Hs else Hs).take j)⌝ -∗
          walFilesK { a with W := W' } id cid 0 σ' ((if dr then walRestartHist Hs else Hs).take j) false := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, HK⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  obtain ⟨hfc, -, hpur⟩ := hf
  obtain ⟨e, hr, hcl, hmono, hidx, hmd, hsz, hes, hsp⟩ := hfc
  icases walFilesK_crash a W' i d Hs.length id cid hmd hsz hes hpur $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hf⟩
  · iframe Hcs Hd Hsy Hn
  have hlen : d.H.length = (if dr then walRestartHist Hs else Hs).length := by rw [← e]; simp [walSrvHist]
  iexists j
  isplitr
  · ipureintro; exact ⟨hj.1, by omega⟩
  irevert Hf
  rw [e]
  iintro Hf
  iexact Hf

/-- I-W, I-R. Closed rows of the restart store, at the actual history H.
Keeping H explicit lets a pending drop update both shares in the same opening. -/
def closedRowsR (a : WalA GF) (cl : Cluster) (S : RaftState) (i : Nat) (Hs0 : WalHist) (w : WalAbs)
    (H : WalHist) : IProp GF :=
  iprop(∃ (id cid : w64), ⌜walRestOkR Hs0 (walMetaEnc id cid) H Hs0.length w⌝ ∗
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S H Hs0.length ∗
    ∃ (σ : StorContents) (dr : Bool),
      ⌜H = (if dr then walRestartHist Hs0 else Hs0) ∧ (dr = true → walNeedsDrop Hs0 = true)⌝ ∗
      walFilesK a id cid i σ Hs0 dr)

/-- I-W. The closed pin rules out both the open handle and completed handoff.
The caller has both shares for the duration of this opening. -/
theorem storeRest_elim (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (i : Nat) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W;
    ⊢ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) -∗
      ▷ (storeCoreR a γw cl id sd sloc ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1) -∗
      ◇ (ghostVar (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
        ((∃ (w : WalAbs) (Hs0 : WalHist) (S : RaftState) (γs : GName) (H : WalHist),
          walAbsU γw (1 : Qp).half w ∗ closedRowsR a cl S i Hs0 w H ∗ histSR γw Hs0 S ∗
          storeCtR a γw ((i, none) : PinR) Hs0 H ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
          storeCertR cl sd w ∗ histGsR γw γs ∗ walHistShK γs (1 : Qp).half H ∗
          walHistShK γs (1 : Qp).half H ∗ ▷ raftState cl id S ∗ bootPendingR γw cl id Hs0 (savedMetaR w)) ∨
          crashed (hC := hG.goose_localGS.goose_crashGS))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hpin Hi
  imod (storeBody_elim a γw cl id sd) $$ Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · imodintro; iframe Hpin; iright; iexact Hcr
  icases Hb with ⟨%p, %Hs0, %S, %γs, %mid, %mcid, %H, %m, Hb, -, Hr⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr, #Hgs, Hct, Hs⟩
  icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst he
  iunfold storeRaftRL at Hr
  icases Hr with (⟨HS, Hpre⟩ | ⟨%hbad, -⟩)
  rotate_left
  · exact absurd rfl hbad
  iunfold storePreR at Hpre
  icases Hpre with ⟨Hp, H1, #Ht, -, %hok⟩
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%σ, %dr, %hph, Hf, H2, Hw, #Hcert⟩ | ⟨%hbad, -⟩)
  rotate_left
  · exact absurd rfl hbad.1
  obtain ⟨-, rfl, hph⟩ := hph
  imodintro
  iframe Hpin
  ileft
  iexists (walAbsOfHist (walMetaEnc mid mcid) H Hs0.length), Hs0, S, γs, H
  isimp only [savedMetaR_hist]
  iframe Hw Hsr Hct Hs Hcert Hgs H1 H2 HS Hp
  iunfold closedRowsR
  iexists mid, mcid
  iframe Ht
  isplitr
  · ipureintro; exact hok
  iexists σ, dr
  iframe Hf
  ipureintro; exact hph

/-- I-W. Reassemble the same store at the history of the current closed phase. -/
theorem storeRest_intro (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF)
    (i : Nat) (w : WalAbs) (Hs0 : WalHist) (S : RaftState) (γs : GName) (H : WalHist) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W;
    walAbsU (GF := GF) γw (1 : Qp).half w ∗ closedRowsR a cl S i Hs0 w H ∗ histSR γw Hs0 S ∗
      storeCtR a γw ((i, none) : PinR) Hs0 H ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
      storeCertR cl sd w ∗ histGsR γw γs ∗ walHistShK γs (1 : Qp).half H ∗
      walHistShK γs (1 : Qp).half H ∗ raftState cl id S ∗ bootPendingR γw cl id Hs0 (savedMetaR w) ⊢
      storeCoreR a γw cl id sd sloc := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨Hw, Hrep, #Hsr, Hct, Hs, #Hcert, #Hgs, H1, H2, HS, Hp⟩
  iunfold closedRowsR at Hrep
  icases Hrep with ⟨%mid, %mcid, %hok, #Ht, %σ, %dr, %hph, Hf⟩
  have he := hok.1
  subst w
  iunfold storeCoreR
  iexists ((i, none) : PinR), Hs0, S, γs, mid, mcid, H, Hs0.length
  isplitl [Hw H2 Hf Hct Hs]
  · iunfold storeCoreTR
    iframe Hsr Hgs Hct Hs
    iunfold walRepRS
    ileft; iexists σ, dr
    iframe Hf H2 Hw Hcert
    ipureintro; exact ⟨rfl, rfl, hph⟩
  isplitr
  · iunfold storeOwnerR; ileft; ipureintro; rfl
  iunfold storeRaftR
  ileft; iframe HS
  iunfold storePreR
  isimp only [savedMetaR_hist] at Hp
  iframe Hp H1 Ht
  isplitr
  · iapply storeCertsR_rest cl sd Hs0 (walMetaEnc mid mcid) H _ dr hok hph.1 $$ Hcert
  ipureintro; exact hok

/-- **The closed files are the store's representation at rest** (I-W; `storeR_allocW33`'s start, ledger piece 4
amendment 7): `walRestRep`'s saved arm at the incarnation `i` and the history `Hs0` is `walRepRS`'s at-rest arm at
`dr = false`, the shared fact from the files' facts (`walFilesK_restOk`). -/
theorem walRepRS_ofRestRepAt (a : WalA GF) (cl : Cluster) (S0 : RaftState) (i : Nat) (Hs0 : WalHist) (w : WalAbs) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S0 Hs0 Hs0.length ∗ walRestRepAt a i Hs0 w ⊢
      closedRowsR a cl S0 i Hs0 w Hs0 := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro ⟨-, H⟩; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro ⟨-, H⟩; iexfalso; iexact H
  simp only [walRestRepAt]
  iintro ⟨#Ht, %σ, %id, %cid, HK, %h⟩
  obtain ⟨rfl, rfl, hcH⟩ := h
  have hnz : Robust.walNz Hs0 ≠ [] := by
    intro h0
    have hl := congrArg List.length hcH
    rw [Robust.walReadsOf_length, h0] at hl
    simp at hl
  icases walFilesK_restOk a id cid i σ Hs0 false hnz $$ HK with ⟨%hok, HK⟩
  have hw : WalAbs.made (walMetaEnc id cid) (c :: H) (Robust.walNz Hs0).length =
      walAbsOfHist (walMetaEnc id cid) (if false = true then walRestartHist Hs0 else Hs0) Hs0.length := by
    simp only [Bool.false_eq_true, ↓reduceIte, walAbsOfHist, List.take_length, hcH]
  iunfold closedRowsR
  iexists id, cid
  isplitr
  · ipureintro; rw [hw]; exact hok
  isplitr
  · iexact Ht
  iexists σ, false
  iframe HK
  ipureintro
  exact ⟨rfl, fun h => absurd h (by simp)⟩

end dropCrash

/-! ## `WLb`'s two crash laws, proved (ledger piece 4 amendment 7; I-W, I-S) -/

section restOkLaws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **`walRestOkR_durCommitGe.law` holds** (I-W, I-S): the history at rest `Hs0` is the prefix `|Hs0| ≤ m` of `H`, so
its read's commit is at most the read at the synced mark's (`walRead_commit_mono`, the saved commits monotone), which
bounds every read from the mark on (`walDurCommitGe_of_read`, the reads defined from the mark by `walOkFrom`). A
history at rest that reads nothing gives only the bound `0`. -/
theorem walRestOkR_durCommitGe_law_holds : walRestOkR_durCommitGe.law := by
  intro Hs0 md H m w j hR hj
  obtain ⟨rfl, hok, -, hmH, hpre, hle⟩ := hR
  obtain ⟨hrm, -, -, -, -⟩ := hok m (Nat.le_refl _) hmH
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hrm
  have hmonoH : walCommitMono H := by
    have := (hok H.length hmH (Nat.le_refl _)).2.2.1
    rwa [List.take_length] at this
  refine walDurCommitGe_of_read md hmonoH (Nat.le_refl m) hmH hσ ?_ (fun k hk1 hk2 => (hok k hk1 hk2).1)
  have e0 : Hs0 = H.take Hs0.length := List.prefix_iff_eq_take.1 hpre
  cases hr0 : walRead Hs0 with
  | none =>
    rw [hr0] at hj
    have : EtcdGrove.walFresh.commit = 0 := rfl
    simp only [Option.getD_none] at hj
    omega
  | some τ =>
    rw [hr0] at hj
    simp only [Option.getD_some] at hj
    rw [e0] at hr0
    exact Nat.le_trans hj (walRead_commit_mono hmonoH hle hmH hr0 hσ)

/-- **`walRestOkR_syncedPos.law` holds** (I-W): the shared fact has a write by the synced mark, so the mark counts at
least one record. -/
theorem walRestOkR_syncedPos_law_holds : walRestOkR_syncedPos.law := by
  intro Hs0 md H m w hR
  obtain ⟨rfl, -, hnz, -⟩ := hR
  simp only [walAbsOfHist, walOf_made]
  exact ⟨md, _, _, rfl, List.length_pos_iff.2 hnz⟩

end restOkLaws

/-! ## C12's writes keep the shared fact (v6 §3; I-W)

The catch-up's writes at the handle (`catchUpWithBackend`, `bootstrap.go:782-839`) are appends to the handle's history
(a raised `Save`, a `SaveSnapshot` then a raised `Save`), syncs that raise the synced mark, and a close and reopen that
change neither. `walRestOkR` is kept by each: an append keeps the mark (so a crash may keep either cut, before or after
the write, until the sync: `walOkFrom` from the mark covers both), given the facts of the longer history; a sync
raises the mark within the history. The unchanged case, close and reopen leave `H` and `m` as they are. -/

section restOkSteps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **An append keeps the shared fact** (I-W; C12's `Save`/`SaveSnapshot` at the handle, before the sync): the
history grows by `o`, the synced mark stays, the abstract state is the longer history's at the mark. The new prefix's
facts (a read, commits bounded and monotone, indexes bounded, snapshot positions) are the write's; every shorter cut
from the mark on keeps its own (a crash before the sync may keep the history without `o`). -/
theorem walRestOkR_snoc {Hs0 : WalHist} {md : Robust.WalMeta} {H : WalHist} {m : Nat} {w : WalAbs} (o : WalOp)
    (hR : walRestOkR Hs0 md H m w) (hr : (walRead (H ++ [o])).isSome) (hcl : walCommitLe (H ++ [o]))
    (hmo : walCommitMono (H ++ [o])) (hix : walIdxLe (2 ^ 61 - 1) (H ++ [o])) (hsp : SnapPos (H ++ [o])) :
    walRestOkR Hs0 md (H ++ [o]) m (walAbsOfHist md (H ++ [o]) m) := by
  obtain ⟨-, hok, hnz, hmH, hpre, hle⟩ := hR
  have htm : (H ++ [o]).take m = H.take m := List.take_append_of_le_length hmH
  refine ⟨rfl, ?_, by rw [htm]; exact hnz, by simp only [List.length_append]; omega,
    hpre.trans (List.prefix_append _ _), hle⟩
  intro j hj1 hj2
  by_cases hj : j ≤ H.length
  · rw [List.take_append_of_le_length hj]; exact hok j hj1 hj
  · have hje : (H ++ [o]).take j = H ++ [o] := List.take_of_length_le (by simp only [List.length_append, List.length_singleton] at hj2 ⊢; omega)
    rw [hje]
    exact ⟨hr, hcl, hmo, hix, hsp⟩

/-- **A sync keeps the shared fact** (I-W; C12's `Sync`, or a `Save` that syncs): the synced mark rises to `m'` within
the history, the abstract state is the history's at the new mark. -/
theorem walRestOkR_sync {Hs0 : WalHist} {md : Robust.WalMeta} {H : WalHist} {m : Nat} {w : WalAbs} (m' : Nat)
    (hR : walRestOkR Hs0 md H m w) (hm : m ≤ m') (hm' : m' ≤ H.length) :
    walRestOkR Hs0 md H m' (walAbsOfHist md H m') := by
  obtain ⟨-, hok, hnz, -, hpre, hle⟩ := hR
  refine ⟨rfl, fun j hj1 hj2 => hok j (Nat.le_trans hm hj1) hj2, ?_, hm', hpre, Nat.le_trans hle hm⟩
  have h1 := Robust.walNz_take_mono H hm
  have h0 := List.length_pos_iff.2 hnz
  exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le h0 h1)

/-- **An append then its sync** (I-W; C12's raised `Save` that syncs, and `SaveSnapshot` then the raised `Save`'s
sync): `walRestOkR_snoc` then `walRestOkR_sync` at the longer history's end. -/
theorem walRestOkR_snoc_sync {Hs0 : WalHist} {md : Robust.WalMeta} {H : WalHist} {m : Nat} {w : WalAbs} (o : WalOp)
    (hR : walRestOkR Hs0 md H m w) (hr : (walRead (H ++ [o])).isSome) (hcl : walCommitLe (H ++ [o]))
    (hmo : walCommitMono (H ++ [o])) (hix : walIdxLe (2 ^ 61 - 1) (H ++ [o])) (hsp : SnapPos (H ++ [o])) :
    walRestOkR Hs0 md (H ++ [o]) (H ++ [o]).length (walAbsOfHist md (H ++ [o]) (H ++ [o]).length) := by
  have h := walRestOkR_snoc o hR hr hcl hmo hix hsp
  exact walRestOkR_sync _ h h.2.2.2.1 (Nat.le_refl _)

end restOkSteps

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

/-- The closed files' history wrote a record and reads a state (`walFilesK_restOk` at the synced mark). -/
theorem walRestRepAt_read (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    walRestRepAt a i Hs w ⊢ ⌜Robust.walNz Hs ≠ [] ∧ (walRead Hs).isSome⌝ ∗ walRestRepAt a i Hs w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  simp only [walRestRepAt]
  iintro ⟨%σ, %id, %cid, HK, %h⟩
  have hnz : Robust.walNz Hs ≠ [] := by
    intro h0
    have hl := congrArg List.length h.2.2
    rw [Robust.walReadsOf_length, h0] at hl
    simp at hl
  icases walFilesK_restOk a id cid i σ Hs false hnz $$ HK with ⟨%hok, HK⟩
  isplitr
  · ipureintro
    refine ⟨hnz, ?_⟩
    have := (hok.2.1 Hs.length (Nat.le_refl _) (by simp)).1
    simpa using this
  iexists σ, id, cid
  iframe HK
  ipureintro; exact h

include sem wal_sem in
/-- **The restart store's allocation from the WAL at rest** (I-W, I-S, I-R; `ImgR.Specs.walOpen`'s WAL half, ledger
amendment 2; raft's state, amendments 11-12). It runs at the ghost open, before `wal.Open` (`bootstrap.go:848`). From
the at-rest WAL `walRestW ℓ w` at a saved `w` reading `σ`, with the keep's facts at `w` (`walOpen`'s `Clb C`, `WOk`, the
certificates of `A`) and raft's state `S` with the image `crashImageR cl S σ` (`walOpen`'s `raftDurAt`), it allocates:
- the auxiliary names, then `γw` among the names encoding them (`walU_alloc`'s scheme, so `WH = walHandedU γw`);
- the handed bit, fixed at `some (0, 0, [])`, whose quarter is the facade's `WH`;
- the record `sdAtR γw γd γf`;
- the store's record `histRecR γw Hs S γt γa` (ledger piece 4 amendments 5, 6, 11-12): the closed files' history, raft's
  state, the saved torn fact of the area and incarnation (`tornAtR`) and the one-shot of raft's handoff, pending;
- the store's invariant at rest (`walRepRS_ofRestRepAt`, its tie at the one cut `|Hs|`, which reads `σ`), holding raft's
  state with the pending one-shot's half.
It gives back the client's half of `w`, the crash token `(auxOf γw).1` (the keep's `tokW`), the area's persistent part
and per-call rows, the pin's other half at the WAL's incarnation, closed (the code's; `openWALFromSnapshot`'s step
sets its tie), the record, and the code's half of the pending one-shot (its one-use right to hand raft's state off at
`newRaftNode`). And (WAL lead 78) the member's torn flag `γT` at the files' incarnation and history
(`tornFlagR`), named in the record with a fresh mint permit (`tornNmR`): the store's flag (`storeFlagR_alloc`) and the
code's side (`codeFlagR`). -/
theorem storeR_allocW33At (ℓ : WalU.WalLoc) (a : WalA GF) (i : Nat) (Hs0 : WalHist) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (γd γf : GName) (w : WalAbs)
    (S : RaftState) (σ : StorContents) (C : List LogEntry) (A : List Nat) (E : CoPset) (hs : walSavedAbs w)
    (hσ : w.contents? = some σ) (hb : savedBootR cl id w)
    (hW : Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A) (γb : GName) (x : CrashNames) (γT : GName) :
    ⊢ monoNatAuthOwn γb 1 σ.commit -∗ WalU.walAreaRest (GF := GF) a ℓ -∗ walRestRepAt a i Hs0 w -∗
      tornFlagR γT a i Hs0 -∗ skelClb (GF := GF) cl C -∗
      (□ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j) -∗ raftState cl id S -∗
      □ wal.crashImageR (GF := GF) cl S σ ={E}=∗
      ∃ (γw : GName), storeBindR γw γb x ∗ walAbsU (GF := GF) γw (1 : Qp).half w ∗ WalU.walHandedU γw ∗
        token (GF := GF) (auxOf γw).1 ∗ sdAtR γw γd γf ∗ storeInvR a γw cl id sd sloc ∗ WalU.walAreaKeepU ℓ a ∗
        walAreaFreshAK a ℓ.dir ∗ allocPendR γw (1 : Qp).half ∗
          ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗ histSR γw Hs0 S ∗ tornAtR γw a i ∗
          ⌜∃ md, w = walAbsOfHist md Hs0 Hs0.length⌝ ∗ codeFlagR γw ∗ (∃ γm, tornNmR γw γT γm) := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro Hb Har Hrep Hfl #HC #HA HS #Hci
  iunfold WalU.walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases WalU.walAreaFreshAK_facts a ℓ.dir $$ Hak with ⟨%hfa, Hak⟩
  icases WalU.walAreaFreshAK_rb a ℓ.dir $$ Hak with ⟨%hrb, Hak⟩
  icases walRestRepAt_abs a i Hs0 w $$ Hrep with ⟨%hwa, Hrep⟩
  icases walRestRepAt_read a i Hs0 w $$ Hrep with ⟨%hrd, Hrep⟩
  have hr0 : walRead Hs0 = some σ := by
    obtain ⟨σ1, h1⟩ := Option.isSome_iff_exists.1 hrd.2
    obtain ⟨md, rfl⟩ := hwa
    rw [Robust.walAbsOfHist_contents md _ hrd.1 h1] at hσ
    rw [h1, hσ]
  ihave #Htie : Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S Hs0 Hs0.length $$ []
  · iunfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie
    imodintro
    iintro %j %hj
    have hj' : j = Hs0.length := by omega
    subst hj'
    rw [List.take_length]
    iexists σ
    isplitr
    · ipureintro; exact hr0
    · ileft; iexact Hci
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  imod (ghostVar_alloc (GF := GF) ((i, none) : PinR)) with ⟨%γs, Hs⟩
  imod (ghostVar_alloc (GF := GF) (some (0, 0, []) : HandV)) with ⟨%γc, Hc⟩
  imod token_alloc (GF := GF) with ⟨%γm, Htm⟩
  imod (dghostVar_alloc (GF := GF) (γd, γf, γb, γT :: γm :: x.toList)) with ⟨%γk, Hk⟩
  imod (dghostVar_persist (GF := GF) γk 1 (γd, γf, γb, γT :: γm :: x.toList)) $$ Hk with #Hk
  imod (saved_prop_alloc (GF := GF)
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i)
      DFrac.discard DFrac.valid_discard) with ⟨%γtz, #Htz⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γa, Ha⟩
  have hq : (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half : DFrac) = DFrac.own 1 := by
    rw [DFrac.op_own, Qp.half_add_half]
  icases (dghostVar_split (GF := GF) γa false (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Ha]
    with ⟨Ha1, Ha2⟩
  · rw [hq]; iexact Ha
  imod (mono_list_own_alloc (GF := GF) Hs0) with ⟨%γsh, Hsh, -⟩
  icases (closedHistory_split (GF := GF) γsh Hs0).1 $$ Hsh with ⟨H1, H2⟩
  imod (dghostVar_alloc (GF := GF) (Hs0, S, γtz, γa, γsh)) with ⟨%γn, Hn⟩
  imod (dghostVar_persist (GF := GF) γn 1 (Hs0, S, γtz, γa, γsh)) $$ Hn with #Hn
  imod (ghostVar_alloc_strong (GF := GF) w (WalU.encodes (γt, γs, γc, γk, γn))
      (WalU.encodes_infinite (γt, γs, γc, γk, γn))) with ⟨%γw, %hγ, Hw⟩
  have hx := WalU.auxOf_of_encodes hγ
  icases (ghostVar_split_half (GF := GF) γs 1 ((i, none) : PinR)).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases (ghostVar_split_half (GF := GF) γc 1 (some (0, 0, []) : HandV)).1 $$ Hc with ⟨Hc1, -⟩
  icases (ghostVar_split_half (GF := GF) γc (1 : Qp).half (some (0, 0, []) : HandV)).1 $$ Hc1 with ⟨Hc1, -⟩
  icases (ghostVar_split_half (GF := GF) γw 1 w).1 $$ Hw with ⟨Hw1, Hw2⟩
  ihave #HrR : histRecR γw Hs0 S γtz γa γsh $$ []
  · iunfold histRecR; rw [hx]; iexact Hn
  ihave #HnR : histSR γw Hs0 S $$ []
  · iunfold histSR; iexists γtz, γa, γsh; iexact HrR
  ihave #HtR : tornAtR γw a i $$ []
  · iunfold tornAtR; iexists Hs0, S, γtz, γa, γsh; iframe Htz HrR
  ihave Hp1 : allocPendR γw (1 : Qp).half $$ [Ha1]
  · iunfold allocPendR; iexists Hs0, S, γtz, γa, γsh; iframe HrR Ha1
  ihave Hp2 : allocPendR γw (1 : Qp).half $$ [Ha2]
  · iunfold allocPendR; iexists Hs0, S, γtz, γa, γsh; iframe HrR Ha2
  ihave #Hbind : storeBindR γw γb x $$ []
  · iunfold storeBindR; iexists γd, γf, γT, γm; rw [hx]; iexact Hk
  ihave #Hnm : tornNmR γw γT γm $$ []
  · iunfold tornNmR; iexists γd, γf, γb, x.toList; rw [hx]; iexact Hk
  icases storeFlagR_alloc a γw γT γm i Hs0 $$ Hfl Hnm Htm with ⟨Hsf, Hcf⟩
  ihave Hct : storeCtR a γw ((i, none) : PinR) Hs0 Hs0 $$ [Hct Hsf]
  · iunfold storeCtR; iframe Hct Hsf
  ihave Hpending : bootPendingR γw cl id Hs0 (savedMetaR w) $$ [Hp1 Hb]
  · iunfold bootPendingR
    isplitl
    · iunfold storePendingR
      iframe Hp1
      iexists γb, x
      iframe Hbind
      simp only [hr0, Option.getD_some]
      iexact Hb
    ipureintro
    rw [hr0]
    exact hb σ hσ
  ihave #Hgs : histGsR γw γsh $$ []
  · iunfold histGsR; iexists Hs0, S, γtz, γa; iexact HrR
  ihave Hinvu : |={E}=> storeInvR a γw cl id sd sloc $$ [Hw1 Hrep Hct Hs1 HS Hpending H1 H2]
  · iunfold storeInvR
    iapply inv_alloc
    inext; ileft
    iapply storeRest_intro a γw cl id sd i w Hs0 S γsh Hs0
    iframe HnR Hgs HS Hpending Hct H1 H2
    isplitl [Hw1]
    · iunfold walAbsU; iexact Hw1
    isplitl [Hrep]
    · iapply walRepRS_ofRestRepAt a cl S i Hs0 w
      iframe Htie Hrep
    rw [hx]
    iframe Hs1
    iunfold storeCertR
    iexists C, A
    iframe HC HA
    ipureintro; exact hW
  imod Hinvu with #Hinv
  imodintro
  iexists γw
  iframe Hbind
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
  · iunfold sdAtR; iexists γb, γT :: γm :: x.toList; rw [hx]; iexact Hk
  isplitr
  · iexact Hinv
  isplitr
  · iunfold WalU.walAreaKeepU
    iframe Hai
    ipureintro; exact ⟨hp.1, hp.2, hfa, hrb⟩
  isplitl [Hak]
  · iexact Hak
  isplitl [Hp2]
  · iexact Hp2
  · iframe HnR HtR Hcf
    isplitl [Hs2]
    · rw [hx]; iexact Hs2
    isplitr
    · ipureintro; exact hwa
    iexists γm; iexact Hnm

end alloc

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
