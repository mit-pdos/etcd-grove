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
- the at-rest WAL: `walRestRep`'s saved arm is where the store starts (`walRepRS_ofRestRepAt`), and `walRestW` is the
  crash's output;
- the lent marker `walLentAt` (`walLentImgK`, piece 3).

Its representation (`walRepRS`, ledger piece 4 amendments 7-8, "Invariant first") is one fact true in every phase,
`walRestOkR`: the store's abstract state is a history's at its synced mark, with a write by the mark, every prefix a
crash may keep well formed, and the history at rest `Hs0` a synced prefix. It is stated once; what differs between the
phases is only where the files live:
- **at rest** (closed, before `wal.Open`, `bootstrap.go:848`; or with `RecordSnapshotDrop`'s drop record committed
  and no handle yet, `dr` saying which): the kept files `walFilesK`;
- **at the handle**: the WAL open as `h` from `openWALFromSnapshot` until `RestartNode`: its history authority
  `walHistH h H true`, synced to the mark (crash-dev v2: no second copy). C12's catch-up writes are the store's steps
  (ledger 2de0ebc413a, item 4).
The crash is proved once from the shared fact (`walRepRS_crash`, through `walRestRep_ofPrefix`). The shared fact
carries the per-cut image `keepTie cl S0 H m` (ledger piece 4 amendments 11-12): every cut a crash may keep reads
records holding raft's restart state `S0` (the store's record `histRecR`), or `S0` moved by raft's boot law.

Raft's state (amendments 11-12): from `walOpen` the store's core holds `raftState cl id S0` with its half of a pending
one-shot (`storeRaftR`); the code holds the other half, its one-use right to hand raft's state off at `newRaftNode`,
after which the core holds the receipt `□ allocatedR` (`allocPendR_shoot`). The crash returns raft's state with the
kept cut's image before the handoff (`walRepRS_crashR`). `raftState` is not `Timeless`, so the openers strip the
later through `storeBody_elim`.

After `RestartNode` the store is **lent** (`storeLentR`; it stays until the restart allocation stops taking the
WAL's history, v6 §2.2, ledger amendment 12 (d)): raft's durable invariant `rnDurInvK` holds the history and the
abstract state's ghost variable whole (`rnDurK_allocH.law`). The store keeps the lent marker `walLentAt` and the
area's crash token, which is what the lent crash `walKeep_crashK_img` needs (`walLentImgK`).

Defs tier: definitions only.
-/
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
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walLentAt walOkFrom)
open WalU (auxOf HandV walRestRep)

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

/-- A saved at-rest WAL's state is its history's at the files' synced mark (amendment 10: `storeR_alloc`'s fact). -/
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

/-- **The restart store's representation** (I-W, I-CU; ledger 2026-12-12, piece 4 amendments 7-8 and 11-12, "Invariant
first"; see the module's docstring), at the pin `p`, the store's history at rest `Hs0` and raft's restart state `S0`
(its record `histRecR`): the shared fact `walRestOkR` at a history `H`, synced mark `m` and the metadata
`walMetaEnc id cid`, with the per-cut image `keepTie cl S0 H m` (every cut a crash may keep, from the mark on, reads
records holding `S0`, or `S0` moved by raft's boot law after C12's raised `Save`), true in every phase, and where the
files live:
- **at rest** (`p = (i, none)`): the kept files at incarnation `i`, synced at `m = |Hs0|`, their facts at `H = Hs0`
  or, with the drop record committed (`dr`, only when a drop is pending), at `H = walRestartHist Hs0`;
- **at the handle** (`p` names the open WAL `h`, at the metadata): the history authority `walHistH h H true`, synced
  to `m`.
These are two different resources (the files, or the handle's authority over them), not two copies of a fact. -/
def walRepRS (a : WalA GF) (cl : Cluster) (S0 : RaftState) (p : PinR) (Hs0 : WalHist) (w : WalAbs) : IProp GF :=
  iprop(∃ (id cid : w64) (H : WalHist) (m : Nat), ⌜walRestOkR Hs0 (walMetaEnc id cid) H m w⌝ ∗
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S0 H m ∗
    ((∃ (σ : StorContents) (dr : Bool), ⌜p.2 = none ∧ m = Hs0.length ∧
        H = (if dr then walRestartHist Hs0 else Hs0) ∧ (dr = true → walNeedsDrop Hs0 = true)⌝ ∗
        walFilesK a id cid p.1 σ Hs0 dr) ∨
      (∃ h : WalH GF, ⌜p = (h.γ.inc, some (h.γ.inc, h.γh, h.md)) ∧ h.toWalA = a ∧ h.md = walMetaEnc id cid⌝ ∗
        walHistH h H true ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m)))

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

/-- **The restart store's record at rest, raw** (I-W, I-R; ledger 2026-12-12, piece 4 amendments 5, 6 and 11-12): the
history `Hs` of the WAL `walOpen` found, raft's restart state `S0` (`walOpen`'s image's `x.S`, which does not move until
the restart allocation: C12's handle laws keep it), the name `γt` of the store's saved torn fact (`tornAtR`) and the
name `γa` of the one-shot of raft's state's handoff (`allocPendR`/`allocatedR`), fixed at `storeR_alloc` (persistent: a
discarded `dghostVar`). Its slot is the fifth auxiliary name `(auxOf γw).2.2.2.2`, which m1's fresh store uses for its
`lendArm` token; the restart store lends nothing through it: this record is its only use there. -/
def histRecR (γw : GName) (Hs : WalHist) (S0 : RaftState) (γt γa : GName) : IProp GF :=
  dghostVar (GF := GF) (auxOf γw).2.2.2.2 .discard (Hs, S0, γt, γa)

instance histRecR_persistent (γw : GName) (Hs : WalHist) (S0 : RaftState) (γt γa : GName) :
    Persistent (histRecR (GF := GF) γw Hs S0 γt γa) := by
  unfold histRecR; infer_instance

instance histRecR_timeless (γw : GName) (Hs : WalHist) (S0 : RaftState) (γt γa : GName) :
    Timeless (histRecR (GF := GF) γw Hs S0 γt γa) := by
  unfold histRecR; infer_instance

/-- Two raw records of one store agree. -/
theorem histRecR_agree (γw : GName) (Hs Hs' : WalHist) (S0 S0' : RaftState) (γt γt' γa γa' : GName) :
    ⊢ histRecR (GF := GF) γw Hs S0 γt γa -∗ histRecR γw Hs' S0' γt' γa' -∗
      ⌜Hs = Hs' ∧ S0 = S0' ∧ γt = γt' ∧ γa = γa'⌝ := by
  iintro H1 H2
  iunfold histRecR at H1 H2
  ihave %h := dghostVar_agree (GF := GF) (auxOf γw).2.2.2.2 (Hs, S0, γt, γa) _ (Hs', S0', γt', γa') _ $$ H1 H2
  ipureintro
  simp only [Prod.mk.injEq] at h
  exact h

/-- **The restart store's record of its history at rest** (I-W; ledger 2026-12-12, piece 4 amendment 5): the
history `Hs` of the WAL `walOpen` found, fixed at `storeR_alloc` (`histRecR`'s first component). `walRepRS` at rest is at
it (at the handle it is a synced prefix, `walRestOkR`), so the open's calls (`Open`, `ReadAll`, `RecordSnapshotDrop`,
the handle step) see one history, with its snapshot records (which the abstract state's reads do not fix). -/
def histAtR (γw : GName) (Hs : WalHist) : IProp GF :=
  iprop(∃ (S0 : RaftState) (γt γa : GName), histRecR γw Hs S0 γt γa)

instance histAtR_persistent (γw : GName) (Hs : WalHist) : Persistent (histAtR (GF := GF) γw Hs) := by
  unfold histAtR; infer_instance

instance histAtR_timeless (γw : GName) (Hs : WalHist) : Timeless (histAtR (GF := GF) γw Hs) := by
  unfold histAtR; infer_instance

/-- Two records of one store agree. -/
theorem histAtR_agree (γw : GName) (Hs Hs' : WalHist) :
    ⊢ histAtR (GF := GF) γw Hs -∗ histAtR γw Hs' -∗ ⌜Hs = Hs'⌝ := by
  iintro H1 H2
  iunfold histAtR at H1 H2
  icases H1 with ⟨%S0, %γt, %γa, H1⟩
  icases H2 with ⟨%S0', %γt', %γa', H2⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' $$ H1 H2
  ipureintro; exact h.1

/-- **The store's record with raft's restart state** (I-W, I-R; ledger piece 4 amendments 11-12): `histRecR`'s history
at rest and raft's state `S0`. Persistent. -/
def histSR (γw : GName) (Hs : WalHist) (S0 : RaftState) : IProp GF :=
  iprop(∃ γt γa : GName, histRecR γw Hs S0 γt γa)

instance histSR_persistent (γw : GName) (Hs : WalHist) (S0 : RaftState) : Persistent (histSR (GF := GF) γw Hs S0) := by
  unfold histSR; infer_instance

instance histSR_timeless (γw : GName) (Hs : WalHist) (S0 : RaftState) : Timeless (histSR (GF := GF) γw Hs S0) := by
  unfold histSR; infer_instance

theorem histSR_histAtR (γw : GName) (Hs : WalHist) (S0 : RaftState) :
    histSR (GF := GF) γw Hs S0 ⊢ histAtR γw Hs := by
  iintro H
  iunfold histSR at H
  icases H with ⟨%γt, %γa, H⟩
  iunfold histAtR
  iexists S0, γt, γa
  iexact H

/-- Two records with raft's state agree. -/
theorem histSR_agree (γw : GName) (Hs Hs' : WalHist) (S0 S0' : RaftState) :
    ⊢ histSR (GF := GF) γw Hs S0 -∗ histSR γw Hs' S0' -∗ ⌜Hs = Hs' ∧ S0 = S0'⌝ := by
  iintro H1 H2
  iunfold histSR at H1 H2
  icases H1 with ⟨%γt, %γa, H1⟩
  icases H2 with ⟨%γt', %γa', H2⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' $$ H1 H2
  ipureintro; exact ⟨h.1, h.2.1⟩

/-- **Raft's state not yet handed off, at fraction `q`** (I-R, I-W; ledger piece 4 amendments 11-12 (b)): the pending
state of the store's one-shot `γa` (named by its record). The store's raft conjunct holds `½`; `storeR_alloc` gives the
code the other `½`, its one-use right to hand raft's state off at `newRaftNode`, consumed by the shot. -/
def allocPendR (γw : GName) (q : Qp) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa : GName), histRecR γw Hs S0 γt γa ∗
    dghostVar (GF := GF) γa (DFrac.own q) false)

/-- **Raft's state handed off** (I-R, I-W; ledger piece 4 amendments 11-12): the store's one-shot shot, persistent; only
the whole pending state makes it, so it is the unforgeable receipt that raft's state `S0` now belongs to the
durability owner allocated for this incarnation. -/
def allocatedR (γw : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa : GName), histRecR γw Hs S0 γt γa ∗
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
  icases Hp with ⟨%Hs, %S0, %γt, %γa, #Hr, Hp⟩
  icases Ha with ⟨%Hs', %S0', %γt', %γa', #Hr', Ha⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' $$ Hr Hr'
  obtain ⟨-, -, -, rfl⟩ := h
  ihave %h2 := dghostVar_agree (GF := GF) γa false _ true _ $$ Hp Ha
  exact absurd h2 (by decide)

/-- **The shot** (I-R, I-W): both halves of the pending state make the receipt. -/
theorem allocPendR_shoot (γw : GName) :
    ⊢ allocPendR (GF := GF) γw (1 : Qp).half -∗ allocPendR γw (1 : Qp).half ==∗ allocatedR γw := by
  iintro Hp Hp'
  iunfold allocPendR at Hp Hp'
  icases Hp with ⟨%Hs, %S0, %γt, %γa, #Hr, Hp⟩
  icases Hp' with ⟨%Hs', %S0', %γt', %γa', #Hr', Hp'⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' $$ Hr Hr'
  obtain ⟨-, -, -, rfl⟩ := h
  imod (dghostVar_update_halves (GF := GF) true γa false false) $$ Hp Hp' with ⟨Hp, -⟩
  imod (dghostVar_persist (GF := GF) γa (1 : Qp).half true) $$ Hp with #Hw
  imodintro
  iunfold allocatedR
  iexists Hs, S0, γt, γa
  iframe Hr Hw

/-- **The store's raft conjunct** (I-R, I-W; ledger piece 4 amendments 11-12): raft's restart state `S0` and the store's
pending half until the handoff at `newRaftNode`, the receipt after. Stated reason for the disjunction: whether
`newRaftNode` has run is a program fact; the move is one-way (nothing moves back). -/
def storeRaftR (γw : GName) (cl : Cluster) (id : w64) (S0 : RaftState) : IProp GF :=
  iprop((raftState cl id S0 ∗ allocPendR γw (1 : Qp).half) ∨ □ allocatedR γw)

/-- **The restart store's record of its torn status at rest** (I-W; ledger 2026-12-12, piece 4 amendment 6): the
store's record (`histRecR`) names a discarded saved proposition, allocated by `storeR_alloc`, whose content is the
torn fact of the store's own area `a` and incarnation `i` (`walTornI a.dir i` at `a`'s instances). Fixed at
allocation, as `histAtR` and `sdAtR` are; it records no state that changes, so it is neither an overlay ghost nor a
lent mode. It is how a torn fact found by a read at the code's area (`RestartWI.tornR`'s realization, `tornRR`) is
known again at the code's area later, from `γw` alone (`tornRR_at`). Persistent. -/
def tornAtR (γw : GName) (a : WalA GF) (i : Nat) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa : GName), histRecR γw Hs S0 γt γa ∗
    savedPropOwn (GF := GF) γt .discard
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i))

instance tornAtR_persistent (γw : GName) (a : WalA GF) (i : Nat) : Persistent (tornAtR (GF := GF) γw a i) := by
  unfold tornAtR; infer_instance

/-- **`RestartWI.tornR`'s realization: the WAL met a torn record** (I-W; ledger 2026-12-12, piece 4 amendment 6): the
store's saved torn fact (`tornAtR`'s proposition, named by the store's record) holds. Persistent. -/
def tornRR (γw : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (S0 : RaftState) (γt γa : GName) (P : IProp GF), histRecR γw Hs S0 γt γa ∗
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
  icases Ha with ⟨%Hs, %S0, %γt, %γa, #Hr, #Hp⟩
  iunfold tornRR
  iexists Hs, S0, γt, γa, (WalFs.walTornI a.dir i)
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
  icases Hn with ⟨%Hs, %S0, %γt, %γa, %P, #Hr, #Hp, #HP⟩
  icases Ha with ⟨%Hs', %S0', %γt', %γa', #Hr', #Hp'⟩
  ihave %h := histRecR_agree γw Hs Hs' S0 S0' γt γt' γa γa' $$ Hr Hr'
  obtain ⟨-, -, rfl, -⟩ := h
  ihave #Heq := saved_prop_agree γt DFrac.discard DFrac.discard P (WalFs.walTornI a.dir i) $$ Hp Hp'
  ihave Ht : ▷ WalFs.walTornI a.dir i $$ [HP]
  · inext
    ihave Hiff := internalEq_iff _ _ $$ Heq
    icases Hiff with ⟨Hiff, -⟩
    iapply Hiff $$ HP
  iapply (Timeless.timeless (P := WalFs.walTornI a.dir i)) $$ Ht

/-- **The restart store's core without raft's state** (I-W, I-S; `Timeless`): the store's half of the abstract state
`w`, its representation at the handle pin `p`, the history at rest `Hs0` and raft's restart state `S0` (with its record
`histSR`), the area's crash token, the pin's half (the code's handle holds the other), and the keep's facts at `w`. -/
def storeCoreTR (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) (w : WalAbs) (p : PinR)
    (Hs0 : WalHist) (S0 : RaftState) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walAbsU (GF := GF) γw (1 : Qp).half w ∗ walRepRS a cl S0 p Hs0 w ∗
    histSR γw Hs0 S0 ∗ WalFs.walCrashTok ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half p ∗ storeCertR cl sd w)

/-- **The restart store's core** (I-W, I-S, I-R; ledger piece 4 amendments 11-12): `storeCoreTR` and raft's conjunct
`storeRaftR` at the record's `S0` (raft's state until the handoff at `newRaftNode`, the receipt after). -/
def storeCoreR (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) : IProp GF :=
  iprop(∃ (w : WalAbs) (p : PinR) (Hs0 : WalHist) (S0 : RaftState), storeCoreTR a γw cl sd w p Hs0 S0 ∗
    storeRaftR γw cl id S0)

/-- **The restart store lent to raft** (I-W, I-R; `RestartNode`, `bootstrap.go:675`): raft's durable invariant holds
the open WAL `h`'s history, the abstract state's ghost variable whole and the reads' certificates
(`rnDurK_allocH.law`). The store keeps the lent marker at the synced mark `m ≥ 1` (`walLentAt`, as `walLentImgK`), the
area's crash token, and the pin's half at `h`. -/
def storeLentR (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (h : WalH GF) (m : Nat), walLentAt h h.md m ∗ WalFs.walCrashTok ∗
    ghostVar (auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗ ⌜h.toWalA = a ∧ 1 ≤ m⌝ ∗ allocatedR γw)

-- The restart store's namespace is `Skel.walStoreRN` (`restart/Ops.lean`, ledger `7a924ef013f`; disjoint from m1's
-- `walStoreUN`, `memberUN`, `freshCellN`).

/-- **I-W at a restart: the restart store's invariant** (see the module's docstring), at the member's cluster `cl` and
the certificates `sd` of the WAL's snapshot records. Its body is the core (closed or open at restart) or lent; after a
crash, the crash token `(auxOf γw).1` (the keep's `tokW`). -/
def storeInvR (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) : IProp GF :=
  inv walStoreRN iprop(storeCoreR a γw cl id sd ∨ storeLentR a γw ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1)

instance storeInvR_persistent (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) :
    Persistent (storeInvR a γw cl id sd) := by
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

instance walRepRS_timeless (a : WalA GF) (cl : Cluster) (S0 : RaftState) (p : PinR) (Hs0 : WalHist) (w : WalAbs) :
    Timeless (walRepRS a cl S0 p Hs0 w) := by
  unfold walRepRS; infer_instance

/-- The keep's facts are timeless at timeless certificates (`srvSnapSd`'s are own-based), so the store's steps open
it without a later. -/
instance storeCertR_timeless (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (w : WalAbs) :
    Timeless (storeCertR cl sd w) := by
  unfold storeCertR Perennial.EtcdGrove.Robust.SDK; infer_instance

instance storeCoreTR_timeless (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (w : WalAbs) (p : PinR) (Hs0 : WalHist) (S0 : RaftState) :
    Timeless (storeCoreTR a γw cl sd w p Hs0 S0) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeCoreTR; infer_instance

instance storeLentR_timeless (a : WalA GF) (γw : GName) : Timeless (storeLentR a γw) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeLentR; infer_instance

/-- **Opening the store's body** (I-W, I-R; ledger piece 4 amendment 12 (c)): raft's state is not `Timeless` (sealed,
its body holds an `inv`), so an opening strips the later from the core's other conjuncts (`storeCoreTR`, timeless) and
keeps `▷` on raft's conjunct, which the closing puts back unchanged. -/
theorem storeBody_elim (a : WalA GF) (γw : GName) (cl : Cluster) (id : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] :
    ▷ (storeCoreR a γw cl id sd ∨ storeLentR a γw ∨
        crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1) ⊢
      ◇ ((∃ (w : WalAbs) (p : PinR) (Hs0 : WalHist) (S0 : RaftState), storeCoreTR a γw cl sd w p Hs0 S0 ∗
          ▷ storeRaftR γw cl id S0) ∨ storeLentR a γw ∨
        crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1) := by
  iintro H
  icases H with (Hb | Hl | Hc)
  · iunfold storeCoreR at Hb
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%w, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%p, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs0, Hb⟩
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%S0, Hb⟩
    icases Hb with ⟨Ht, Hr⟩
    imod Ht
    imodintro
    ileft
    iexists w, p, Hs0, S0
    iframe Ht Hr
  · imod Hl
    imodintro
    iright; ileft; iexact Hl
  · imod Hc
    imodintro
    iright; iright; iexact Hc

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

/-- **The restart store's crash** (I-W; ledger 2026-12-12, piece 4 amendments 7-8, "Invariant first"): whatever the
phase, a crash leaves the WAL at rest at a `walAbsCrash` successor of the store's state. The shared fact
`walRestOkR` is read once and `walRestRep_ofPrefix` applied once; the arms give only the files' continuation at a
prefix `j ≥ m` (`walFilesK_crashP` at rest, `walHistH_crashK` at the handle, the handle's area being the store's).
Not closed here (#92 7656021947): whether K1's `recover` reads the successor right (a successor reading only
`[snap m]` with no state record) is the keep crash law's, under G10's founder exclusion. -/
theorem walRepRS_crash [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (L2 : GooseLocalGS GF)
    (a : WalA GF) (W' : WalFs.WalGS GF) (cl : Cluster) (S0 : RaftState) (p : PinR) (Hs0 : WalHist) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRepRS a cl S0 p Hs0 w ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash w w' ∧ w'.contents? = some σ'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' ∗
        (wal.crashImageR (GF := GF) cl S0 σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S0 σ') := by
  iintro ⟨Hcs, Hr⟩
  iunfold walRepRS at Hr
  icases Hr with ⟨%id, %cid, %H, %m, %hok, #Ht, Hr⟩
  obtain ⟨rfl, hokf, hnz, -, -, -⟩ := hok
  icases Hr with (⟨%σ, %dr, %hp, HK⟩ | ⟨%h, %hp, HH, #Hsy⟩)
  · obtain ⟨-, rfl, rfl, -⟩ := hp
    icases walFilesK_crashP a W' id cid p.1 σ Hs0 dr $$ [Hcs HK] with ⟨%j, %hj, Hf⟩
    · iframe Hcs HK
    iapply walRestRep_ofPrefixT L2 a W' id cid cl S0 _ Hs0.length j hnz hokf hj
    isplitl []
    · iexact Ht
    · iexact Hf
  · obtain ⟨-, rfl, hmd⟩ := hp
    letI := h.ext; letI := h.semOk; letI := h.has
    icases Robust.walHistH_crashK h W' H m id cid hmd $$ [Hcs HH] with ⟨-, %j, %hj, Hf⟩
    · iframe Hcs HH Hsy
    iapply walRestRep_ofPrefixT L2 h.toWalA W' id cid cl S0 H m j hnz hokf hj
    isplitl []
    · iexact Ht
    · iexact Hf

/-- **The restart store's crash with raft's state** (I-W, I-R; ledger piece 4 amendments 11-12): `walRepRS_crash`, and
raft's conjunct: before the handoff, raft's restart state `S0` with the kept cut's image (`S0`'s, or `S0` moved by the
boot law); after it, the receipt (the durability owner returns raft's state, `durOwn_crash`). -/
theorem walRepRS_crashR [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (L2 : GooseLocalGS GF)
    (a : WalA GF) (W' : WalFs.WalGS GF) (γw : GName) (cl : Cluster) (id : w64) (S0 : RaftState) (p : PinR)
    (Hs0 : WalHist) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRepRS a cl S0 p Hs0 w ∗
        storeRaftR γw cl id S0 ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash w w' ∧ w'.contents? = some σ'⌝ ∗
        WalU.walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' ∗
        ((raftState cl id S0 ∗
            (wal.crashImageR (GF := GF) cl S0 σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S0 σ')) ∨
          □ allocatedR γw) := by
  iintro ⟨Hcs, Hr, HR⟩
  icases walRepRS_crash L2 a W' cl S0 p Hs0 w $$ [Hcs Hr] with ⟨%w', %σ', %hw, Hrest, #Hd⟩
  · iframe Hcs Hr
  iexists w', σ'
  iframe Hrest
  isplitr
  · ipureintro; exact hw
  iunfold storeRaftR at HR
  icases HR with (⟨HS, -⟩ | #Ha)
  · ileft; iframe HS Hd
  · iright; iexact Ha

/-- **The closed files are the store's representation at rest** (I-W; `storeR_alloc`'s start, ledger piece 4
amendment 7): `walRestRep`'s saved arm at the incarnation `i` and the history `Hs0` is `walRepRS`'s at-rest arm at
`dr = false`, the shared fact from the files' facts (`walFilesK_restOk`). -/
theorem walRepRS_ofRestRepAt (a : WalA GF) (cl : Cluster) (S0 : RaftState) (i : Nat) (Hs0 : WalHist) (w : WalAbs) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S0 Hs0 Hs0.length ∗ walRestRepAt a i Hs0 w ⊢
      walRepRS a cl S0 ((i, none) : PinR) Hs0 w := by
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
  iunfold walRepRS
  iexists id, cid, (if false = true then walRestartHist Hs0 else Hs0), Hs0.length
  isplitr
  · ipureintro; rw [hw]; exact hok
  isplitr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Ht
  ileft
  iexists σ, false
  iframe HK
  ipureintro
  exact ⟨rfl, rfl, rfl, fun h => absurd h (by simp)⟩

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
`newRaftNode`). -/
theorem storeR_alloc (ℓ : WalU.WalLoc) (cl : Cluster) (id : w64) (sd : w64 → IProp GF) (γd γf : GName) (w : WalAbs)
    (S : RaftState) (σ : StorContents) (C : List LogEntry) (A : List Nat) (E : CoPset) (hs : walSavedAbs w)
    (hσ : w.contents? = some σ)
    (hW : Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A) :
    ⊢ WalU.walRestW (GF := GF) ℓ w -∗ skelClb (GF := GF) cl C -∗
      (□ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j) -∗ raftState cl id S -∗
      □ wal.crashImageR (GF := GF) cl S σ ={E}=∗
      ∃ (γw : GName) (a : WalA GF), walAbsU (GF := GF) γw (1 : Qp).half w ∗ WalU.walHandedU γw ∗
        token (GF := GF) (auxOf γw).1 ∗ sdAtR γw γd γf ∗ storeInvR a γw cl id sd ∗ WalU.walAreaKeepU ℓ a ∗
        walAreaFreshAK a ℓ.dir ∗ allocPendR γw (1 : Qp).half ∗ ∃ (i : Nat) (Hs : WalHist),
          ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗ histSR γw Hs S ∗ tornAtR γw a i ∗
          ⌜∃ md, w = walAbsOfHist md Hs Hs.length⌝ := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro Hr #HC #HA HS #Hci
  iunfold WalU.walRestW at Hr
  icases Hr with ⟨%a, Har, Hrep⟩
  iunfold WalU.walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases WalU.walAreaFreshAK_facts a ℓ.dir $$ Hak with ⟨%hfa, Hak⟩
  icases WalU.walAreaFreshAK_rb a ℓ.dir $$ Hak with ⟨%hrb, Hak⟩
  ihave Hrep : ∃ i Hs, walRestRepAt a i Hs w $$ [Hrep]
  · iapply (walRestRep_at (GF := GF) a w hs).1; iexact Hrep
  icases Hrep with ⟨%i, %Hs0, Hrep⟩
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
  imod (dghostVar_alloc (GF := GF) (γd, γf)) with ⟨%γk, Hk⟩
  imod (dghostVar_persist (GF := GF) γk 1 (γd, γf)) $$ Hk with #Hk
  imod (saved_prop_alloc (GF := GF)
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i)
      DFrac.discard DFrac.valid_discard) with ⟨%γtz, #Htz⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γa, Ha⟩
  have hq : (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half : DFrac) = DFrac.own 1 := by
    rw [DFrac.op_own, Qp.half_add_half]
  icases (dghostVar_split (GF := GF) γa false (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Ha]
    with ⟨Ha1, Ha2⟩
  · rw [hq]; iexact Ha
  imod (dghostVar_alloc (GF := GF) (Hs0, S, γtz, γa)) with ⟨%γn, Hn⟩
  imod (dghostVar_persist (GF := GF) γn 1 (Hs0, S, γtz, γa)) $$ Hn with #Hn
  imod (ghostVar_alloc_strong (GF := GF) w (WalU.encodes (γt, γs, γc, γk, γn))
      (WalU.encodes_infinite (γt, γs, γc, γk, γn))) with ⟨%γw, %hγ, Hw⟩
  have hx := WalU.auxOf_of_encodes hγ
  icases (ghostVar_split_half (GF := GF) γs 1 ((i, none) : PinR)).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases (ghostVar_split_half (GF := GF) γc 1 (some (0, 0, []) : HandV)).1 $$ Hc with ⟨Hc1, -⟩
  icases (ghostVar_split_half (GF := GF) γc (1 : Qp).half (some (0, 0, []) : HandV)).1 $$ Hc1 with ⟨Hc1, -⟩
  icases (ghostVar_split_half (GF := GF) γw 1 w).1 $$ Hw with ⟨Hw1, Hw2⟩
  ihave #HrR : histRecR γw Hs0 S γtz γa $$ []
  · iunfold histRecR; rw [hx]; iexact Hn
  ihave #HnR : histSR γw Hs0 S $$ []
  · iunfold histSR; iexists γtz, γa; iexact HrR
  ihave #HtR : tornAtR γw a i $$ []
  · iunfold tornAtR; iexists Hs0, S, γtz, γa; iframe Htz HrR
  ihave Hp1 : allocPendR γw (1 : Qp).half $$ [Ha1]
  · iunfold allocPendR; iexists Hs0, S, γtz, γa; iframe HrR Ha1
  ihave Hp2 : allocPendR γw (1 : Qp).half $$ [Ha2]
  · iunfold allocPendR; iexists Hs0, S, γtz, γa; iframe HrR Ha2
  ihave Hinvu : |={E}=> storeInvR a γw cl id sd $$ [Hw1 Hrep Hct Hs1 HS Hp1]
  · iunfold storeInvR
    iapply inv_alloc
    inext
    ileft
    iunfold storeCoreR
    iexists w, ((i, none) : PinR), Hs0, S
    isplitl [Hw1 Hrep Hct Hs1]
    · iunfold storeCoreTR
      iframe HnR
      rw [hx]
      iframe Hct Hs1
      isplitl [Hw1]
      · iunfold walAbsU; iexact Hw1
      isplitl [Hrep]
      · iapply walRepRS_ofRestRepAt a cl S i Hs0 w
        isplitl []
        · iexact Htie
        · iexact Hrep
      · iunfold storeCertR
        iexists C, A
        iframe HC HA
        ipureintro; exact hW
    · iunfold storeRaftR
      ileft
      iframe HS Hp1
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
  isplitl [Hp2]
  · iexact Hp2
  · iexists i, Hs0
    iframe HnR HtR
    isplitl [Hs2]
    · rw [hx]; iexact Hs2
    · ipureintro; exact hwa

end alloc

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
