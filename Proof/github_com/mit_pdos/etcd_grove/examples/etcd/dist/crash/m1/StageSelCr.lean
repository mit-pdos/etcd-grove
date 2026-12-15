/- I-L. (2026-12-14, #92 7710133744) **The Stage 1 selection at the combined writer link, for apply's unrestricted
`specOn`**. `selCrLink γil` is `crLink γr lw γr.raft.raft.boot.length γil` at the nonrevocable lease modes (`crApplyNames γr`), and
off them a link whose boot and live parts both carry `⌜crApplyNames γr⌝` (`guardLink`), so an off-stage server refutes
itself through `isServerM`'s `consInv`/`consLk` (`isServerM_selCr_stage`). No assumption that all `ReadNames` are Stage 1.
* `selCrLink_on`: the reduction at the deployment (definitional after rewriting `crApplyNames γr`);
  `isServerM_selCr_install`: a server at `crLink` (boot length) is one at `selCrLink` there, and back.
* `specOn_selCr`: `specOnCr` at `crLink` (any `qo`, `CIPc`, `Tripc`, `HkS`, `TMsc`, raw predicate `W.P`) gives apply's
  `specOn` at `selCrLink`, channel and hook unchanged.
* `entryOpsSelCr`: `EntryLinkOps` at `selCrLink`, loan set (`writerEntryOpsCrBootOpt` on stage, refuted off stage).
The deployment fact depends on `γr` alone, which every membership step keeps. Defs tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterEntryOpsCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- A link whose boot and live parts both carry the pure fact `φ`. -/
def guardLink (φ : Prop) (L : TLink GF) : TLink GF :=
  ⟨iprop(⌜φ⌝ ∗ L.B), fun π s => iprop(⌜φ⌝ ∗ L.IL π s), by infer_instance, fun _ _ => by infer_instance⟩

theorem consLk_guard (γ : ApplyNames) (φ : Prop) (L : TLink GF) (s : ApplyState) :
    consLk γ (guardLink φ L) s ⊢ ⌜φ⌝ := by
  simp only [consLk, guardLink]
  iintro (⟨⟨%h, -⟩, -, -⟩ | ⟨-, %h, -⟩) <;> ipureintro <;> exact h

/-- The protocol invariant at a guarded link yields the guard. -/
theorem consInv_guard (γ : ApplyNames) (Rw : TRow GF) (φ : Prop) (L : TLink GF) :
    inv applyN (consInv γ Rw (guardLink φ L)) ⊢ |={⊤}=> ⌜φ⌝ := by
  by_cases hφ : φ
  · iintro -; imodintro; ipureintro; exact hφ
  iintro #Hinv
  iinv Hinv with >Hi Hclose
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, -, -, -, -, HL⟩
  ihave %h := consLk_guard (γ.withPh π) φ L s $$ HL
  exact absurd h hφ

open Classical in
/-- **The Stage 1 selection at the combined writer link**: `crLink` at the boot length at the nonrevocable lease modes, else the
guarded link that refutes itself. -/
def selCrLink (γil : GName) (γr : ReadNames) (_k0 : Nat) (lw : GName) : TLink GF :=
  if crApplyNames γr then crLink γr lw γr.raft.raft.boot.length γil
  else guardLink (crApplyNames γr) (crLink γr lw γr.raft.raft.boot.length γil)

/-- The reduction at the deployment: at the nonrevocable lease modes the selection is `crLink` at the boot length. -/
theorem selCrLink_on (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) (h : crApplyNames γr) :
    selCrLink (GF := GF) γil γr k0 lw = crLink γr lw γr.raft.raft.boot.length γil := by
  simp only [selCrLink, ite_eq_left h]

theorem selCrLink_off (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) (h : ¬ crApplyNames γr) :
    selCrLink (GF := GF) γil γr k0 lw = guardLink (crApplyNames γr) (crLink γr lw γr.raft.raft.boot.length γil) := by
  simp only [selCrLink, ite_eq_right h]

/-- The protocol invariant at the selection gives the nonrevocable lease modes, in either arm. -/
theorem consInv_selCr_stage (γ : ApplyNames) (Rw : TRow GF) (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) :
    inv applyN (consInv γ Rw (selCrLink γil γr k0 lw)) ⊢ |={⊤}=> ⌜crApplyNames γr⌝ := by
  by_cases h : crApplyNames γr
  · iintro -; imodintro; ipureintro; exact h
  rw [selCrLink_off γil γr k0 lw h]
  exact consInv_guard γ Rw _ _

/-- **A server at the selection is at the nonrevocable lease modes** (`isServerM`'s `consInv`, `consLk` in either arm). -/
theorem isServerM_selCr_stage (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (γil : GName) (k0 : Nat) (Pf : backend.Data → IProp GF)
    (PrW : GMap GoString backend.BktData → IProp GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF) (TMs : TMFam GF)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isServerM s γ ci TM E ρ γr Pf (selCrLink γil γr k0 ρ.lw) PrW CIP HkS TMs TMh ⊢ |={⊤}=> ⌜crApplyNames γr⌝ := by
  iintro H
  iunfold isServerM at H
  icases H with ⟨-, Hci, -⟩
  iunfold isServerCI at Hci
  icases Hci with ⟨-, -, #Hinv, -⟩
  iapply consInv_selCr_stage $$ Hinv

/-- **Installing the selection at the actual deployment**: at the nonrevocable lease modes a server at `crLink` (boot length) is a
server at `selCrLink` (the two are equal). -/
theorem isServerM_selCr_install (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (γil : GName) (k0 : Nat) (Pf : backend.Data → IProp GF)
    (PrW : GMap GoString backend.BktData → IProp GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF) (TMs : TMFam GF)
    (h : crApplyNames γr) :
    isServerM s γ ci TM E ρ γr Pf (selCrLink γil γr k0 ρ.lw) PrW CIP HkS TMs =
      isServerM s γ ci TM E ρ γr Pf (crLink γr ρ.lw γr.raft.raft.boot.length γil) PrW CIP HkS TMs := by
  rw [selCrLink_on γil γr k0 ρ.lw h]

/-- A guarded split: the guard from the shared part of either branch of the entry's `if v3`. -/
theorem if_guard (b : Bool) (S R1 R2 : IProp GF) (φ : Prop) (hS : S ⊢ |={⊤}=> ⌜φ⌝) :
    (if b then iprop(S ∗ R1) else iprop(S ∗ R2)) ⊢ |={⊤}=> ⌜φ⌝ := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> iintro ⟨HS, -⟩ <;> iapply hS $$ HS

/-- **`specOnCr` at the combined writer link gives apply's `specOn` at the selection**: on stage the two triples
agree after `selCrLink_on`; off stage the server in the precondition refutes itself (`isServerM_selCr_stage`). -/
theorem specOn_selCr (γil : GName) (W : WriterPr GF) {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF} {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF}
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family, carried
    {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    (hS : EtcdServer.applyEntryNormal.specOnCr (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil) (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls)
      qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan)) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch)
      (Chan := Chan) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt
  by_cases h : crApplyNames γr
  · rw [selCrLink_on γil γr k0 ρ.lw h]
    exact hS s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt h trivial
  · iintro %Φ ⟨-, -, -, Hif⟩ -
    imod (if_guard v3 _ _ _ _ (isServerM_selCr_stage s γ ci TM E ρ γr γil k0 _ _ _ _ _ (TMsch γr.raft.raft.cl))) $$ Hif with %hs
    exact absurd hs h

/-- An off-stage step of the guarded link is vacuous. -/
theorem guard_moveK (γ : ApplyNames) (φ : Prop) (L : TLink GF) (M : IProp GF) (h : ¬ φ) :
    lkMoveK γ (guardLink φ L) M := by
  intro s k
  iintro ⟨-, HL⟩
  ihave %hφ := consLk_guard γ φ L s $$ HL
  exact absurd hφ h

theorem guard_step (γ : ApplyNames) (φ : Prop) (L : TLink GF) (R : IProp GF) (s s' : ApplyState) (h : ¬ φ) :
    lkStep γ (guardLink φ L) R s s' := by
  iintro ⟨-, HL⟩
  ihave %hφ := consLk_guard γ φ L s $$ HL
  exact absurd hφ h

/-- **The membership operations at the selection**, loan set: `writerEntryOpsCrBootOpt` at the nonrevocable lease modes, refuted
by the guarded link's invariant elsewhere. -/
theorem entryOpsSelCr (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EntryLinkOps (GF := GF) (selCrLink γil) (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo true where
  move γ γr k0 lw := by
    by_cases h : crApplyNames γr
    · rw [selCrLink_on γil γr k0 lw h]; exact (writerEntryOpsCrBootOpt γil qo W).move γ γr k0 lw
    · rw [selCrLink_off γil γr k0 lw h]; exact guard_moveK γ _ _ _ h
  advance γ γr k0 lw s i := by
    by_cases h : crApplyNames γr
    · rw [selCrLink_on γil γr k0 lw h]; exact (writerEntryOpsCrBootOpt γil qo W).advance γ γr k0 lw s i
    · rw [selCrLink_off γil γr k0 lw h]; exact guard_step γ _ _ _ _ _ h
  skip γ s i γr γw E k0 := by
    by_cases h : crApplyNames γr
    · rw [selCrLink_on γil γr k0 γw h]; exact (writerEntryOpsCrBootOpt γil qo W).skip γ s i γr γw E k0
    · intros
      iintro #Hinv
      imod consInv_selCr_stage γ TRow.triv γil γr k0 γw $$ Hinv with %hs
      exact absurd hs h
  close γ TM γr γw E k0 := by
    by_cases h : crApplyNames γr
    · rw [selCrLink_on γil γr k0 γw h]; exact (writerEntryOpsCrBootOpt γil qo W).close γ TM γr γw E k0
    · intros
      iintro ⟨#Hinv, -⟩
      iunfold backend.rbCloseS
      iintro %v0 %v1 %_ %_ %_ - - -
      imod consInv_selCr_stage γ TRow.triv γil γr k0 γw $$ Hinv with %hs
      exact absurd hs h

end Perennial.EtcdGrove.etcd_dist.Skel
