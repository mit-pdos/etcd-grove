/- The combined crash writer now handles every lease mode. The selection
uses the actual boot-length link throughout apply and membership changes. -/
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

/-- Use the same boot-length link with disabled, monotone, or revocable leases. -/
def selCrLink (γil : GName) (γr : ReadNames) (_k0 : Nat) (lw : GName) : TLink GF :=
  crLink γr lw γr.raft.raft.boot.length γil

theorem selCrLink_on (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) (_h : crApplyNames γr) :
    selCrLink (GF := GF) γil γr k0 lw = crLink γr lw γr.raft.raft.boot.length γil := rfl

theorem selCrLink_off (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) (h : ¬ crApplyNames γr) :
    selCrLink (GF := GF) γil γr k0 lw = guardLink (crApplyNames γr) (crLink γr lw γr.raft.raft.boot.length γil) := by
  exact (h trivial).elim

theorem consInv_selCr_stage (γ : ApplyNames) (Rw : TRow GF) (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) :
    inv applyN (consInv γ Rw (selCrLink γil γr k0 lw)) ⊢ |={⊤}=> ⌜crApplyNames γr⌝ := by
  iintro -; imodintro; ipureintro; trivial

theorem isServerM_selCr_stage (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (γil : GName) (k0 : Nat) (Pf : backend.Data → IProp GF)
    (PrW : GMap GoString backend.BktData → IProp GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF) (TMs : TMFam GF)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isServerM s γ ci TM E ρ γr Pf (selCrLink γil γr k0 ρ.lw) PrW CIP HkS TMs TMh ⊢ |={⊤}=> ⌜crApplyNames γr⌝ := by
  iintro -; imodintro; ipureintro; trivial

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

/-- Apply's unrestricted triple follows from the combined writer for all names. -/
theorem specOn_selCr (γil : GName) (W : WriterPr GF) {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF} {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF}
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family, carried
    {TMsch : Cluster → ApplyNames → TMFam GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    {tk : Option (ApplyLeaseTicket GF)}
    (hS : EtcdServer.applyEntryNormal.specOnCr (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil) (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls)
      qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) (tk := tk)) :
    EtcdServer.applyEntryNormal.specOnF (tk := tk) (GF := GF) (hG := hG) (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) (fun _ => True) (fun _ _ => True) qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch)
      (Chan := Chan) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt _ _
  exact hS s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt trivial trivial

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

/-- Membership changes use the same physical batch writer as normal entries. -/
theorem entryOpsSelCr (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EntryLinkOps (GF := GF) (selCrLink γil) (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo true :=
  writerEntryOpsCrBootOpt γil qo W

end Perennial.EtcdGrove.etcd_dist.Skel
