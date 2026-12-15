/- I-L, I-S. A server keeps its logical apply names across changes to
the physical backend. Record that fact beside the installed hook so that
the snapshot job can match its apply worker to the selected store. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] {GF : BundledGFunctors}

open Classical in
def hookWithNames (δ : ApplyNames)
    (H : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName) (f : val) : IProp GF :=
  if γ = δ.withPh γ.ph then H γ ci cl TM lw f else iprop(False)

instance hookWithNames_persistent (δ : ApplyNames)
    (H : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (H γ ci cl TM lw f)]
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName) (f : val) :
    Persistent (hookWithNames δ H γ ci cl TM lw f) := by
  unfold hookWithNames
  split <;> infer_instance

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
  [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The logical names stay fixed when a successor replaces the physical names. -/
theorem beSucc_withNames {δ γ γ' : ApplyNames} {E E' : apply.AEnv GF}
    (h : γ = δ.withPh γ.ph) (hs : beSucc γ E γ' E') : γ' = δ.withPh γ'.ph := by
  calc
    γ' = γ.withPh γ'.ph := hs.1
    _ = (δ.withPh γ.ph).withPh γ'.ph := congrArg (fun a : ApplyNames => a.withPh γ'.ph) h
    _ = δ.withPh γ'.ph := rfl

theorem isServerC_withNames (δ : ApplyNames) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Lk : TLink GF)
    (PrW : GMap GoString backend.BktData → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isServerC C s γ ci TM E ρ γr Lk PrW CIP (hookWithNames δ HkS) TMs TMh ⊣⊢
      ⌜γ = δ.withPh γ.ph⌝ ∗ isServerC C s γ ci TM E ρ γr Lk PrW CIP HkS TMs TMh := by
  by_cases h : γ = δ.withPh γ.ph
  · simp only [isServerC, srvFieldsAtM, hookWithNames, ite_eq_left h]
    constructor
    · iintro H; isplitr; · ipureintro; exact h
      iexact H
    iintro ⟨-, H⟩; iexact H
  simp only [isServerC, srvFieldsAtM, hookWithNames, ite_eq_right h]
  constructor
  · iintro ⟨-, -, -, ⟨%v, -, -, -, -, -, -, Hfalse, -⟩, -⟩
    iexfalso; iexact Hfalse
  iintro ⟨%heq, -⟩
  exact absurd heq h

theorem isServerM_withNames (δ : ApplyNames) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF) (Lk : TLink GF)
    (PrW : GMap GoString backend.BktData → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    isServerM s γ ci TM E ρ γr Pf Lk PrW CIP (hookWithNames δ HkS) TMs TMh ⊣⊢
      ⌜γ = δ.withPh γ.ph⌝ ∗ isServerM s γ ci TM E ρ γr Pf Lk PrW CIP HkS TMs TMh := by
  by_cases h : γ = δ.withPh γ.ph
  · simp only [isServerM, srvFieldsAtM, hookWithNames, ite_eq_left h]
    constructor
    · iintro H; isplitr; · ipureintro; exact h
      iexact H
    iintro ⟨-, H⟩; iexact H
  simp only [isServerM, srvFieldsAtM, hookWithNames, ite_eq_right h]
  constructor
  · iintro ⟨-, -, -, ⟨%v, -, -, -, -, -, -, Hfalse, -⟩, -⟩
    iexfalso; iexact Hfalse
  iintro ⟨%heq, -⟩
  exact absurd heq h

end Perennial.EtcdGrove
