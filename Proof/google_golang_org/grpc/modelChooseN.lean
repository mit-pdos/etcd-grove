/-
The proof of `Spec/google_golang_org/grpc/modelChooseN.lean` over the trusted model
(`TrustedCode/google_golang_org/grpc.lean`): `0` for `n ≤ 0`; else an arbitrary `int`, returned if
in `[0, n)`, else the model diverges (which a WP allows).
-/
module

public import Spec.google_golang_org.grpc.modelChooseN

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

omit sem package_sem in
/-- The model's divergence: `(rec: f <> := f #()) #()` never returns. -/
private theorem wp_diverge (Φ : val → IProp GF) :
    ⊢ WP (glv(rec: "diverge" <> := "diverge" #()) #()) {{ Φ }} := by
  iloeb as IH
  wp_call
  iexact IH

theorem grpc.modelChooseN.wp_proof : grpc.modelChooseN.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start as -
  wp_if_destruct
  · iapply HΦ; ipureintro
    constructor
    · intro h; word
    · intro _; rfl
  wp_apply wp_ArbitraryInt as %i _
  wp_if_destruct
  · wp_if_destruct
    · iapply wp_diverge
    · iapply HΦ; ipureintro
      constructor
      · intro _; constructor <;> word
      · intro h; word
  · iapply wp_diverge

end proof

end EtcdGrove
end Perennial
