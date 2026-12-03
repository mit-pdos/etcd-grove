/-
The proof of `Spec/google_golang_org/grpc/modelChooseLength.lean` over the trusted model
(`TrustedCode/google_golang_org/grpc.lean`): an arbitrary `int`, returned if non-negative, else the
model diverges (which a WP allows).
-/
module

public import Spec.google_golang_org.grpc.modelChooseLength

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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

omit sem package_sem in
/-- The model's divergence: `(rec: f <> := f #()) #()` never returns. -/
private theorem wp_diverge (Φ : val → IProp GF) :
    ⊢ WP (glv(rec: "diverge" <> := "diverge" #()) #()) {{ Φ }} := by
  iloeb as IH
  wp_call
  iexact IH

theorem grpc.modelChooseLength.wp_proof : grpc.modelChooseLength.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start as -
  wp_apply wp_ArbitraryInt as %i _
  wp_if_destruct
  · iapply HΦ; ipureintro; word
  · iapply wp_diverge

end proof

end EtcdGrove
end Perennial
