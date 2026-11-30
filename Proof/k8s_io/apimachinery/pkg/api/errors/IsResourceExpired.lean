/-
Proof of `apierrors.IsResourceExpired` (`Spec/k8s_io/apimachinery/pkg/api/errors/IsResourceExpired.lean`)
over its body, `ReasonForError(err) == StatusReasonExpired` (K10-43, 2026-11-30; until then a named
hypothesis of its callers).
-/
module

public import Spec.k8s_io.apimachinery.pkg.api.errors.IsResourceExpired
public import Spec.k8s_io.apimachinery.pkg.api.errors.ReasonForError
public import Proof.k8s_io.apimachinery.pkg.api.errors.Checks

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apierrors

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apimachinery.pkg.api.errors.Assumptions]

theorem IsResourceExpired.wp_proof
    (wp_ReasonForError : ReasonForError.spec (GF := GF) (hG := hG)) :
    IsResourceExpired.spec (GF := GF) (hG := hG) := by
  intro err
  wp_start as #Hpre
  wp_auto
  wp_apply (wp_ReasonForError err) $$ [Hpre] as %r #Hr
  · iframe
    iexact Hpre
  try wp_auto
  iapply HΦ
  iintro !> %w #Hw
  ihave %h := Hr $$ Hw
  ipureintro
  subst h
  cases w <;> rfl

end proof

end apierrors
end EtcdGrove
end Perennial
