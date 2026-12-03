/-
The proof of `parseTarget` (`Spec/google_golang_org/grpc/parseTarget.lean`).
-/
module

public import Spec.google_golang_org.grpc.parseTarget
public import Spec.net.url.Parse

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
variable [url_sem : net.url.Assumptions]

theorem grpc.parseTarget.wp_proof (wp_Parse : net.url.Parse.spec (GF := GF) (hG := hG)) :
    grpc.parseTarget.spec (GF := GF) (hG := hG) := by
  intro target hok
  wp_start
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Parse target hok)
  iintro %u %err Hpost
  cases hp : net.url.parseURL target with
  | ok r =>
    simp only
    icases Hpost with ⟨%herr, %ul, Hu, -⟩
    subst herr
    wp_auto
    iapply HΦ
    ipureintro
    exact ⟨rfl, ul, rfl⟩
  | err =>
    simp only
    icases Hpost with %herr
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl herr
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    ipureintro
    exact herr
  | excluded =>
    simp only
    icases Hpost with %herr
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl herr
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    ipureintro
    exact herr

end proof

end EtcdGrove
end Perennial
