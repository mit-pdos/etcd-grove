/-
Proof of `Spec/net/http/ResponseController__SetReadDeadline.lean`. Lean-first.
-/
module

public import Spec.net.http.ResponseController__SetReadDeadline

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

theorem http.ResponseController.SetReadDeadline.wp_proof :
    http.ResponseController.SetReadDeadline.spec (GF := GF) (hG := hG) := by
  intro c w dl
  wp_start as ⟨#Hrw, #Hw⟩
  iunfold http.readDeadlineOk at Hw
  icases Hw with ⟨%wi, %Hwi, #Hd⟩
  obtain ⟨rfl, hty⟩ := Hwi
  (try wp_auto)
  wp_for
  have hts : go.typeSetContains wi.ty (go.GoType.InterfaceType [(go.InterfaceElem.MethodElem go!"SetReadDeadline"
      (go.signature.Signature [_root_.Perennial.time.Time.ty] false [go.error]))]) = true := by
    rw [hty]; go_type_set
  simp only [hts, ↓reduceIte]
  (try wp_auto)
  rw [hty]
  (try rw [method_unfold (t := go.GoType.PointerType _root_.Perennial.net.http.response.ty) (m := go!"SetReadDeadline")])
  wp_apply Hd as %err -
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
