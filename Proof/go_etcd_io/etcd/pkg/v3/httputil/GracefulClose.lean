/-
GracefulClose dispatches on the response body's dynamic type through
io.Copy. The source noBody takes precedence over Discard.ReadFrom.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.httputil.GracefulClose
public import Spec.io.CopyDrain
public import GeneratedProof.go_etcd_io.etcd.pkg.v3.httputil

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.httputil.Assumptions]

open _root_.Perennial.io

/-- The translated noBody.WriteTo ignores the receiver and the destination. -/
theorem http.noBody.WriteTo.wp_proof (w : GoInterface) :
    {{ (True : IProp GF) }}
      (App (Val #(methods _root_.Perennial.net.http.noBody.ty go!"WriteTo" #_root_.Perennial.net.http.noBody.mk)) (Val #w))
    {{ RET (PairV #(W64 0) #interface.nil); True }} := by
  wp_start
  try wp_auto
  iapply HΦ; itrivial

theorem io.copyBuffer.wp_proofNoBody :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! _root_.Perennial.io.copyBuffer))
        (Val #(interface.mkOk discard.ty #discard.mk)))
        (Val #(interface.mkOk _root_.Perennial.net.http.noBody.ty #_root_.Perennial.net.http.noBody.mk))) (Val #(slice.nil)))
    {{ RET (PairV #(W64 0) #interface.nil); True }} := by
  wp_start
  have hwt : go.typeSetContains _root_.Perennial.net.http.noBody.ty WriterTo.ty = true := by
    go_type_set
  wp_auto
  simp only [hwt]
  wp_auto
  wp_apply http.noBody.WriteTo.wp_proof _
  try wp_auto
  iapply HΦ; itrivial

theorem io.Copy.wp_proofNoBody :
    {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.io.Copy)) (Val #(interface.mkOk discard.ty #discard.mk)))
        (Val #(interface.mkOk _root_.Perennial.net.http.noBody.ty #_root_.Perennial.net.http.noBody.mk)))
    {{ RET (PairV #(W64 0) #interface.nil); True }} := by
  wp_start
  wp_auto
  wp_apply io.copyBuffer.wp_proofNoBody
  try wp_auto
  iapply HΦ; itrivial

theorem httputil.GracefulClose.wp_proof
    (hDrain : _root_.Perennial.io.Copy.specDrain (GF := GF) (hG := hG))
    (hClose : http.RespCloseAny_spec (GF := GF)) :
    httputil.GracefulClose.spec (GF := GF) (hG := hG) := by
  intro resp st rd Hd
  wp_start as ⟨#Hat, #Hcl, #Hrd⟩
  iunfold http.respAt at Hat
  icases Hat with ⟨-, -, #Hbody, -⟩
  ihave %Hty := http.respCloser_ty rd $$ Hcl
  obtain ⟨⟨ty, v⟩, rfl, hty⟩ := Hty
  change http.cliBodyTyOk ty at hty
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, #Hd, -⟩
  wp_auto
  iunfold http.respDrain at Hrd
  ihave ⟨%Hempty, #Hr0⟩ := Hrd $$ %(⟨ty,v⟩ : GoInterfaceOk) %(rfl)
  change (ty = _root_.Perennial.net.http.noBody.ty → v = #_root_.Perennial.net.http.noBody.mk) at Hempty
  by_cases h : ty = _root_.Perennial.net.http.noBody.ty
  · have hv := Hempty h
    subst ty v
    wp_apply io.Copy.wp_proofNoBody
    wp_apply hClose _ _ rfl $$ [$Hcl] as %e -
    try wp_auto
    iapply HΦ; itrivial
  · have hwt : go.typeSetContains ty WriterTo.ty = false := by
      rcases hty with h0|h0|h0|h0|h0
      · exact absurd h0 h
      all_goals subst ty; go_type_set
    ihave #Hr := Hr0 $$ %h
    wp_apply hDrain ⟨ty,v⟩ hwt $$ [$Hr] as %n %err -
    wp_apply hClose _ _ rfl $$ [$Hcl] as %e -
    try wp_auto
    iapply HΦ; itrivial

end proof
end EtcdGrove
end Perennial
