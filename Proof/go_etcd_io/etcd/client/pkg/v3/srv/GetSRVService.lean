/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/srv/GetSRVService.lean` (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.srv.GetSRVService
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

theorem srv.GetSRVService.wp_proof
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    srv.GetSRVService.spec (GF := GF) (hG := hG) := by
  intro service serviceName scheme
  wp_start as -
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk go.string #service])
    isplitr
    · ipureintro; rfl
    iintro %a ⟨Ha, -⟩
    wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%s-ssl"
        [.dir none _root_.Perennial.fmt.verb_s, .lit go!"-ssl"] _ _ _ _
        (by fmt_encode) (by fmt_fits) (.str _ _ _ .nil)) $$ [$Ha] as %s1 ⟨-, %h1⟩
    have e1 : s1 = service ++ go!"-ssl" := by
      simp (config := { decide := true }) [h1, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn]
    subst e1
    try wp_auto
    wp_if_destruct
    · rw [show srv.serviceF service [] go!"https" = service ++ go!"-ssl" by
        unfold srv.serviceF; rw [ite_eq_left rfl, ite_eq_left rfl, List.append_nil]]
      iapply HΦ; itrivial
    · wp_apply (wp_slice_literal (V := GoInterface)
        [interface.mkOk go.string #(service ++ go!"-ssl"), interface.mkOk go.string #serviceName])
      isplitr
      · ipureintro; rfl
      iintro %b ⟨Hb, -⟩
      wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%s-%s"
          [.dir none _root_.Perennial.fmt.verb_s, .lit go!"-", .dir none _root_.Perennial.fmt.verb_s] _ _ _ _
          (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ .nil))) $$ [$Hb] as %s2 ⟨-, %h2⟩
      have e2 : s2 = srv.serviceF service serviceName go!"https" := by
        unfold srv.serviceF
        rw [ite_eq_left rfl, ite_eq_right (by assumption)]
        simp (config := { decide := true }) [h2, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn]
      subst e2
      try wp_auto
      iapply HΦ; itrivial
  · wp_if_destruct
    · have e : srv.serviceF service [] scheme = service := by
        unfold srv.serviceF
        rw [ite_eq_right (by assumption), ite_eq_left rfl, List.append_nil]
      rw [e]
      iapply HΦ; itrivial
    · wp_apply (wp_slice_literal (V := GoInterface)
        [interface.mkOk go.string #service, interface.mkOk go.string #serviceName])
      isplitr
      · ipureintro; rfl
      iintro %b ⟨Hb, -⟩
      wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%s-%s"
          [.dir none _root_.Perennial.fmt.verb_s, .lit go!"-", .dir none _root_.Perennial.fmt.verb_s] _ _ _ _
          (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ .nil))) $$ [$Hb] as %s2 ⟨-, %h2⟩
      have e2 : s2 = srv.serviceF service serviceName scheme := by
        unfold srv.serviceF
        rw [ite_eq_right (by assumption), ite_eq_right (by assumption)]
        simp (config := { decide := true }) [h2, _root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn]
      subst e2
      try wp_auto
      iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
