/-
Proof of `Spec/go_etcd_io/etcd/client/v3/lessor__KeepAliveOnce.lean` (#90 E3, design `/shared/tmp/lease-keepalive.md`
§2 (b)). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__KeepAliveOnce
public import Spec.go_etcd_io.etcd.client.v3.lessor__keepAliveOnce
public import Spec.go_etcd_io.etcd.client.v3.isHaltErr
public import Spec.go_etcd_io.etcd.client.v3.ContextError

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 0 in
theorem lessor.KeepAliveOnce.wp_proof
    (wp_once : lessor.keepAliveOnce.spec (GF := GF) (hG := hG))
    (wp_isHaltErr : isHaltErr.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    lessor.KeepAliveOnce.spec (GF := GF) (hG := hG) := by
  intro l conn addr Up Spec Φr ctx cd id oτ0 oPg0
  wp_start as ⟨Hlt, #Hrem, #Hreg, #Hup, #HΦr, #Hctxok, #Hce, #Hctx, #Heof⟩
  ihave #Hrp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave ⟨%xnf, #Hnf⟩ := errLeaseNotFound_of_init $$ Hrp
  wp_auto
  ihave HI : iprop(∃ _u : Unit, "Hlt" ∷ levelTok 0) $$ [Hlt]
  · iexists (); simp only [named]; iexact Hlt
  wp_for HI
  wp_apply wp_once l conn addr Up Spec Φr ctx cd id oτ0 oPg0 $$ [Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iframe
  icases Hres with (⟨%Hc, %r, #Hr, HΦ1⟩ | ⟨%Hc, #Hse⟩)
  · obtain ⟨He, Hrn⟩ := Hc
    subst He
    ihave #Hr' := Hr
    iunfold keepAliveRespAt at Hr'
    icases Hr' with ⟨#Hid, #Httl⟩
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · ipureintro; exact Hrn
      iexists r
      iframe #
      iframe
      ipureintro
      right
      exact ⟨by unfold interface.mkOk; nofun, by word⟩
    · (try wp_auto)
      wp_for_post
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · ipureintro; exact Hrn
      iexists r
      iframe #
      iframe
      ipureintro
      left
      exact ⟨rfl, by word⟩
  · obtain ⟨Hne, Hce1⟩ := Hc
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      (try wp_auto)
      wp_apply wp_isHaltErr ctx cd (GoInterface.ok ei) $$ [] as %bh -
      · iframe #
      cases bh
      · (try wp_auto)
        wp_for_post
        try iframe
        iexists ()
        try iframe
      · (try wp_auto)
        ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
        wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [] as %err' ⟨%Herr', -⟩
        · iframe #; ipureintro; exact fun _ => Hce1
        (try wp_auto)
        wp_for_post
        iapply HΦ
        iframe Hlt
        iright
        ipureintro
        exact ⟨(Herr'.2 Hne).1, rfl⟩

end proof

end EtcdGrove
end Perennial
