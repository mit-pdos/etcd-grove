/- Proof of `Spec/go_etcd_io/etcd/client/v3/NewClientConfig.lean` (#102 item 3, 2026-12-28). Lean-first. -/
module

public import Spec.go_etcd_io.etcd.client.v3.NewClientConfig
public import Spec.go_etcd_io.etcd.client.v3.newTLSConfig

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

private theorem cfgPt_of_eq (l : Loc) (v w : go_etcd_io.etcd.client.v3.Config) (h : v = w) :
    l ↦ v ⊢ (l ↦ w : IProp GF) := by rw [h]

theorem clientv3.NewClientConfig.wp_proof (wp_newTLSConfig : newTLSConfig.spec (GF := GF) (hG := hG)) :
    clientv3.NewClientConfig.spec (GF := GF) (hG := hG) := by
  intro p lg dq dqs dqa cs au
  wp_start as ⟨Hp, Hs, Ha⟩
  ihave %HnnP := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamedSuffix Hp "P"
  wp_auto
  wp_apply wp_newTLSConfig cs.Secure' _ dqs $$ [$Hs] as Hs
  iunfold authConfigAt at Ha
  icases Ha with (%Ha | Ha)
  · obtain ⟨Hn, rfl⟩ := Ha
    rw [Hn]
    wp_auto
    iapply HΦ
    iframe Hs
    isplitl [«$r0»]
    · iapply cfgPt_of_eq _ _ _ ?_ $$ «$r0»
      rfl
    isplitl [EndpointsP RequestTimeoutP DialTimeoutP KeepAliveTimeP KeepAliveTimeoutP MaxCallSendMsgSizeP MaxCallRecvMsgSizeP SecureP AuthP]
    · iapply typedPointsto_combine _ _ _ HnnP
      simp only [TypedPointsto.typedPointstoDef, Hn]
      iframe
    unfold authConfigAt
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ha
    iStructNamedSuffix Ha "A"
    rw [decide_eq_false Hnn]
    wp_auto
    iapply HΦ
    iframe Hs
    isplitl [«$r0»]
    · iapply cfgPt_of_eq _ _ _ ?_ $$ «$r0»
      rfl
    isplitl [EndpointsP RequestTimeoutP DialTimeoutP KeepAliveTimeP KeepAliveTimeoutP MaxCallSendMsgSizeP MaxCallRecvMsgSizeP SecureP AuthP]
    · iapply typedPointsto_combine _ _ _ HnnP
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    unfold authConfigAt
    iright
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end proof

end EtcdGrove
end Perennial
