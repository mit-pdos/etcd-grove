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

theorem clientv3.NewClientConfig.wp_proof (wp_newTLSConfig : newTLSConfig.spec (GF := GF) (hG := hG)) :
    clientv3.NewClientConfig.spec (GF := GF) (hG := hG) := by
  intro p lg dq dqs dqa cs au
  wp_start as ⟨Hp, Hs, Ha⟩
  wp_auto
  wp_apply wp_newTLSConfig cs.Secure' _ dqs $$ [$Hs] as Hs
  iunfold authConfigAt at Ha
  icases Ha with (%Ha | Ha)
  · obtain ⟨Hn, rfl⟩ := Ha
    rw [Hn]
    wp_auto
    iapply HΦ
    iframe
    unfold authConfigAt
    ileft; ipureintro; exact ⟨Hn, rfl⟩
  · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ha
    rw [decide_eq_false Hnn]
    wp_auto
    iapply HΦ
    iframe
    unfold authConfigAt
    iright; iexact Ha

end proof

end EtcdGrove
end Perennial
