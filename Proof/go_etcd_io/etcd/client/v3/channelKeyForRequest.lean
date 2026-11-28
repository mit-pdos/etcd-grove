/-
Proof of `Spec/go_etcd_io/etcd/client/v3/channelKeyForRequest.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.channelKeyForRequest
public import Spec.go_etcd_io.etcd.client.v3.ChannelKeyFromContext

@[expose] public section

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

theorem channelKeyForRequest.wp_proof
    (wp_CKFC : ChannelKeyFromContext.spec (GF := GF) (hG := hG)) :
    channelKeyForRequest.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start as #Hn
  wp_auto
  wp_apply wp_CKFC ctx $$ [$Hpkg $Hn]
  simp only [go_etcd_io.etcd.client.v3.defaultChannelKey]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
