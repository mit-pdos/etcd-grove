/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ChannelKeyFromContext.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ChannelKeyFromContext
public import Spec.go_etcd_io.etcd.client.v3.channelKeyFromContext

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

theorem ChannelKeyFromContext.wp_proof
    (wp_ckfc : channelKeyFromContext.spec (GF := GF) (hG := hG)) :
    ChannelKeyFromContext.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start as #Hn
  wp_auto
  wp_apply wp_ckfc ctx $$ [$Hpkg $Hn]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
