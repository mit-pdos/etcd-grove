/-
Proof of `Spec/go_etcd_io/etcd/client/v3/channelKeyFromContext.lean`. Lean-first (no Rocq counterpart).
-/
module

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

theorem channelKeyFromContext.wp_proof : channelKeyFromContext.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start as #Hn
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold clientv3.noChanKey at Hn
  ihave #Hva := context.valueAt_of_ctxValue ctx clientv3.chanKeyAny (· = GoInterface.nil) $$ [Hctxp Hn]
  · iframe #
  iunfold context.valueAt at Hva
  wp_auto
  wp_bind (App (Val #(methods ctx.ty go!"Value" ctx.v)) (Val #clientv3.chanKeyAny))
  iapply Hva
  inext
  iintro %v %hv
  subst hv
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
