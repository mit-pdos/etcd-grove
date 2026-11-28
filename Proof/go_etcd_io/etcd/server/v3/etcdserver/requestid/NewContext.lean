/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/requestid/NewContext.lean` (etcd#21401, pr-nocrash
follow-up 3). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.requestid.NewContext
public import Spec.context.WithValueReqId

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.requestid.Assumptions]

theorem requestid.NewContext.wp_proof
    (wp_WV : context.WithValueReqId.spec (GF := GF) (hG := hG)) :
    requestid.NewContext.spec (GF := GF) (hG := hG) := by
  intro ctx x
  wp_start
  wp_auto
  wp_apply wp_WV as %c ⟨%c', %vs, %Hc, #Hch⟩
  iapply HΦ
  iexists c', vs
  iframe Hch
  ipureintro; exact Hc

end proof

end EtcdGrove
end Perennial
