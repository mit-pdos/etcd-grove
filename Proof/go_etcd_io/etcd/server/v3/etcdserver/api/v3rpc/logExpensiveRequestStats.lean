/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logExpensiveRequestStats
public import Spec.go_uber_org.zap.Time
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Logger__Warn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.logExpensiveRequestStats.wp_proof
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Time : zap.Time.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Int64 : zap.Int64.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG)) :
    v3rpc.logExpensiveRequestStats.spec (GF := GF) (hG := hG) := by
  intro lg start d remote method reqCount reqSize respCount respSize content
  wp_start as #Hlg
  wp_auto
  wp_apply wp_Time as %f1 -
  wp_apply wp_Duration as %f2 -
  wp_apply wp_String as %f3 -
  wp_apply wp_String as %f4 -
  wp_apply wp_Int64 as %f5 -
  wp_apply wp_Int as %f6 -
  wp_apply wp_Int64 as %f7 -
  wp_apply wp_Int as %f8 -
  wp_apply wp_String as %f9 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl -
  wp_auto
  wp_apply wp_Warn $$ [$Hlg]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
