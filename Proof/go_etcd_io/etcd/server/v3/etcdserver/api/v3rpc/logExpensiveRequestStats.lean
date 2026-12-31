/-
Proof of the spec of the same name, over zap's.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logExpensiveRequestStats
public import Spec.go_uber_org.zap.Time
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Logger__Warn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.logExpensiveRequestStats.wp_proof
    (hTime : zap.Time.spec (GF := GF) (hG := hG)) (hDur : zap.Duration.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG)) (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG)) (hLog : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    v3rpc.logExpensiveRequestStats.spec (GF := GF) (hG := hG) := by
  intro lg start dur remote rty qc qs rc rs content
  wp_start as #Hlg
  wp_auto
  wp_apply hTime as %f0 -
  wp_apply hDur as %f1 -
  wp_apply hStr as %f2 -
  wp_apply hStr as %f3 -
  wp_apply hI64 as %f4 -
  wp_apply hInt as %f5 -
  wp_apply hI64 as %f6 -
  wp_apply hInt as %f7 -
  wp_apply hStr as %f8 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl -
  wp_auto
  wp_apply hLog $$ [$Hlg]
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
