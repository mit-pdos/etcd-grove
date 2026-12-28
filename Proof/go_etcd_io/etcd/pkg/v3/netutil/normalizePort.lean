/- Proof of `Spec/go_etcd_io/etcd/pkg/v3/netutil/normalizePort.lean`. -/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.normalizePort

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

theorem netutil.normalizePort.wp_proof : netutil.normalizePort.spec (GF := GF) (hG := hG) := by
  intro port hp
  wp_start as -
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
