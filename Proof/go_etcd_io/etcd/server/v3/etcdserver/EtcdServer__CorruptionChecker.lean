/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__CorruptionChecker.lean`. Lean-first (no Rocq
counterpart; #99 boot2, 2026-12-19).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__CorruptionChecker

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.CorruptionChecker.wp_proof : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG) := by
  intro s cc
  wp_start as #Hcc
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
