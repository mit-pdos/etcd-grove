/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/versionHandlerReg.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerReg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.versionHandler.wp_proofReg : etcdhttp.versionHandler.specReg (GF := GF) (hG := hG) := by
  intro server fn
  wp_start as -
  wp_auto
  iapply HΦ
  ipureintro
  intro h
  cases h

end proof

end EtcdGrove
end Perennial
