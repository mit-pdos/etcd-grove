/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/raftNode__TransferLeadership.lean`: the promoted
method loads the wrapper's `Node` and calls its `TransferLeadership` (`srvLeadCheckOk`'s clause).
Lean-first (no Rocq counterpart); #101 item 10 (2026-12-21).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__TransferLeadership

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem raftNode.TransferLeadership.wp_proof :
    raftNode.TransferLeadership.spec (GF := GF) (hG := hG) := by
  intro s ctx cd lead tr
  wp_start as ⟨#Hlc, #Hctx⟩
  iunfold srvLeadCheckOk at Hlc
  icases Hlc with ⟨-, ⟨%n, %ni, #Hn, %Hni, -, #HTL⟩, -⟩
  subst Hni
  rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"TransferLeadership")]
  wp_pures
  (try wp_auto)
  wp_apply HTL $$ %ctx %cd %lead %tr []
  · iframe Hctx
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
