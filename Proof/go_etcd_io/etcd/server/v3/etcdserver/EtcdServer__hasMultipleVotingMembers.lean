/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__hasMultipleVotingMembers.lean`.
Lean-first; #102 item 6 (2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__hasMultipleVotingMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__VotingMemberIDs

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

theorem EtcdServer.hasMultipleVotingMembers.wp_proof
    (hV : membership.RaftCluster.VotingMemberIDs.spec (GF := GF) (hG := hG)) :
    EtcdServer.hasMultipleVotingMembers.spec (GF := GF) (hG := hG) := by
  intro s cl
  wp_start as ⟨#Hcl, #Hrc⟩
  ihave #Pmb : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    itrivial
  · (try wp_auto)
    wp_apply (membership.RaftCluster.VotingMemberIDs.spec_static hV cl) $$ [] as %sl ⟨%ids, -⟩
    · iframe #
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
