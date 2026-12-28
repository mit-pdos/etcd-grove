/-
**The cluster's peer URLs answer `/version`** (#102 item 11, 2026-12-22): `verPeersOk`, which `getMembersVersions` takes,
from what the server's request path holds of its cluster's peer URLs (`srvPeerUrlsOk`: each is served by the raft network,
whose protocol's `/version` answers are a member's, `raftProto_resp_version`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerUrls
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.VersionPeers

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section net
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The raft protocol's `/version` answers are a member's. -/
theorem verProtoAns_raftProto (Rh : RaftHttp GF) : verProtoAns (raftProto Rh) := by
  intro a γk st w
  exact raftProto_resp_version Rh _ γk st w rfl rfl

/-- **The cluster at its members' peer URLs, each answering `/version`**, from the request path's. -/
theorem verPeersOk_of_srvPeerUrls (γ : SrvRaft) (cl : Loc) :
    srvPeerUrlsOk (GF := GF) γ cl ⊢ ∃ U, membership.isRaftClusterU cl U ∗ verPeersOk U := by
  iunfold srvPeerUrlsOk
  iunfold srvClusterDir
  iintro ⟨%γn, ⟨%U, #Hc, %HU⟩, #Hp, %Hok⟩
  iexists U
  iframe Hc
  iunfold verPeersOk
  iintro !> %k %us %u %hu
  obtain ⟨hU, hmem⟩ := hu
  rw [HU k us hU] at hmem
  obtain ⟨hpre, hhp⟩ := Hok.1.2.2 k u hmem
  have hs : u = go!"http://" ++ u.drop 7 := by
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hpre
    rw [← ht]; simp
  iunfold verPeerOk
  iexists u.drop 7, raftProto (netRh γn)
  isplitr
  · ipureintro; exact ⟨hs, hhp, verProtoAns_raftProto _⟩
  iunfold peerAddrsOk at Hp
  have hm : go!"http://" ++ u.drop 7 ∈ γn.dir k := by rw [← hs]; exact hmem
  iapply Hp $$ %k %(u.drop 7) %hm

end net

end EtcdGrove
end Perennial
