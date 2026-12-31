/- Updating a member's peer URLs, including the replay and missing-member paths
of cluster.go:535–578. The caller can still read the incoming slice for UpdatePeer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberPeer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterUrls

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Backend save preserves the alias between the member and the update request. -/
def membership.beSavePeerOk (bi : GoInterfaceOk) (m : Loc) (pu : GoSlice) (mm : apply.MemberM) (Ps Qs : IProp GF) :
    IProp GF :=
  iprop(□ ({{ Ps ∗ membership.memberAtPeer m pu 1 mm }}
    (App (Val #(methods bi.ty go!"MustSaveMemberToBackend" bi.v)) (Val #m))
    {{ RET #(); Qs ∗ membership.memberAtPeer m pu 1 mm }}))

instance membership.beSavePeerOk_persistent (bi : GoInterfaceOk) (m : Loc) (pu : GoSlice) (mm : apply.MemberM)
    (Ps Qs : IProp GF) : Persistent (membership.beSavePeerOk (GF := GF) bi m pu mm Ps Qs) := by
  unfold membership.beSavePeerOk; infer_instance

def apply.MemberM.withPeers (mm : apply.MemberM) (pu : GoSlice) (urls : List GoString) :
    apply.MemberM :=
  { mm with peerURLs := urls, peerNil := decide (pu = slice.nil) }

/-- Only replace an existing member. The learner flag comes from the old record. -/
def membership.updatePeers (mem : GMap w64 apply.MemberM) (id : w64) (pu : GoSlice)
    (urls : List GoString) : GMap w64 apply.MemberM :=
  match mem !! id with
  | none => mem
  | some mm => GMap.insert id (mm.withPeers pu urls) mem

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Under the lock, update an existing member even on replay. Save it only for a
fresh V3 apply. Return a loan of the request slice for the transport call. -/
abbrev membership.RaftCluster.UpdateRaftAttributes.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (allow : w64 → List GoString → Prop)
    (mem : GMap w64 apply.MemberM) (id : w64)
    (attr : go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftAttributes)
    (urls : List GoString) (v3 : Bool) (lg : Loc) (cid : w64) (dqb : DFrac)
    (bi : GoInterfaceOk) (Ps Qs : IProp GF),
  let pu := attr.PeerURLs'
  let mem' := membership.updatePeers mem id pu urls
  ((mem !! id).isSome → allow id urls) →
  (∀ lid ms rm, RM lid ms mem rm ⊢ RM lid ms mem' rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterAllowed c RM allow ∗ membership.clusterMem c mem ∗ pu ↦* urls ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗ membership.rcCidAddr c ↦□ cid ∗
      membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
      (if v3 && (mem !! id).isSome then iprop((∀ m : Loc, membership.beSavePeerOk bi m pu
        ((mem !! id).getD default |>.withPeers pu urls) Ps Qs) ∗ Ps) else iprop(True)) }}
    (App (App (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"UpdateRaftAttributes")) (Val #id)) (Val #attr)) (Val #v3))
  {{ RET #(); membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
      pu ↦*{DFrac.own (1 : Qp).half} urls ∗
      (pu ↦*{DFrac.own (1 : Qp).half} urls -∗ membership.clusterMem c mem') ∗
      (if v3 && (mem !! id).isSome then Qs else iprop(True)) }}

end spec

end EtcdGrove
end Perennial
