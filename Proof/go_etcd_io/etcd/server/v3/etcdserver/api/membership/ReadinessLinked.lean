/- The membership checks as library results, over the snapshot supplied by the apply thread.
No deployment or reconfiguration RPC is needed to link these methods. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__IsStarted
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__Len
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__LessVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID__Swap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__VotingMembers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IsReadyToAddVotingMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IsReadyToPromoteMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IsReadyToRemoveVotingMember
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.go_uber_org.zap.Logger__Debug
public import Proof.go_uber_org.zap.Logger__Warn
public import Proof.go_uber_org.zap.Logger__check
public import Proof.go_uber_org.zap.zapcore.CheckedEntry__Write
public import Proof.go_uber_org.zap.internal.pool.Pool__Put
public import Proof.go_uber_org.zap.Int
public import Proof.go_uber_org.zap.String
public import Proof.sort.Sort
public import Proof.strconv.FormatUint

@[expose] public section

namespace Perennial.EtcdGrove.membership

open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem Member.wp_IsStarted : Member.IsStarted.spec (GF := GF) (hG := hG) :=
  Member.IsStarted.wp_proof

theorem RaftCluster.wp_VotingMembers : RaftCluster.VotingMembers.spec (GF := GF) (hG := hG) :=
  RaftCluster.VotingMembers.wp_proof Member.Clone.wp_proofVals sort.«Sort».wp_proof
    MembersByID.Len.wp_proof MembersByID.Less.wp_proofVals MembersByID.Swap.wp_proof

private theorem wp_warn : zap.Logger.Warn.spec (GF := GF) (hG := hG) :=
  zap.Logger.Warn.wp_proof zap.Logger.check.wp_proof
    (zapcore.CheckedEntry.Write.wp_proof zap.internal.pool.Pool.Put.wp_proof)

private theorem wp_debug : zap.Logger.Debug.spec (GF := GF) (hG := hG) :=
  zap.Logger.Debug.wp_proof zap.Logger.check.wp_proof
    (zapcore.CheckedEntry.Write.wp_proof zap.internal.pool.Pool.Put.wp_proof)

theorem RaftCluster.wp_IsReadyToAddVotingMember :
    RaftCluster.IsReadyToAddVotingMember.spec (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToAddVotingMember.wp_proof RaftCluster.wp_VotingMembers Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_debug wp_warn

theorem RaftCluster.wp_IsReadyToPromoteMember :
    RaftCluster.IsReadyToPromoteMember.spec (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToPromoteMember.wp_proof RaftCluster.wp_VotingMembers Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_warn

theorem RaftCluster.wp_IsReadyToRemoveVotingMember :
    RaftCluster.IsReadyToRemoveVotingMember.spec (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToRemoveVotingMember.wp_proof RaftCluster.wp_VotingMembers Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_warn

#print axioms Member.wp_IsStarted
#print axioms RaftCluster.wp_VotingMembers
#print axioms RaftCluster.wp_IsReadyToAddVotingMember
#print axioms RaftCluster.wp_IsReadyToPromoteMember
#print axioms RaftCluster.wp_IsReadyToRemoveVotingMember

end Perennial.EtcdGrove.membership
