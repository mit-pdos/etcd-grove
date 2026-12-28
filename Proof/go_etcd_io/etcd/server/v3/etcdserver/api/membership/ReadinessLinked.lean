/- The membership checks as library results, using the snapshot taken inside VotingMembers.
The At variants admit a caller-defined observation at the lock. The Read variants
require only persistent facts. The unsuffixed versions return the apply thread’s share.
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

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem Member.wp_IsStarted : Member.IsStarted.spec (GF := GF) (hG := hG) :=
  Member.IsStarted.wp_proof

theorem RaftCluster.wp_VotingMembersAt : RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) :=
  RaftCluster.VotingMembers.wp_proofAt Member.Clone.wp_proofVals sort.«Sort».wp_proof
    MembersByID.Len.wp_proof MembersByID.Less.wp_proofVals MembersByID.Swap.wp_proof

private theorem wp_warn : zap.Logger.Warn.spec (GF := GF) (hG := hG) :=
  zap.Logger.Warn.wp_proof zap.Logger.check.wp_proof
    (zapcore.CheckedEntry.Write.wp_proof zap.internal.pool.Pool.Put.wp_proof)

private theorem wp_debug : zap.Logger.Debug.spec (GF := GF) (hG := hG) :=
  zap.Logger.Debug.wp_proof zap.Logger.check.wp_proof
    (zapcore.CheckedEntry.Write.wp_proof zap.internal.pool.Pool.Put.wp_proof)

theorem RaftCluster.wp_IsReadyToAddVotingMemberAt :
    RaftCluster.IsReadyToAddVotingMember.specAt (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToAddVotingMember.wp_proofAt RaftCluster.wp_VotingMembersAt Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_debug wp_warn

theorem RaftCluster.wp_IsReadyToPromoteMemberAt :
    RaftCluster.IsReadyToPromoteMember.specAt (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToPromoteMember.wp_proofAt RaftCluster.wp_VotingMembersAt Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_warn

theorem RaftCluster.wp_IsReadyToRemoveVotingMemberAt :
    RaftCluster.IsReadyToRemoveVotingMember.specAt (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToRemoveVotingMember.wp_proofAt RaftCluster.wp_VotingMembersAt Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_warn

theorem RaftCluster.wp_VotingMembers :
    RaftCluster.VotingMembers.spec (GF := GF) (hG := hG) :=
  RaftCluster.VotingMembers.specAt.toOwned RaftCluster.wp_VotingMembersAt

theorem RaftCluster.wp_VotingMembersRead :
    RaftCluster.VotingMembers.specRead (GF := GF) (hG := hG) :=
  RaftCluster.VotingMembers.specAt.toRead RaftCluster.wp_VotingMembersAt

theorem RaftCluster.wp_IsReadyToAddVotingMember :
    RaftCluster.IsReadyToAddVotingMember.spec (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToAddVotingMember.specAt.toOwned RaftCluster.wp_IsReadyToAddVotingMemberAt

theorem RaftCluster.wp_IsReadyToAddVotingMemberRead :
    RaftCluster.IsReadyToAddVotingMember.specRead (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToAddVotingMember.specAt.toRead RaftCluster.wp_IsReadyToAddVotingMemberAt

theorem RaftCluster.wp_IsReadyToRemoveVotingMember :
    RaftCluster.IsReadyToRemoveVotingMember.spec (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToRemoveVotingMember.specAt.toOwned RaftCluster.wp_IsReadyToRemoveVotingMemberAt

theorem RaftCluster.wp_IsReadyToRemoveVotingMemberRead :
    RaftCluster.IsReadyToRemoveVotingMember.specRead (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToRemoveVotingMember.specAt.toRead RaftCluster.wp_IsReadyToRemoveVotingMemberAt

theorem RaftCluster.wp_IsReadyToPromoteMember :
    RaftCluster.IsReadyToPromoteMember.spec (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToPromoteMember.specAt.toOwned RaftCluster.wp_IsReadyToPromoteMemberAt

theorem RaftCluster.wp_IsReadyToPromoteMemberRead :
    RaftCluster.IsReadyToPromoteMember.specRead (GF := GF) (hG := hG) :=
  RaftCluster.IsReadyToPromoteMember.specAt.toRead RaftCluster.wp_IsReadyToPromoteMemberAt

/- The same snapshot and quorum proofs at a per-member URL policy, including
one that permits a member to change endpoints. -/
section allowed
variable (allow : w64 → List GoString → Prop)

theorem RaftCluster.wp_VotingMembersAtAllowed :
    RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.VotingMembers.wp_proofAtFor (allowedLock allow)
    (fun _ _ => by iintro H; iexists allow; iexact H)
    Member.Clone.wp_proofVals sort.«Sort».wp_proof MembersByID.Len.wp_proof
    MembersByID.Less.wp_proofVals MembersByID.Swap.wp_proof

theorem RaftCluster.wp_IsReadyToAddVotingMemberAtAllowed :
    RaftCluster.IsReadyToAddVotingMember.specAt (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToAddVotingMember.wp_proofAt (RaftCluster.wp_VotingMembersAtAllowed allow) Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_debug wp_warn

theorem RaftCluster.wp_IsReadyToPromoteMemberAtAllowed :
    RaftCluster.IsReadyToPromoteMember.specAt (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToPromoteMember.wp_proofAt (RaftCluster.wp_VotingMembersAtAllowed allow) Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_warn

theorem RaftCluster.wp_IsReadyToRemoveVotingMemberAtAllowed :
    RaftCluster.IsReadyToRemoveVotingMember.specAt (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToRemoveVotingMember.wp_proofAt (RaftCluster.wp_VotingMembersAtAllowed allow) Member.wp_IsStarted
    zap.Int'.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof)
    zap.String.wp_proof wp_warn

theorem RaftCluster.wp_VotingMembersAllowed :
    RaftCluster.VotingMembers.spec (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.VotingMembers.specAt.toOwned (RaftCluster.wp_VotingMembersAtAllowed allow)

theorem RaftCluster.wp_VotingMembersReadAllowed :
    RaftCluster.VotingMembers.specRead (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.VotingMembers.specAt.toRead (RaftCluster.wp_VotingMembersAtAllowed allow)

theorem RaftCluster.wp_IsReadyToAddVotingMemberAllowed :
    RaftCluster.IsReadyToAddVotingMember.spec (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToAddVotingMember.specAt.toOwned (RaftCluster.wp_IsReadyToAddVotingMemberAtAllowed allow)

theorem RaftCluster.wp_IsReadyToAddVotingMemberReadAllowed :
    RaftCluster.IsReadyToAddVotingMember.specRead (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToAddVotingMember.specAt.toRead (RaftCluster.wp_IsReadyToAddVotingMemberAtAllowed allow)

theorem RaftCluster.wp_IsReadyToRemoveVotingMemberAllowed :
    RaftCluster.IsReadyToRemoveVotingMember.spec (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToRemoveVotingMember.specAt.toOwned (RaftCluster.wp_IsReadyToRemoveVotingMemberAtAllowed allow)

theorem RaftCluster.wp_IsReadyToRemoveVotingMemberReadAllowed :
    RaftCluster.IsReadyToRemoveVotingMember.specRead (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToRemoveVotingMember.specAt.toRead (RaftCluster.wp_IsReadyToRemoveVotingMemberAtAllowed allow)

theorem RaftCluster.wp_IsReadyToPromoteMemberAllowed :
    RaftCluster.IsReadyToPromoteMember.spec (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToPromoteMember.specAt.toOwned (RaftCluster.wp_IsReadyToPromoteMemberAtAllowed allow)

theorem RaftCluster.wp_IsReadyToPromoteMemberReadAllowed :
    RaftCluster.IsReadyToPromoteMember.specRead (GF := GF) (hG := hG) (allowedLock allow) :=
  RaftCluster.IsReadyToPromoteMember.specAt.toRead (RaftCluster.wp_IsReadyToPromoteMemberAtAllowed allow)

end allowed

#print axioms Member.wp_IsStarted
#print axioms RaftCluster.wp_VotingMembers
#print axioms RaftCluster.wp_IsReadyToAddVotingMember
#print axioms RaftCluster.wp_IsReadyToPromoteMember
#print axioms RaftCluster.wp_IsReadyToRemoveVotingMember

#print axioms RaftCluster.wp_VotingMembersAt
#print axioms RaftCluster.wp_IsReadyToAddVotingMemberAt
#print axioms RaftCluster.wp_IsReadyToRemoveVotingMemberAt
#print axioms RaftCluster.wp_IsReadyToPromoteMemberAt

#print axioms RaftCluster.wp_VotingMembersRead
#print axioms RaftCluster.wp_IsReadyToAddVotingMemberRead
#print axioms RaftCluster.wp_IsReadyToRemoveVotingMemberRead
#print axioms RaftCluster.wp_IsReadyToPromoteMemberRead

end Perennial.EtcdGrove.membership
