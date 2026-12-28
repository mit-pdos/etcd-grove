module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__VotingMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__IsStarted
public import Spec.go_uber_org.zap.Defs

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Only the remaining voters count toward quorum after removing this ID.
If the ID was absent or a learner, the voting set stays unchanged. -/
def membership.readyToRemoveVotingMember (mem : GMap w64 apply.MemberM) (id : w64) : Prop :=
  let vs := (membership.voters mem).filter (fun m => m.id != id)
  vs.length / 2 + 1 ≤ (vs.filter membership.memberStarted).length

/-- The decision refers to the map observed by `Q` under the cluster mutex. -/
abbrev membership.RaftCluster.IsReadyToRemoveVotingMember.specAt
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (Q : GMap w64 apply.MemberM → IProp GF) (lg : Loc) (cid id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗ membership.observeMembers c RM Q ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToRemoveVotingMember")) (Val #id))
  {{ (b : Bool), RET #b; ∃ mem, Q mem ∗
      ⌜b = true ↔ membership.readyToRemoveVotingMember mem id⌝ }}

/- The apply thread can identify the snapshot with its own member map. -/
abbrev membership.RaftCluster.IsReadyToRemoveVotingMember.spec
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (mem : GMap w64 apply.MemberM) (lg : Loc) (cid id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗ membership.clusterMem c mem ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToRemoveVotingMember")) (Val #id))
  {{ (b : Bool), RET #b; membership.clusterMem c mem ∗
      ⌜b = true ↔ membership.readyToRemoveVotingMember mem id⌝ }}

/- A concurrent RPC needs only the persistent cluster and logging facts. -/
abbrev membership.RaftCluster.IsReadyToRemoveVotingMember.specRead
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (lg : Loc) (cid id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToRemoveVotingMember")) (Val #id))
  {{ (b : Bool), RET #b; ∃ mem, ⌜b = true ↔ membership.readyToRemoveVotingMember mem id⌝ }}

theorem membership.RaftCluster.IsReadyToRemoveVotingMember.specAt.toOwned {lock : membership.VoterLock GF}
    (h : membership.RaftCluster.IsReadyToRemoveVotingMember.specAt (GF := GF) (hG := hG) lock) :
    membership.RaftCluster.IsReadyToRemoveVotingMember.spec (GF := GF) (hG := hG) lock := by
  intro c RM mem lg cid id
  iintro %Φ ⟨Hp, Hrc, Hcm, Hlg, Hlog, Hcid⟩ HΦ
  iapply (h c RM (fun m => iprop(⌜m = mem⌝ ∗ membership.clusterMem c mem)) lg cid id) $$ [Hp Hrc Hcm Hlg Hlog Hcid]
  · iframe Hp Hrc Hlg Hlog Hcid
    iapply membership.observeMembers_owned $$ Hcm
  inext
  iintro %b ⟨%snapshot, ⟨%Heq, Hcm⟩, Hres⟩
  subst snapshot
  iapply HΦ
  iframe Hcm
  iexact Hres

theorem membership.RaftCluster.IsReadyToRemoveVotingMember.specAt.toRead {lock : membership.VoterLock GF}
    (h : membership.RaftCluster.IsReadyToRemoveVotingMember.specAt (GF := GF) (hG := hG) lock) :
    membership.RaftCluster.IsReadyToRemoveVotingMember.specRead (GF := GF) (hG := hG) lock := by
  intro c RM lg cid id
  iintro %Φ ⟨Hp, Hrc, Hlg, Hlog, Hcid⟩ HΦ
  iapply (h c RM (fun _ => iprop(True)) lg cid id) $$ [Hp Hrc Hlg Hlog Hcid]
  · iframe Hp Hrc Hlg Hlog Hcid
    iapply membership.observeMembers_read
  inext
  iintro %b ⟨%snapshot, -, Hres⟩
  iapply HΦ
  iexists snapshot
  iexact Hres

end spec

end EtcdGrove
end Perennial
