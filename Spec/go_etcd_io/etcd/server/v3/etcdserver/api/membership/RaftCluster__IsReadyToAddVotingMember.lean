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

/-- Admit a new voter if the started voters already form the enlarged quorum.
The one started voter of a singleton cluster also suffices, for recovery. -/
def membership.readyToAddVotingMember (mem : GMap w64 apply.MemberM) : Prop :=
  let vs := membership.voters mem
  (vs.length = 1 ∧ (vs.filter membership.memberStarted).length = 1) ∨
  (vs.length + 1) / 2 + 1 ≤ (vs.filter membership.memberStarted).length

/-- The decision refers to the map observed by `Q` under the cluster mutex. -/
abbrev membership.RaftCluster.IsReadyToAddVotingMember.specAt
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (Q : GMap w64 apply.MemberM → IProp GF) (lg : Loc) (cid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗ membership.observeMembers c RM Q ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToAddVotingMember")) (Val #()))
  {{ (b : Bool), RET #b; ∃ mem, Q mem ∗
      ⌜b = true ↔ membership.readyToAddVotingMember mem⌝ }}

/- The apply thread can identify the snapshot with its own member map. -/
abbrev membership.RaftCluster.IsReadyToAddVotingMember.spec
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (mem : GMap w64 apply.MemberM) (lg : Loc) (cid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗ membership.clusterMem c mem ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToAddVotingMember")) (Val #()))
  {{ (b : Bool), RET #b; membership.clusterMem c mem ∗
      ⌜b = true ↔ membership.readyToAddVotingMember mem⌝ }}

/- A concurrent RPC needs only the persistent cluster and logging facts. -/
abbrev membership.RaftCluster.IsReadyToAddVotingMember.specRead
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (lg : Loc) (cid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToAddVotingMember")) (Val #()))
  {{ (b : Bool), RET #b; ∃ mem, ⌜b = true ↔ membership.readyToAddVotingMember mem⌝ }}

theorem membership.RaftCluster.IsReadyToAddVotingMember.specAt.toOwned {lock : membership.VoterLock GF}
    (h : membership.RaftCluster.IsReadyToAddVotingMember.specAt (GF := GF) (hG := hG) lock) :
    membership.RaftCluster.IsReadyToAddVotingMember.spec (GF := GF) (hG := hG) lock := by
  intro c RM mem lg cid
  iintro %Φ ⟨Hp, Hrc, Hcm, Hlg, Hlog, Hcid⟩ HΦ
  iapply (h c RM (fun m => iprop(⌜m = mem⌝ ∗ membership.clusterMem c mem)) lg cid) $$ [Hp Hrc Hcm Hlg Hlog Hcid]
  · iframe Hp Hrc Hlg Hlog Hcid
    iapply membership.observeMembers_owned $$ Hcm
  inext
  iintro %b ⟨%snapshot, ⟨%Heq, Hcm⟩, Hres⟩
  subst snapshot
  iapply HΦ
  iframe Hcm
  iexact Hres

theorem membership.RaftCluster.IsReadyToAddVotingMember.specAt.toRead {lock : membership.VoterLock GF}
    (h : membership.RaftCluster.IsReadyToAddVotingMember.specAt (GF := GF) (hG := hG) lock) :
    membership.RaftCluster.IsReadyToAddVotingMember.specRead (GF := GF) (hG := hG) lock := by
  intro c RM lg cid
  iintro %Φ ⟨Hp, Hrc, Hlg, Hlog, Hcid⟩ HΦ
  iapply (h c RM (fun _ => iprop(True)) lg cid) $$ [Hp Hrc Hlg Hlog Hcid]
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
