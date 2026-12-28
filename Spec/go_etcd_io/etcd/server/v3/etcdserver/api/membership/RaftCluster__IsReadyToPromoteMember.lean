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

/-- Count the proposed voter as started. This test does not inspect the given
ID or check whether it names a learner. -/
abbrev membership.RaftCluster.IsReadyToPromoteMember.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (mem : GMap w64 apply.MemberM) (lg : Loc) (cid id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterG c RM ∗ membership.clusterMem c mem ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗
      membership.rcCidAddr c ↦□ cid }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsReadyToPromoteMember")) (Val #id))
  {{ (b : Bool), RET #b; membership.clusterMem c mem ∗
      ⌜let vs := membership.voters mem
       b = true ↔
        (vs.length + 1) / 2 + 1 ≤ (vs.filter membership.memberStarted).length + 1⌝ }}

end spec

end EtcdGrove
end Perennial
