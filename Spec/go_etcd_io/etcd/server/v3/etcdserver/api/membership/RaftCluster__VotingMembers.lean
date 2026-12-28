module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The voting members in map order. The returned snapshot sorts these values by ID. -/
def membership.voters (mem : GMap w64 apply.MemberM) : List apply.MemberM :=
  (mem.domList.map (fun k => (mem !! k).getD default)).filter (fun m => !m.isLearner)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The voter snapshot contains one clone of each non-learner, in ascending ID order.
The bound follows from the cluster lock's map size bound. -/
abbrev membership.RaftCluster.VotingMembers.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (mem : GMap w64 apply.MemberM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterG c RM ∗ membership.clusterMem c mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"VotingMembers")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜(l.map Prod.snd).Perm (membership.voters mem) ∧ l.length ≤ 2 ^ 62 ∧
        (l.map Prod.snd).Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)⌝ ∗
      membership.clusterMem c mem ∗ ∃ lid : w64, membership.rcLocalIDAddr c ↦□ lid }}

end spec

end EtcdGrove
end Perennial
