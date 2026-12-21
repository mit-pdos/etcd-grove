/- The exact result of the learner limit check on a list of owned clones. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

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

/-- The number of learners among the members of a cluster. -/
def membership.learnerCount (ms : List apply.MemberM) : Nat :=
  (ms.filter (fun m => m.isLearner)).length

/-- `ValidateMaxLearnerConfig` accepts exactly when the existing learners plus
the optional new learner fit. The bound used for sorting members also leaves room
for the last increment of the signed counter. The input remains owned. -/
abbrev membership.ValidateMaxLearnerConfig.specVals : Prop :=
  ∀ (ml : w64) (sl : GoSlice) (l : List (Loc × apply.MemberM)) (scale : Bool),
  l.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      sl ↦* l.map Prod.fst ∗ ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.membership.ValidateMaxLearnerConfig))
      (Val #ml)) (Val #sl)) (Val #scale))
  {{ (err : GoInterface), RET #err; sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜err = GoInterface.nil ↔
        (membership.learnerCount (l.map Prod.snd) : Int) + (if scale then 1 else 0) ≤ sint.Z ml⌝ ∗
      (∀ _ : err ≠ GoInterface.nil,
        globalAddr go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrTooManyLearners ↦□ err) }}

end spec

end EtcdGrove
end Perennial
