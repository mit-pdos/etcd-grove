module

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

/-- A member has started when it has advertised a nonempty name. -/
def membership.memberStarted (v : apply.MemberM) : Bool :=
  decide (v.name ≠ [])

/-- Return the start flag without consuming the member. -/
abbrev membership.Member.IsStarted.spec : Prop :=
  ∀ (m : Loc) (v : apply.MemberM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.memberOwnV m v }}
    (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty @!! go!"IsStarted")) (Val #()))
  {{ (b : Bool), RET #b; membership.memberOwnV m v ∗ ⌜b = membership.memberStarted v⌝ }}

end spec

end EtcdGrove
end Perennial
