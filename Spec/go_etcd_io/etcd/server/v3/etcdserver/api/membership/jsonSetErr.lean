/-
`jsonSetErr(e)` (jsongen's error recorder, membership's `json_model_gen.go`): `*e` set to an error if it
was nil, else kept; either way `membership.errOwn e true` (an error recorded).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.membership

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- See the file header. -/
abbrev membership.jsonSetErr.spec : Prop :=
  ∀ (e : Loc) (set : Bool),
  {{ (membership.errOwn e set : IProp GF) }}
    (App (Val (@! membership.jsonSetErr)) (Val #e))
  {{ RET #(); membership.errOwn e true }}

end spec

end EtcdGrove
end Perennial
