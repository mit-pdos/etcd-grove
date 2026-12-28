/-
`etcdserverpb.InternalRaftStringer.String()` (`api/etcdserverpb/raft_internal_stringer.go:30`): the
stringer the server's warnings `txn.WarnOfExpensiveRequest` and `WarnOfFailedRequest` log a request
with. The trust boundary (protobuf's reflective text format). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `sp.String()` of the stringer `sp` of a non-nil request `p`, read-only, decoded: every exported
field it formats (`apply.internalRaftRequestFullIs`: its nested messages are dereferenced, each element and
oneof payload) and its unknown fields at every level, read-only and well-formed, its transaction nested within
the decoder's bound (`apply.irrUfIs`: prototext panics on malformed ones). It returns some string. -/
abbrev InternalRaftStringer.String.spec : Prop :=
  ∀ (sp p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      sp ↦□ etcdserverpb.InternalRaftStringer.mk p ∗ ⌜p ≠ null⌝ ∗
      ∃ rq : apply.IRRModel, apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
    (App (Val (sp @!! go.GoType.PointerType etcdserverpb.InternalRaftStringer.ty @!! go!"String"))
      (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
