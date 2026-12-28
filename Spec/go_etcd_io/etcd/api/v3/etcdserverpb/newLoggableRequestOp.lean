/-
`newLoggableRequestOp(op)` (`raft_internal_stringer.go`): the redacting stringer of an operation.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Redact

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev newLoggableRequestOp.spec : Prop :=
  ∀ (op : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb }}
    (App (Val (@! etcdserverpb.newLoggableRequestOp)) (Val #op))
  {{ (p : Loc), RET #p; p ↦□ etcdserverpb.requestOpStringer.mk op }}

end spec

end EtcdGrove
end Perennial
