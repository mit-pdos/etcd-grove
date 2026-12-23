/-
`etcdserverpb.InternalRaftRequest.String()`: the trust boundary (`api/etcdserverpb/raft_internal.pb.go:144`: protobuf's reflective text format,
`protoimpl.X.MessageStringOf(x)`). Lean-first (no Rocq counterpart); as-warnof, 2026-12-23, for
`InternalRaftStringer.String`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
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

/-- `(*InternalRaftRequest).String()`: on a decoded request, every exported field read-only (`internalRaftRequestFullIs`) and every level's unknown fields read-only and
well-formed and its hidden `state` cell shared (`ProtoReflect` loads and stores it atomically), its transaction's
nesting within the decoder's bound (`irrUfIs`), it returns a string. -/
abbrev InternalRaftRequest.String.spec : Prop :=
  ∀ (p : Loc) (rq : apply.IRRModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
