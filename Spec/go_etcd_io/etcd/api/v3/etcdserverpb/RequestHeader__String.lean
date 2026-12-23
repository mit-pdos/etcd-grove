/-
`etcdserverpb.RequestHeader.String()`: the trust boundary (`api/etcdserverpb/raft_internal.pb.go:45`: protobuf's reflective text format,
`protoimpl.X.MessageStringOf(x)`). Lean-first (no Rocq counterpart); as-warnof, 2026-12-23, for
`InternalRaftStringer.String`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrUf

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

/-- `(*RequestHeader).String()`: on a nil header (it returns `"<nil>"`), or one whose fields are read-only and whose unknown fields are read-only and
well-formed (prototext panics on malformed ones), its hidden `state` cell shared (`pbLvRo`: `ProtoReflect` loads
and stores it atomically), it returns a string. -/
abbrev RequestHeader.String.spec : Prop :=
  ∀ (h : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (⌜h = null⌝ ∨ ∃ c : EtcdPb.ReqHeaderC, EtcdPb.reqHeaderCells h c ∗
        EtcdPb.pbLvRo etcdserverpb.RequestHeader h c.uf ∗ ⌜ufWire EtcdPb.reqHeaderSchema c.uf⌝) }}
    (App (Val (h @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
