/-
`etcdserverpb.DeleteRangeRequest.String()`: the trust boundary (`api/etcdserverpb/rpc.pb.go`:
protobuf's reflective text format, `protoimpl.X.MessageStringOf(x)`). Lean-first (no Rocq counterpart); 2026-12-22, for
v3rpc's `logUnaryRequestStats`.

It reads a frozen request (`delRangeReqRoC`: its visible fields and bytes read-only, its hidden cells, which `ProtoReflect` and the
size pass write atomically, in protobuf's invariant), and returns some string.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `r.String()` of the delete request `r` (`EtcdPb.delRangeReqRoC`): some string. -/
abbrev DeleteRangeRequest.String.spec : Prop :=
  ∀ (r : Loc) (c : EtcdPb.DelRangeReqC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ EtcdPb.delRangeReqRoC r c }}
    (App (Val (r @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
