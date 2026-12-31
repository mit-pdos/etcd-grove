/-
`etcdserverpb.DeleteRangeRequest.String()` (`api/etcdserverpb/rpc.pb.go`: `protoimpl.X.MessageStringOf(x)`), as
`RangeRequest__String.lean`; `v3rpc.logUnaryRequestStats` logs it.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest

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

/-- `r.String()` of a frozen `*DeleteRangeRequest`, its unknown fields well-formed (`delRangeReqRoC`): some string. -/
abbrev DeleteRangeRequest.String.spec : Prop :=
  ∀ (r : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (∃ rc : EtcdPb.DelRangeReqC, EtcdPb.delRangeReqRoC r rc) }}
    (App (Val (r @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
