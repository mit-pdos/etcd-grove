/-
`etcdserverpb.AlarmMember.String()`: the trust boundary (`api/etcdserverpb/rpc.pb.go:4008`, trusted:
`protoimpl.X.MessageStringOf(x)`, protobuf's reflective text format). Lean-first (no Rocq counterpart);
d4-status-srv (2026-12-21, #101 items 4/10), for v3rpc's `maintenanceServer.Status`, which appends each alarm's
`String()` to its answer's `Errors` (`maintenance.go:301-303`).

It reads the frozen alarm member (`alarmMemRoC`, read-only; the message's internal state, which `ProtoReflect`
initializes with an atomic store, is not modelled, as for `RangeRequest.String`) and returns some string.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMember
public import Proof.go_etcd_io.etcd.cache.v3.Base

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

/-- `m.String()` of the frozen alarm member `m` (`alarmMemRoC`): some string. -/
abbrev AlarmMember.String.spec : Prop :=
  ∀ (m : Loc) (c : EtcdPb.AlarmMemC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      EtcdPb.alarmMemRoC m c }}
    (App (Val (m @!! go.GoType.PointerType etcdserverpb.AlarmMember.ty @!! go!"String"))
      (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
