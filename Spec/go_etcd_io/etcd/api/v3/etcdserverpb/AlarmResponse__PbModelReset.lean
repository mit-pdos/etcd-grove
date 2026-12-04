/-
`(*etcdserverpb.AlarmResponse).PbModelReset()` (#37 S4.3 batch I, `LeaseLeasesResponse`'s with `AlarmMember` elements; `proto.Reset`): `*m = AlarmResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev AlarmResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ alarmRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.AlarmResponse) }}

end spec

end EtcdGrove
end Perennial
