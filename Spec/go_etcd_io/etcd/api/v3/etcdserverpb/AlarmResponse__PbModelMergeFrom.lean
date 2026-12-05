/-
`(*etcdserverpb.AlarmResponse).PbModelMergeFrom(src)` (#37 S4.3 batch I, `LeaseLeasesResponse`'s with `AlarmMember` elements): a frozen `src` (or nil) merged into a
`AlarmResponse` being decoded (`alarmRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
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
abbrev AlarmResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AlarmRespC) (src : Loc) (cs : AlarmRespC),
  {{ alarmRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ alarmRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); alarmRespDecSt l (if src = null then c else alarmRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
