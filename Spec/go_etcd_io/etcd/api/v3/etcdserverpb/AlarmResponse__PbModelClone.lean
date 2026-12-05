/-
`(*etcdserverpb.AlarmResponse).PbModelClone()` (#37 S4.3 batch I, `LeaseLeasesResponse`'s with `AlarmMember` elements; `proto.Clone`): a frozen receiver merged into a new
`AlarmResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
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
abbrev AlarmResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AlarmRespC),
  {{ (⌜l = null⌝ ∨ alarmRespRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #l'⌝ ∗
        alarmRespOwnC l' c }}

end spec

end EtcdGrove
end Perennial
