/-
`(*etcdserverpb.AlarmRequest).PbModelClone()` (#37 S4.3, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`alarmReqRoC`) merged into a new `AlarmRequest{}`, which then holds exactly its content, owned
(`alarmReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequest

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
abbrev AlarmRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AlarmReqC),
  {{ (⌜l = null⌝ ∨ alarmReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmRequest.ty) #l'⌝ ∗
        alarmReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
