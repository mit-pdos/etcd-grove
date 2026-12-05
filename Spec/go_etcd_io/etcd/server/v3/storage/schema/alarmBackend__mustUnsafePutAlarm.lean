/-
`(*alarmBackend).mustUnsafePutAlarm(tx, alarm)` (`alarm.go`; alarm-noax, 2026-12-05: translated with its
body). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberFreeze
public import Code.go_etcd_io.etcd.server.v3.storage.schema
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **`ab.mustUnsafePutAlarm(tx, alarm)`** encodes the frozen alarm member `alarm` (`proto.Marshal`, which
cannot fail on an `AlarmMember` without unknown fields: the panic branch is not taken) and puts it, as a
key with a `nil` value, into the `Alarm` bucket (`tx.UnsafePut(Alarm, v, nil)`, its one call of `tx`):
given that put's triple from `R` to `Q` for the bucket `bk` the variable `schema.Alarm` holds, the key the
member's encoding (`EtcdPb.alarmMemEnc`) and the value empty, both slices the function does not touch
again, it goes from `R` to `Q` (as `MustUnsafePutLease`'s). -/
abbrev schema.alarmBackend.mustUnsafePutAlarm.spec : Prop :=
  ∀ (abl : Loc) (tx : GoInterfaceOk) (m : Loc) (c : EtcdPb.AlarmMemC) (bk : GoInterface) (R Q : IProp GF),
  c.uf = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.schema.Alarm ↦□ bk ∗ EtcdPb.alarmMemRoC m c ∗ R ∗
      □ (∀ (key val : GoSlice),
        {{ key ↦*□ EtcdPb.alarmMemEnc c ∗ val ↦*□ ([] : List w8) ∗ R }}
          (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #bk)) (Val #key))
            (Val #val))
        {{ RET #(); Q }}) }}
    (App (App (Val (abl @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty @!! go!"mustUnsafePutAlarm"))
      (Val #(GoInterface.ok tx))) (Val #m))
  {{ RET #(); Q }}

end spec

end EtcdGrove
end Perennial
