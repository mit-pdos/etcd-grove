/-
`(*alarmBackend).mustUnsafeDeleteAlarm(tx, alarm)` (`alarm.go`; alarm-noax, 2026-12-05: translated with its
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

/-- **`ab.mustUnsafeDeleteAlarm(tx, alarm)`** encodes the frozen alarm member `alarm` (`proto.Marshal`,
which cannot fail on an `AlarmMember` without unknown fields: the panic branch is not taken) and deletes
that key from the `Alarm` bucket (`tx.UnsafeDelete(Alarm, v)`, its one call of `tx`): given that delete's
triple from `R` to `Q` for the bucket `bk` the variable `schema.Alarm` holds and the key the member's
encoding (`EtcdPb.alarmMemEnc`), a slice the function does not touch again, it goes from `R` to `Q`. -/
abbrev schema.alarmBackend.mustUnsafeDeleteAlarm.spec : Prop :=
  ∀ (abl : Loc) (tx : GoInterfaceOk) (m : Loc) (c : EtcdPb.AlarmMemC) (bk : GoInterface) (R Q : IProp GF),
  c.uf = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.schema.Alarm ↦□ bk ∗ EtcdPb.alarmMemRoC m c ∗ R ∗
      □ (∀ key : GoSlice,
        {{ key ↦*□ EtcdPb.alarmMemEnc c ∗ R }}
          (App (App (Val #(methods tx.ty go!"UnsafeDelete" tx.v)) (Val #bk)) (Val #key))
        {{ RET #(); Q }}) }}
    (App (App (Val (abl @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty @!! go!"mustUnsafeDeleteAlarm"))
      (Val #(GoInterface.ok tx))) (Val #m))
  {{ RET #(); Q }}

end spec

end EtcdGrove
end Perennial
