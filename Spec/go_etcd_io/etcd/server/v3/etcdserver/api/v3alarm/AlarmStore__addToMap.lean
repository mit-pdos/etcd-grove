/-
`(*v3alarm.AlarmStore).addToMap(newAlarm)` (`alarms.go`; alarm-noax, 2026-12-05: translated with its
body). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`a.addToMap(newAlarm)`**, with `a.types` read (any fraction) holding the map `tm`, owned, from an
alarm type to its set of frozen alarms (`alarmLockInv`'s shape), and `newAlarm` such an alarm
(`alarmMemOk`): the set of `newAlarm`'s type made if absent, then the alarm of `newAlarm`'s member in it
returned if there is one, else `newAlarm` added and returned. The map stays of that shape at some new
value (`gm'`), and the result is such an alarm. What the caller needs (`Activate`: whether to write the
alarm, by comparing the result with `newAlarm`, Go's own test; the map's shape for the lock) and no more:
which alarm is returned is not stated. -/
abbrev v3alarm.AlarmStore.addToMap.spec : Prop :=
  ∀ (a : Loc) (dq : DFrac) (tm : GoMap) (gm : GMap w32 GoMap) (m : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      alarmTypesAddr a ↦{dq} tm ∗ tm ↦$ gm ∗
      ([∗map] _k ↦ t ∈ gm, ∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk x) ∗
      alarmMemOk m }}
    (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"addToMap")) (Val #m))
  {{ (m' : Loc), RET #m'; ∃ gm' : GMap w32 GoMap,
      alarmTypesAddr a ↦{dq} tm ∗ tm ↦$ gm' ∗
      ([∗map] _k ↦ t ∈ gm', ∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk x) ∗
      alarmMemOk m' }}

end spec

end EtcdGrove
end Perennial
