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

/-- **`a.addToMap(newAlarm)`**, with `a.types` read (any fraction) holding the map `tm`, owned whole, at
the alarm set `S` (`alarmMapAt`: every set in it owned, each alarm frozen at its member and type; #89 step 4,
2026-12-10), and `newAlarm` a frozen alarm without unknown fields holding `c`: the set of `c`'s type made if
absent, then the alarm of `c`'s member in it returned if there is one, else `newAlarm` added and returned. The
map at the set with `c`'s pair raised (`alarmRaise`), and the result an alarm of that pair (`alarmMemAt`),
`newAlarm` itself if the pair was not there. What the callers need: `Activate` whether to write the alarm (by
comparing the result with `newAlarm`, Go's own test: a fresh `newAlarm` is returned only if the pair was absent,
and if it were returned with the pair present the write would put the key already there), `restore` the set it
builds. (Until #89 step 4: the map of some shape, the result some alarm.) -/
abbrev v3alarm.AlarmStore.addToMap.spec : Prop :=
  ∀ (a : Loc) (dq : DFrac) (tm : GoMap) (S : AlarmSet) (m : Loc) (c : EtcdPb.AlarmMemC),
  c.uf = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      alarmTypesAddr a ↦{dq} tm ∗ alarmMapAt (DFrac.own 1) tm S ∗ EtcdPb.alarmMemRoC m c }}
    (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"addToMap")) (Val #m))
  {{ (m' : Loc), RET #m'; alarmTypesAddr a ↦{dq} tm ∗
      alarmMapAt (DFrac.own 1) tm (alarmRaise S (c.memberID, c.alarm)) ∗
      alarmMemAt m' c.memberID c.alarm ∗ ⌜(c.memberID, c.alarm) ∉ S → m' = m⌝ }}

end spec

end EtcdGrove
end Perennial
