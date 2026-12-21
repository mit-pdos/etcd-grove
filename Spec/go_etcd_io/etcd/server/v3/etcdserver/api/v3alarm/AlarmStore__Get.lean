/-
`v3alarm.AlarmStore.Get` (`alarms.go`: it reads the alarms under the store's mutex). Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `a.Get(aty)` on an alarm store `a` returns some slice of the alarms of type `aty` (of every type for
`AlarmType_NONE`); with the store's user's half at the set `S` (`alarmSt a be S`, for some `be`:
`ob = some (be, S)`), exactly `S`'s alarms of that type (`alarmGetOf S aty`), in some order, each a frozen
alarm of its pair (`alarmMemAt`), and the half given back; with the lock only (`ob = none`), each a frozen
alarm of some pair (d4-status-srv, 2026-12-21: what the maintenance server's `Status` prints). (#89 step 4, 2026-12-10; 2026-11-01, J8a-5, until
then: with the user's half at no alarm, `alarmEmpty a be`, an empty slice.) -/
abbrev v3alarm.AlarmStore.Get.spec : Prop :=
  ∀ (a : Loc) (aty : w32) (ob : Option (Loc × AlarmSet)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a ∗ (match ob with | none => iprop(True) | some (be, S) => alarmSt a be S) }}
    (App (Val (a @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore.ty @!! go!"Get")) (Val #aty))
  {{ (sl : GoSlice), RET #sl;
      match ob with
      | none => iprop(∃ ps : List Loc, sl ↦* ps ∗ [∗list] p ∈ ps, ∃ (j : w64) (k : w32), alarmMemAt p j k)
      | some (be, S) => iprop(alarmSt a be S ∗ ∃ (ps : List Loc) (l : AlarmSet), sl ↦* ps ∗
          ([∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2) ∗ ⌜l.Perm (alarmGetOf S aty)⌝) }}

end spec

end EtcdGrove
end Perennial
