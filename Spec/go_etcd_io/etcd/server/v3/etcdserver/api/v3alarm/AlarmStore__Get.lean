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

/-- `a.Get(aty)` on an alarm store `a` whose set satisfies `PA` at all times (`isAlarmStore a PA`) returns, in some order,
exactly the alarms of type `aty` (of every type for `AlarmType_NONE`) of the store's set `S` at the call
(`alarmGetOf S aty`), each a frozen alarm of its pair (`alarmMemAt`). With the store's user's half at a set
(`alarmSt a be S`, for some `be`: `ob = some (be, S)`), given back, `S` is that set; with the lock only
(`ob = none`: a goroutine other than the user), some set with `PA S`. (#102 item 9, 2026-12-22, until then with the
lock only: each a frozen alarm of some pair, d4-status-srv, 2026-12-21. #89 step 4, 2026-12-10; 2026-11-01, J8a-5, until
then: with the user's half at no alarm, `alarmEmpty a be`, an empty slice.) -/
abbrev v3alarm.AlarmStore.Get.spec : Prop :=
  ∀ (a : Loc) (PA : AlarmSet → Prop) (aty : w32) (ob : Option (Loc × AlarmSet)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ∗ (match ob with | none => iprop(True) | some (be, S) => alarmSt a be S) }}
    (App (Val (a @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore.ty @!! go!"Get")) (Val #aty))
  {{ (sl : GoSlice), RET #sl;
      match ob with
      | none => iprop(∃ (ps : List Loc) (l S : AlarmSet), sl ↦* ps ∗
          ([∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2) ∗ ⌜PA S ∧ l.Perm (alarmGetOf S aty)⌝)
      | some (be, S) => iprop(alarmSt a be S ∗ ∃ (ps : List Loc) (l : AlarmSet), sl ↦* ps ∗
          ([∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2) ∗ ⌜l.Perm (alarmGetOf S aty)⌝) }}

end spec

end EtcdGrove
end Perennial
