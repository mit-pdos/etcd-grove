/-
`s.Alarms()` (`server.go:2494`): `s.alarmStore.Get(pb.AlarmType_NONE)`, the alarms of every type.
Lean-first (d4-status-srv, 2026-12-21: the maintenance server's `Status` lists them).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Alarms()`**, its `alarmStore` field `a` (read-only) an alarm store whose set satisfies `PA` at all times:
`v3alarm.AlarmStore.Get`'s contract at `AlarmType_NONE`. In some order, exactly the alarms of the store's set at the
call, each a frozen alarm of its pair (`alarmMemAt`): with the store's user's half at the set `S`
(`ob = some (be, S)`), given back, `S`; with the lock only, some set satisfying `PA`. -/
abbrev EtcdServer.Alarms.spec : Prop :=
  ∀ (s a : Loc) (PA : AlarmSet → Prop) (ob : Option (Loc × AlarmSet)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvAlarmStoreAddr s ↦□ a ∗ isAlarmStore a PA ∗
      (match ob with | none => iprop(True) | some (be, S) => alarmSt a be S) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Alarms")) (Val #()))
  {{ (sl : GoSlice), RET #sl;
      match ob with
      | none => iprop(∃ (ps : List Loc) (l S : AlarmSet), sl ↦* ps ∗
          ([∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2) ∗ ⌜PA S ∧ l.Perm (alarmGetOf S (W32 0))⌝)
      | some (be, S) => iprop(alarmSt a be S ∗ ∃ (ps : List Loc) (l : AlarmSet), sl ↦* ps ∗
          ([∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2) ∗ ⌜l.Perm (alarmGetOf S (W32 0))⌝) }}

end spec

end EtcdGrove
end Perennial
