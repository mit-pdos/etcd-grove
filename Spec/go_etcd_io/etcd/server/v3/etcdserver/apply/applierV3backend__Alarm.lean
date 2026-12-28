/-
`apply.applierV3backend.Alarm` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.Alarm(ar)`**: `GET` reads the alarm store; `ACTIVATE` (of an alarm other than `NONE`) and `DEACTIVATE` write it
(a critical section, or none) and move the alarm gauge; any other action returns `nil, nil`. Two uses, by `g`
(#98 Alarm GET, 2026-12-19): with the write right `E.RW` and the critical-section contract (`g = false`), any action,
the contract's post and an error the apply package describes; or (`g = true`) a `GET` under the environment's rest
resource `E.RO` at `rs` (given back), whose store reads the rest state's alarms `S` there (`isAlarmStore`'s `Get` clause): no error,
the reply an owned `*pb.AlarmResponse` listing those of the asked type. -/
abbrev apply.applierV3backend.Alarm.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (am : AlarmModel) (rs : RestM) (S : AlarmSet) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      apply.alarmRequestIs r am ∗ E.RO rs ∗
      ⌜apply.alarmActOk am ∧ S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ ∗
      apply.mPreV true E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post
        (apply.alarmCl E am rs Q Post) }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"Alarm")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post
        (apply.restAlarm am rs = rs) ∗ apply.bkRTOf E ∗ ⌜err = GoInterface.nil⌝ ∗
      apply.alarmReplyIs am S resp ∗ E.RO (apply.restAlarm am rs) }}

end spec

end EtcdGrove
end Perennial
