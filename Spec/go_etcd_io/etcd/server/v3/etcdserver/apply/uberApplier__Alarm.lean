/-
`apply.uberApplier.Alarm` (uber_applier.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/InvUber.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber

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

/-- **`a.Alarm(r)`** (called by `dispatch`, inside the chain's `Apply`): the current applier's
`Alarm` (one critical section of the batch lock, or none), then, for an `ACTIVATE` or a
`DEACTIVATE`, `restoreAlarms`: `applyV3` is the chain the alarm store's answers ask for. The
chain's resources `chainRes c a` are those of the applier `Apply` was called on, given back. (#89 step 3 P2, a4,
coordinator-E #89 7601834417 item 1; exact reply, piece E.) For an admitted request (`alarmActOk`) at the rest
resource `E.RO rs` whose alarm bucket is the image of the set `S`: the resource back at the request's step
(`restAlarm`), the reply that of `S` (`alarmReplyIs`), no error, and the chain exactly: kept for a `GET` (no
`restoreAlarms`), otherwise `capped` iff a `NOSPACE` alarm and `corrupt` iff a `CORRUPT` one in the set after the
request (`alarmReqApply S am`). -/
abbrev apply.uberApplier.Alarm.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) (c : apply.Chain) (a : GoInterface) (r : Loc)
    (am : apply.AlarmModel) (rs : apply.RestM) (S : AlarmSet) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      structFieldRef uberApplier go!"applyV3" p ↦ a ∗ apply.applierSpec E Ch c a ∗
      apply.alarmRequestIs r am ∗ apply.applyTok E ∗ apply.mPreV true E c a info log Pre Q Post (apply.alarmCl E am rs Q Post) ∗
      apply.ciSplit E Pre ∗ E.RO rs ∗
      ⌜apply.alarmActOk am ∧ S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ }}
    (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Alarm")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗ apply.mPostF E c a log Pre Post (apply.restAlarm am rs = rs) ∗ apply.bkRTOf E ∗
        ⌜err = GoInterface.nil⌝ ∗ apply.alarmReplyIs am S resp ∗ ∃ (a' : GoInterface) (c' : apply.Chain),
        structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.applierSpec E Ch c' a' ∗
        (⌜a' = a ∧ c' = c⌝ ∨ (apply.applierSpecW E Ch c' a' ∗ apply.uberShape E p c' a')) ∗
        E.RO (apply.restAlarm am rs) ∗
        ⌜(am.action ≠ alarmActActivate ∧ am.action ≠ alarmActDeactivate ∧ c' = c ∧ a' = a) ∨
          (am.action ≠ apply.alarmActGet ∧ c' = apply.alarmChain E.authOn (alarmHas (alarmReqApply S am) alarmTyNoSpace)
            (alarmHas (alarmReqApply S am) alarmTyCorrupt))⌝ }}

end spec

end EtcdGrove
end Perennial
