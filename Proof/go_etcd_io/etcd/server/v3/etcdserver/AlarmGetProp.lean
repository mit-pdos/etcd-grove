/-
**An alarm request is a proposal, and its answer** (#98 Alarm GET, 2026-12-19; #89 pieces F and H, 2026-12-24): the
requests `EtcdServer.Alarm` proposes (`irrAlarm` at an action of `apply.alarmActOk`) are admitted, of a good shape (`rqShape`:
`rqOk`'s alarm arm) and proposable in either auth mode with a trivial result (`reqPropOkM_alarm`); a successful one answers
exactly the members `apply.alarmReplyOf` gives at the log's alarm set (`appliedOkM_alarm`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- `irrAlarm am` is dispatched to `Alarm`. -/
theorem dispatchKind_irrAlarm (am : apply.AlarmModel) :
    apply.dispatchKind (irrAlarm am) = .alarm := by
  simp [irrAlarm, apply.irrEmpty, apply.dispatchKind]

/-- **An alarm request the server proposes is admitted** (`alarmPropOk`) and of a good shape at any lease mode. -/
theorem irrAlarm_ok (lm : lease.Mode) (am : apply.AlarmModel) (h : apply.alarmActOk am) :
    alarmPropOk (irrAlarm am) ∧ rqShape lm (irrAlarm am) := by
  have hk := dispatchKind_irrAlarm am
  have hna : apply.needAdminPermission (irrAlarm am) = false := by
    simp [irrAlarm, apply.irrEmpty, apply.needAdminPermission]
  have hns : apply.noSideEffect (irrAlarm am) = false := by
    simp [irrAlarm, apply.irrEmpty, apply.noSideEffect]
  have hok : apply.alarmKindOk (irrAlarm am) := ⟨hk, hna, hns, am, rfl, h⟩
  refine ⟨hok, ?_, ?_⟩
  · intro on; refine ⟨by rw [hk]; decide, by rw [hk]; intro h'; cases h'⟩
  · intro log _
    unfold apply.rqOk; rw [hk]
    exact hok

/-- The same under any header (`apply.withHeader` changes no field the kind reads). -/
theorem irrAlarm_header_ok (lm : lease.Mode) (am : apply.AlarmModel) (h : apply.alarmActOk am) (hm : apply.HeaderModel) :
    alarmPropOk (apply.withHeader (irrAlarm am) hm) ∧ rqShape lm (apply.withHeader (irrAlarm am) hm) := by
  have hk : apply.dispatchKind (apply.withHeader (irrAlarm am) hm) = .alarm := by
    simp [irrAlarm, apply.irrEmpty, apply.dispatchKind, apply.withHeader]
  have hok : apply.alarmKindOk (apply.withHeader (irrAlarm am) hm) :=
    ⟨hk, by simp [irrAlarm, apply.irrEmpty, apply.needAdminPermission, apply.withHeader],
      by simp [irrAlarm, apply.irrEmpty, apply.noSideEffect, apply.withHeader], am, rfl, h⟩
  refine ⟨hok, ?_, ?_⟩
  · intro on; refine ⟨by rw [hk]; decide, by rw [hk]; intro h'; cases h'⟩
  · intro log _
    unfold apply.rqOk; rw [hk]
    exact hok

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **An alarm request's proposal in either auth mode** (#89 piece F): what `raftRequest` asks of a proposer of an alarm
request the server admits, its result trivial; a `DEACTIVATE` once the right to disarm is spent (#102 item 16). -/
theorem reqPropOkM_alarm (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (am : apply.AlarmModel) (h : apply.alarmActOk am) :
    ⊢ disarmPropOk (GF := GF) γk (irrAlarm am) -∗ reqPropOkM on γ γk Gb (irrAlarm am) (fun _ _ => iprop(True)) := by
  iintro #Hdp
  have hk := dispatchKind_irrAlarm am
  have ha : attrIdOk γ.raft.cfg (irrAlarm am) := attrIdOk_of_kind _ _ (by rw [hk]; decide)
  cases on with
  | false =>
    ihave H : reqPropOk (GF := GF) γk (irrAlarm am) (fun _ => iprop(True)) $$ []
    · iunfold reqPropOk
      iright; iright; iright; iright
      isplitr
      rotate_left
      · iexact Hdp
      ipureintro
      exact ⟨(irrAlarm_ok γk.lm am h).1, (irrAlarm_ok γk.lm am h).2, rfl⟩
    iapply reqPropOkM_of_false γ γk Gb (irrAlarm am) _ ha (by rw [hk]; decide) $$ H
  | true =>
    iunfold reqPropOkM
    isplitr
    · iapply primaryStamp_other γ.raft.cl _ (by rw [hk]; decide)
    isplitl
    rotate_left
    · ipureintro; exact ha
    iintro %hm
    iunfold reqPropOkOn
    ileft
    isplitr
    rotate_left
    · iapply disarmPropOk_withHeader $$ Hdp
    ipureintro
    obtain ⟨h1, h2⟩ := irrAlarm_header_ok .none am h hm
    exact ⟨Or.inr (Or.inr h1), alarmPropOk_nonwrite _ h1, h2, rfl⟩

/-- `reqPropOkM_alarm` in the form `raftRequest` takes. -/
theorem reqPropOkMC_alarm (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (am : apply.AlarmModel) (h : apply.alarmActOk am) :
    ⊢ disarmPropOk (GF := GF) γk (irrAlarm am) -∗ reqPropOkMC on γ γk Gb (irrAlarm am) (fun _ _ => iprop(True)) := by
  iintro #Hdp
  iapply reqPropOkMC_intro
  iapply reqPropOkM_alarm _ _ _ _ am h $$ Hdp

/-- An alarm request other than a `DEACTIVATE` owes nothing (`disarmPropOk`). -/
theorem disarmPropOk_alarm (γk : KVNames) (am : apply.AlarmModel) (h : am.action ≠ alarmActDeactivate) :
    ⊢ disarmPropOk (GF := GF) γk (irrAlarm am) := by
  unfold disarmPropOk
  ileft; ipureintro
  rintro ⟨-, a, ha, hd⟩
  cases ha
  exact h hd

/-- **A successful alarm request's answer** (#98 Alarm GET, item 3, for a read; #89 piece H for every action): the apply
thread's success (`appliedOkM`) is an owned `*pb.AlarmResponse` holding no header, no unknown field and exactly the members
`apply.alarmReplyOf` gives at the alarm set of the log before the request, whose alarms are all `NOSPACE`. -/
theorem appliedOkM_alarm (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (resp : GoInterface) (L : List EntryModel) (am : apply.AlarmModel) (hk : apply.dispatchKind rq = .alarm)
    (ha : rq.alarm = some am) :
    appliedOkM (GF := GF) on E ρ rq F resp L ⊢
      ∃ (l : Loc) (ms : List EtcdPb.AlarmMemC), ⌜resp = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) #l ∧
          ms.Perm ((apply.alarmReplyOf am (kvAlarms ρ.kv.c0 L)).map alarmMemOf) ∧
          ∀ p ∈ kvAlarms ρ.kv.c0 L, p.2 = alarmTyNoSpace⌝ ∗
        EtcdPb.alarmRespOwnC l ⟨none, ms, []⟩ := by
  iintro H
  iunfold appliedOkM at H
  icases H with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, -, -, -, -, -, Hans, -⟩
  unfold alarmAnsM
  rw [if_pos hk]
  icases Hans with ⟨%am', %l, %h, Hr⟩
  obtain rfl : am = am' := Option.some.inj (ha.symm.trans h.1)
  iunfold apply.alarmReplyIs at Hr
  icases Hr with ⟨%ms, %hms, Hr⟩
  iexists l, ms
  iframe Hr
  ipureintro
  exact ⟨h.2.1, hms, h.2.2⟩

/-- A successful alarm request's answer is a `*pb.AlarmResponse`, whatever its action. -/
theorem appliedOkM_alarm_resp (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel)
    (hm : apply.HeaderModel) (F : mvcc.Log) (resp : GoInterface) (L : List EntryModel)
    (hk : apply.dispatchKind rq = .alarm) :
    appliedOkM (GF := GF) on E ρ (apply.withHeader rq hm) F resp L ⊢
      ∃ l : Loc, ⌜resp = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) #l⌝ := by
  iintro H
  iunfold appliedOkM at H
  icases H with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, -, -, -, -, -, Hans, -⟩
  unfold alarmAnsM
  rw [if_pos (show apply.dispatchKind (apply.withHeader rq hm) = .alarm from hk)]
  icases Hans with ⟨%am', %l, %h, Hr⟩
  iexists l
  ipureintro; exact h.2.1

end proof

end EtcdGrove
end Perennial
