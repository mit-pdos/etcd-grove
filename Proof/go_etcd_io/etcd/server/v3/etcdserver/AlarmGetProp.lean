/-
**An alarm read is a proposal** (#98 Alarm GET, 2026-12-19): `EtcdServer.Alarm`'s `GET` request
(`irrAlarm` at action `GET`) is an alarm read (`alarmGetPropOk`, `apply.alarmGetKindOk`) of a good shape
(`rqShape`: `rqOk`'s alarm arm), so `reqPropOk`'s alarm-read form covers it with a trivial result. What
codex-1's `authRaftOk_alarmGet` (#98 7873407718) takes. Lean-first.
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

/-- **An alarm read is admitted** (`alarmGetPropOk`) and of a good shape at any lease mode. -/
theorem irrAlarm_get_ok (lm : lease.Mode) (am : apply.AlarmModel) (h : am.action = apply.alarmActGet) :
    alarmGetPropOk (irrAlarm am) ∧ rqShape lm (irrAlarm am) := by
  have hk := dispatchKind_irrAlarm am
  have hna : apply.needAdminPermission (irrAlarm am) = false := by
    simp [irrAlarm, apply.irrEmpty, apply.needAdminPermission]
  have hns : apply.noSideEffect (irrAlarm am) = false := by
    simp [irrAlarm, apply.irrEmpty, apply.noSideEffect]
  refine ⟨⟨hk, hna, hns, am, rfl, h⟩, ?_, ?_⟩
  · intro on; refine ⟨by rw [hk]; decide, by rw [hk]; intro h'; cases h'⟩
  · intro log _
    unfold apply.rqOk; rw [hk]
    exact ⟨hk, hna, hns, am, rfl, h⟩

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **An alarm read's proposal** (`reqPropOk`'s read form, its result trivial), at any KV names. -/
theorem reqPropOk_alarmGet (γk : KVNames) (am : apply.AlarmModel) (h : am.action = apply.alarmActGet) :
    ⊢ reqPropOk (GF := GF) γk (irrAlarm am) (fun _ => iprop(True)) := by
  obtain ⟨hp, hs⟩ := irrAlarm_get_ok γk.lm am h
  iunfold reqPropOk
  iright; iright; iright; iright
  ipureintro
  exact ⟨hp, hs, rfl⟩

/-- `reqPropOk_alarmGet` at `irrAlarm ⟨GET, NONE, 0⟩`, the request `EtcdServer.Alarm` proposes for a
`GET` of every alarm (codex-1's statement, #98 7873407718). -/
theorem reqPropOk_alarmGet0 (γk : KVNames) :
    ⊢ reqPropOk (GF := GF) γk (irrAlarm ⟨W32 0, W32 0, W64 0⟩) (fun _ => iprop(True)) :=
  reqPropOk_alarmGet γk _ rfl

/-- **A successful alarm read's answer** (#98 Alarm GET, item 3): the apply thread's success (`appliedOkM`) for a
request dispatched to `Alarm` answers an owned `*pb.AlarmResponse` holding no header, no alarm and no unknown field
(`dispatchAnswer`'s alarm arm, `apply.alarmGetResp`). -/
theorem appliedOkM_alarm (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (resp : GoInterface) (L : List EntryModel) (hk : apply.dispatchKind rq = .alarm) :
    appliedOkM (GF := GF) on E ρ rq F resp L ⊢
      ∃ l : Loc, ⌜resp = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) #l⌝ ∗
        apply.alarmGetResp l := by
  iintro H
  iunfold appliedOkM at H
  icases H with ⟨%x, %x', %o, %skip, -, Hans, -⟩
  unfold apply.dispatchAnswer
  rw [hk]
  icases Hans with ⟨%l, %Hl, Hr⟩
  iexists l
  iframe Hr
  ipureintro; exact Hl.1

/-- **An alarm read's reply, as the client reads it** (#98 Alarm GET, item 3): the response is not `nil`, its
`Header` is `nil` and its `Alarms` slice holds no alarm (at some fraction: `ownSlice_persist` makes it `↦*□ []`), the
object owned. -/
theorem alarmGetResp_facts (l : Loc) :
    apply.alarmGetResp (GF := GF) l ⊢ ⌜l ≠ null⌝ ∗
      ∃ v : go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse, l ↦ v ∗ ⌜v.Header' = null⌝ ∗
        ∃ dq, v.Alarms' ↦*{dq} ([] : List Loc) := by
  iintro H
  unfold apply.alarmGetResp apply.alarmGetRespC
  iunfold EtcdPb.alarmRespOwnC at H
  icases H with ⟨%sc, %ph, %ss, %ps, H⟩
  iunfold EtcdPb.alarmRespOwnP at H
  icases H with ⟨%v, Hl, %Hv, Hph, ⟨%ds, Hss⟩, Hps, -⟩
  iunfold EtcdPb.optHdr at Hph
  icases Hph with %Hph
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave %Hps0 := BigSepL2.bigSepL2_length $$ Hps
  have hps : ps = [] := List.length_eq_zero_iff.mp (by simpa using Hps0)
  subst hps
  isplitr
  · ipureintro; exact Hnn
  iexists v
  iframe Hl
  isplitr
  · ipureintro; rw [Hv.1]; exact Hph
  iexists ds
  rw [Hv.2.1]; iexact Hss

end proof

end EtcdGrove
end Perennial
