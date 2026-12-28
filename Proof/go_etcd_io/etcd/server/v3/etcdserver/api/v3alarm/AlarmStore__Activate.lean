/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__Activate.lean`: under the
store's mutex (the user's halves and the lock's combined), the literal `newAlarm` frozen, `addToMap`, and
the write through `MustPutAlarm` only if `addToMap` returned `newAlarm`. Lean-first (alarm-noax,
2026-12-05).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Activate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__addToMap
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__MustPutAlarm

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]

instance (priority := high) alarmStore_typeRepr_uA :
    TypeRepr v3alarm.AlarmStore.underlying v3alarm.AlarmStore :=
  go.type_repr_underlying (u := v3alarm.AlarmStore.underlying)

/-- The bucket after the put of a pair's key: the set with the pair raised (`Activate`). -/
theorem alarm_bkPut_raise (bk : GMap GoString backend.BktData) (S : AlarmSet) (p : w64 × w32)
    (h : bk.lookup go!"alarm" = some (alarmBk S)) :
    (apply.bkPut bk go!"alarm" (alarmKey p) []).lookup go!"alarm" = some (alarmBk (alarmRaise S p)) := by
  unfold apply.bkPut
  rw [GMap.lookup_insert, h, Option.getD_some, alarmBk_raise]

theorem v3alarm.AlarmStore.Activate.wp_proof
    (hAdd : v3alarm.AlarmStore.addToMap.spec (GF := GF) (hG := hG))
    (hPut : schema.alarmBackend.MustPutAlarm.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Activate.spec (GF := GF) (hG := hG) := by
  intro a id at' d W Pk f Pre Q Post S bk bk' PA Pr hat hbkS hbk' hhas hPA
  wp_start as ⟨#Ha, Hon, #HB, #Hhk, %Hf, Hpre, Hrun, Hcl, Hwt, Hrt, Hrb⟩
  have hbk : (bk.lookup go!"alarm").isSome := by rw [hbkS]; rfl
  iunfold isAlarmStore at Ha
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Ha with ⟨%γHa, #Ha⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Ha] as ⟨Hlocked, HR⟩
  iunfold alarmLockInv at HR
  icases HR with ⟨%tm, %S1, %ab, Htypes, Hm, Hbe, -⟩
  iunfold alarmSt at Hon
  icases Hon with ⟨%abl, %lg, %tm0, %Hlg, Hbe', #Hb0, #Hl0, Htypes', Hm'⟩
  icombine Hbe Hbe' gives %Hab
  subst Hab
  icombine Htypes Htypes' gives %Htm
  subst Htm
  icases alarmMapAt_join tm S S1 $$ [Hm' Hm] with ⟨Hm, -⟩
  · iframe Hm Hm'
  (try wp_auto)
  -- `newAlarm := &pb.AlarmMember{MemberID: uint64(id), Alarm: at}`, frozen
  imod EtcdPb.alarmMemLit_roC «$r0_ptr» _ ⊤ $$ [«$r0»] with #Hro
  · iframe «$r0»; ipureintro; rfl
  (try wp_auto)
  -- `a.addToMap(newAlarm)`, at the lock's half of `a.types`
  wp_apply (hAdd a (DFrac.own (1 : Qp).half) tm S «$r0_ptr» _ rfl) $$ [$Hpkg $Htypes $Hm $Hro]
    as %m' ⟨Htypes, Hm, #Hat', %Hfresh⟩
  icases alarmMapAt_split tm _ $$ Hm with ⟨Hm, Hm'⟩
  ihave #Hmi : apply.alarmMemberIs (GF := GF) m' $$ []
  · iunfold alarmMemAt at Hat'
    icases EtcdPb.alarmMemRoC_fields m' _ $$ Hat' with ⟨%Hn', -, #Hal'⟩
    iunfold apply.alarmMemberIs
    isplitr
    · ipureintro; exact Hn'
    iexists _; iexact Hal'
  (try wp_auto)
  by_cases heq : m' = «$r0_ptr»
  · -- `addToMap` returned `newAlarm`: written through `MustPutAlarm`
    subst heq
    try rw [_root_.decide_eq_true rfl]
    (try wp_auto)
    wp_apply (hPut abl d Pk f Pre Q Post bk W m' _ Pr hbk hhas (by exact hat) rfl)
      $$ [$Hspkg $Hb0 $Hhk $Hpre $Hrun $Hwt $Hrt $HB $Hrb $Hro Hcl] as ⟨HPost, Hrt, Hrb⟩
    · isplit
      · ipureintro; exact Hf
      iapply rbCloseS_congr d.γB Pk Q Post Pr _ bk _ _ (fun n hn => by
          rw [hn, hbk']; exact (alarm_bkPut_raise bk S (id, at') hbkS).symm) $$ Hcl
    ihave Hrb := backend.rbOwnIn_part d.γB _ _ $$ Hrb
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
    · inext
      iunfold alarmLockInv
      iexists tm, _, alarmBkIface abl
      iframe
      ipureintro
      exact hPA
    (try wp_auto)
    iapply HΦ
    iframe Hrt Hmi Hat'
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe' Htypes' Hm']
    · iunfold alarmSt
      iexists abl, lg, tm
      iframe Hbe' Hb0 Hl0 Htypes' Hm'
      ipureintro; exact Hlg
    iapply (backend.rbPart_congr d.γB _ _ _ (fun n hn => by
        rw [hn, hbk']; exact alarm_bkPut_raise bk S (id, at') hbkS)).1 $$ Hrb
  · -- an alarm already there: returned, no write
    have hin : (id, at') ∈ S := Classical.byContradiction fun h => heq (Hfresh h)
    try rw [_root_.decide_eq_false heq]
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
    · inext
      iunfold alarmLockInv
      iexists tm, _, alarmBkIface abl
      iframe
      ipureintro
      exact hPA
    (try wp_auto)
    iapply HΦ
    iframe Hrt Hmi Hat'
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; exact hin
    isplitl [Hbe' Htypes' Hm']
    · iunfold alarmSt
      iexists abl, lg, tm
      iframe Hbe' Hb0 Hl0 Htypes' Hm'
      ipureintro; exact Hlg
    iapply (backend.rbPart_congr d.γB _ _ _ (fun n hn => by
        rw [hn, hbk', alarmRaise_of_mem _ _ hin, hbkS])).1 $$ Hrb

end proof

end EtcdGrove
end Perennial
