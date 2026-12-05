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

theorem v3alarm.AlarmStore.Activate.wp_proof
    (hAdd : v3alarm.AlarmStore.addToMap.spec (GF := GF) (hG := hG))
    (hPut : schema.alarmBackend.MustPutAlarm.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Activate.spec (GF := GF) (hG := hG) := by
  intro a id at' d W Pk f Pre Q Post gm bk hat hbk hhas
  wp_start as ⟨#Ha, Hon, #HB, #Hhk, %Hf, Hcs, Hwt, Hrt, Hrb⟩
  iunfold isAlarmStore at Ha
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Ha] as ⟨Hlocked, HR⟩
  iunfold alarmLockInv at HR
  icases HR with ⟨%tm, %gm1, %ab, Htypes, Hm, Hin, Hbe⟩
  iunfold alarmBeOnM at Hon
  icases Hon with ⟨%abl, %lg, %tm0, %Hlg, Hbe', #Hb0, #Hl0, Htypes', Hm'⟩
  icombine Hbe Hbe' gives %Hab
  subst Hab
  icombine Htypes Htypes' gives %Htm
  subst Htm
  icases alarm_map_halves_agree tm gm1 gm $$ [Hm Hm'] with ⟨%Hgm, Hm, Hm'⟩
  · iframe Hm Hm'
  subst Hgm
  ihave Hm := alarm_map_join tm gm1 $$ [Hm Hm']
  · iframe Hm Hm'
  (try wp_auto)
  -- `newAlarm := &pb.AlarmMember{MemberID: uint64(id), Alarm: at}`, frozen
  imod EtcdPb.alarmMemLit_roC «$r0_ptr» _ ⊤ $$ [«$r0»] with #Hro
  · iframe «$r0»; ipureintro; rfl
  ihave #Hok : alarmMemOk (GF := GF) «$r0_ptr» $$ []
  · iunfold alarmMemOk; iexists _; iframe Hro; ipureintro; rfl
  (try wp_auto)
  -- `a.addToMap(newAlarm)`, at the lock's half of `a.types`
  wp_apply (hAdd a (DFrac.own (1 : Qp).half) tm gm1 «$r0_ptr») $$ [$Hpkg $Htypes $Hm $Hin $Hok]
    as %m' ⟨%gm', Htypes, Hm, Hin, #Hok'⟩
  icases alarm_map_split tm gm' $$ Hm with ⟨Hm, Hm'⟩
  ihave #Hmi : apply.alarmMemberIs (GF := GF) m' $$ []
  · iunfold alarmMemOk at Hok'
    icases Hok' with ⟨%c', #Hro', -⟩
    icases EtcdPb.alarmMemRoC_fields m' c' $$ Hro' with ⟨%Hn', -, #Hal'⟩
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
    wp_apply (hPut abl d Pk f Pre Q Post bk W m' _ hbk hhas (by exact hat) rfl)
      $$ [$Hspkg $Hb0 $Hhk $Hcs $Hwt $Hrt $HB $Hrb $Hro] as ⟨HPost, Hrt, Hrb⟩
    · ipureintro; exact Hf
    ihave Hrb := backend.rbOwnIn_part d.γB _ _ $$ Hrb
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Hbe]
    · inext
      iunfold alarmLockInv
      iexists tm, gm', alarmBkIface abl
      iframe
    (try wp_auto)
    iapply HΦ
    iframe Hrt Hmi
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe' Htypes' Hm']
    · iunfold alarmBeOn; iexists gm'; iunfold alarmBeOnM
      iexists abl, lg, tm
      iframe Hbe' Hb0 Hl0 Htypes' Hm'
      ipureintro; exact Hlg
    iexists _
    iframe Hrb
    ipureintro
    unfold apply.bkPut
    rw [GMap.lookup_insert]; rfl
  · -- an alarm already there: returned, no write
    try rw [_root_.decide_eq_false heq]
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Hbe]
    · inext
      iunfold alarmLockInv
      iexists tm, gm', alarmBkIface abl
      iframe
    (try wp_auto)
    iunfold srvApi.csContractA at Hcs
    icases Hcs with ⟨Hpre, -, -⟩
    iapply HΦ
    iframe Hrt Hmi
    isplitl [Hpre]
    · iright; iexact Hpre
    isplitl [Hbe' Htypes' Hm']
    · iunfold alarmBeOn; iexists gm'; iunfold alarmBeOnM
      iexists abl, lg, tm
      iframe Hbe' Hb0 Hl0 Htypes' Hm'
      ipureintro; exact Hlg
    iexists _
    iframe Hrb
    ipureintro; exact hbk

end proof

end EtcdGrove
end Perennial
