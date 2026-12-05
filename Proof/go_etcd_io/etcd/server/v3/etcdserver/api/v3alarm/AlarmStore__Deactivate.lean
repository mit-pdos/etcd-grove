/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__Deactivate.lean`: under the
store's mutex (the user's halves and the lock's combined), the set of the type made if absent, and the
member's alarm, if any, removed from it and deleted through `MustDeleteAlarm`. Lean-first (alarm-noax,
2026-12-05).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Deactivate
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__MustDeleteAlarm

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

instance (priority := high) alarmStore_typeRepr_uD :
    TypeRepr v3alarm.AlarmStore.underlying v3alarm.AlarmStore :=
  go.type_repr_underlying (u := v3alarm.AlarmStore.underlying)

theorem v3alarm.AlarmStore.Deactivate.wp_proof
    (hDel : schema.alarmBackend.MustDeleteAlarm.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Deactivate.spec (GF := GF) (hG := hG) := by
  intro a id at' d W Pk f Pre Q Post gm bk hbk hhas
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
  wp_apply (wp_map_lookup1 (K := w32) (V := GoMap) _ _ tm gm1 at') $$ [$Hm] as Hm
  (try wp_auto)
  cases hlk : gm1 !! at' with
  | none =>
    -- no set of this type: made, put in `a.types`; no alarm of `id`
    simp only [Option.getD_none]
    try rw [show (zero_val GoMap : GoMap) = map.nil from rfl, _root_.decide_eq_true rfl]
    (try wp_auto)
    wp_apply (wp_map_make1 (K := w64) (V := Loc) _ _) as %tv Htv
    (try wp_auto)
    wp_apply (wp_mapInsert (K := w32) (V := GoMap) _ tm gm1 at' tv) $$ [$Hm] as Hm
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv ∅ id) $$ [$Htv] as Htv
    try simp only [GMap.lookup_empty, Option.getD_none]
    try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
    (try wp_auto)
    icases alarm_map_split tm _ $$ Hm with ⟨Hm, Hm'⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Htv Hbe]
    · inext
      iunfold alarmLockInv
      iexists tm, _, alarmBkIface abl
      iframe Htypes Hm Hbe
      iapply (BigSepM.bigSepM_insert (Φ := fun (_k : w32) (t : GoMap) =>
        iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)) hlk).2
      iframe Hin
      iexists _
      iframe Htv
      iapply BigSepM.bigSepM_empty.2; iempintro
    (try wp_auto)
    iunfold srvApi.csContractA at Hcs
    icases Hcs with ⟨Hpre, -, -⟩
    iapply HΦ
    iframe Hrt
    isplitl [Hpre]
    · iright; iexact Hpre
    isplitl [Hbe' Htypes' Hm']
    · iunfold alarmBeOn; iexists _; iunfold alarmBeOnM
      iexists abl, lg, tm
      iframe Hbe' Hb0 Hl0 Htypes' Hm'
      ipureintro; exact Hlg
    isplitr
    · ileft; ipureintro; rfl
    iexists _
    iframe Hrb
    ipureintro; exact hbk
  | some tv =>
    -- the set of this type
    simp only [Option.getD_some]
    icases (BigSepM.bigSepM_insert_acc (Φ := fun (_k : w32) (t : GoMap) =>
        iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)) hlk) $$ Hin
      with ⟨⟨%im, Htv, Hims⟩, Hback⟩
    ihave %Htvn := ownMap_not_nil _ _ _ $$ Htv
    try rw [_root_.decide_eq_false Htvn]
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv im id) $$ [$Htv] as Htv
    cases hj : im !! id with
    | none =>
      -- no alarm of `id`: `nil`
      simp only [Option.getD_none]
      try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
      (try wp_auto)
      ihave Hin : [∗map] _k ↦ t ∈ <[at' := tv]> gm1,
          iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)
        $$ [Hback Htv Hims]
      · iapply Hback
        iexists _
        iframe Htv Hims
      rw [GMap.insert_id _ _ _ hlk]
      icases alarm_map_split tm _ $$ Hm with ⟨Hm, Hm'⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Hbe]
      · inext
        iunfold alarmLockInv
        iexists tm, gm1, alarmBkIface abl
        iframe
      (try wp_auto)
      iunfold srvApi.csContractA at Hcs
      icases Hcs with ⟨Hpre, -, -⟩
      iapply HΦ
      iframe Hrt
      isplitl [Hpre]
      · iright; iexact Hpre
      isplitl [Hbe' Htypes' Hm']
      · iunfold alarmBeOn; iexists _; iunfold alarmBeOnM
        iexists abl, lg, tm
        iframe Hbe' Hb0 Hl0 Htypes' Hm'
        ipureintro; exact Hlg
      isplitr
      · ileft; ipureintro; rfl
      iexists _
      iframe Hrb
      ipureintro; exact hbk
    | some m0 =>
      -- its alarm: removed from the set, deleted from the bucket, returned
      simp only [Option.getD_some]
      icases (BigSepM.bigSepM_delete (Φ := fun (_j : w64) (x : Loc) => alarmMemOk (GF := GF) x)
        hj).1 $$ Hims with ⟨#Hok0, Hims⟩
      iunfold alarmMemOk at Hok0
      icases Hok0 with ⟨%c0, #Hro0, %Huf0⟩
      icases EtcdPb.alarmMemRoC_fields m0 c0 $$ Hro0 with ⟨%Hm0, -, #Hal0⟩
      try rw [_root_.decide_eq_false Hm0]
      (try wp_auto)
      wp_apply (wp_mapDelete_underlying (K := w64) (V := Loc) (t := v3alarm.alarmSet.ty) tv im id)
        $$ [$Htv] as Htv
      (try wp_auto)
      ihave Hin : [∗map] _k ↦ t ∈ <[at' := tv]> gm1,
          iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)
        $$ [Hback Htv Hims]
      · iapply Hback
        iexists _
        iframe Htv Hims
      rw [GMap.insert_id _ _ _ hlk]
      wp_apply (hDel abl d Pk f Pre Q Post bk W m0 c0 hbk hhas Huf0)
        $$ [$Hspkg $Hb0 $Hhk $Hcs $Hwt $Hrt $HB $Hrb $Hro0] as ⟨HPost, Hrt, Hrb⟩
      · ipureintro; exact Hf
      ihave Hrb := backend.rbOwnIn_part d.γB _ _ $$ Hrb
      (try wp_auto)
      icases alarm_map_split tm _ $$ Hm with ⟨Hm, Hm'⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Hbe]
      · inext
        iunfold alarmLockInv
        iexists tm, gm1, alarmBkIface abl
        iframe
      (try wp_auto)
      iapply HΦ
      iframe Hrt
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe' Htypes' Hm']
      · iunfold alarmBeOn; iexists _; iunfold alarmBeOnM
        iexists abl, lg, tm
        iframe Hbe' Hb0 Hl0 Htypes' Hm'
        ipureintro; exact Hlg
      isplitr
      · iright; iunfold apply.alarmMemberIs
        isplitr
        · ipureintro; exact Hm0
        iexists _; iexact Hal0
      iexists _
      iframe Hrb
      ipureintro
      unfold apply.bkDel
      rw [GMap.lookup_insert]; rfl

end proof

end EtcdGrove
end Perennial
