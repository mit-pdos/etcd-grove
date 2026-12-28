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

/-- The other types' sets are those of the set with a pair cleared. -/
theorem alarm_clear_other (S : AlarmSet) (p : w64 × w32) (k : w32) (hk : k ≠ p.2) (j : w64) :
    (j, k) ∈ S ↔ (j, k) ∈ alarmClear S p := by
  rw [mem_alarmClear]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    rintro rfl
    exact hk rfl
  · exact And.left

/-- The bucket after the delete of a pair's key: the set with the pair cleared (`Deactivate`). -/
theorem alarm_bkDel_clear (bk : GMap GoString backend.BktData) (S : AlarmSet) (p : w64 × w32)
    (h : bk.lookup go!"alarm" = some (alarmBk S)) :
    (apply.bkDel bk go!"alarm" (alarmKey p)).lookup go!"alarm" = some (alarmBk (alarmClear S p)) := by
  unfold apply.bkDel
  rw [GMap.lookup_insert, h, Option.getD_some, alarmBk_clear]

theorem v3alarm.AlarmStore.Deactivate.wp_proof
    (hDel : schema.alarmBackend.MustDeleteAlarm.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Deactivate.spec (GF := GF) (hG := hG) := by
  intro a id at' d W Pk f Pre Q Post S bk bk' PA Pr hbkS hbk' hhas hPA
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
  icases alarmMapAt_join tm S S1 $$ [Hm' Hm] with ⟨HM, -⟩
  · iframe Hm Hm'
  iunfold alarmMapAt at HM
  icases HM with ⟨%gm, Hm, Hs, %HS⟩
  (try wp_auto)
  wp_apply (wp_map_lookup1 (K := w32) (V := GoMap) _ _ tm gm at') $$ [$Hm] as Hm
  (try wp_auto)
  cases hlk : gm !! at' with
  | none =>
    -- no set of this type: made, put in `a.types`; no alarm of `id`
    have hnoty : ∀ j, (j, at') ∉ S := fun j h => by
      have := HS.2 _ h
      simp only at this
      rw [hlk] at this
      cases this
    simp only [Option.getD_none]
    try rw [show (zero_val GoMap : GoMap) = map.nil from rfl, _root_.decide_eq_true rfl]
    (try wp_auto)
    wp_apply (wp_map_make1 (K := w64) (V := Loc) _ _) as %tv Htv
    (try wp_auto)
    wp_apply (wp_mapInsert (K := w32) (V := GoMap) _ tm gm at' tv) $$ [$Hm] as Hm
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv ∅ id) $$ [$Htv] as Htv
    try simp only [GMap.lookup_empty, Option.getD_none]
    try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
    (try wp_auto)
    ihave HM : alarmMapAt (GF := GF) (DFrac.own 1) tm S $$ [Hm Htv Hs]
    · iunfold alarmMapAt
      iexists _
      iframe Hm
      isplitl [Htv Hs]
      · iunfold alarmSetsAt
        iunfold alarmSetsAt at Hs
        iapply (BigSepM.bigSepM_insert (Φ := fun k t =>
          alarmSetAt (GF := GF) (DFrac.own 1) S k t) hlk).2
        iframe Hs
        iunfold alarmSetAt
        iexists _
        iframe Htv
        isplitr
        · ipureintro
          intro j
          simp [hnoty j]
        · iapply BigSepM.bigSepM_empty.2; iempintro
      · ipureintro
        refine ⟨HS.1, fun p hp => ?_⟩
        rw [GMap.lookup_insert_eq_iff]
        split
        · rfl
        · exact HS.2 p hp
    icases alarmMapAt_split tm _ $$ HM with ⟨Hm, Hm'⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
    · inext
      iunfold alarmLockInv
      iexists tm, _, alarmBkIface abl
      iframe
      ipureintro
      rw [← alarmClear_of_not_mem _ _ (hnoty id)]; exact hPA
    (try wp_auto)
    rw [alarmClear_of_not_mem _ _ (hnoty id)]
    iapply HΦ
    iframe Hrt
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; exact hnoty id
    isplitl [Hbe' Htypes' Hm']
    · iunfold alarmSt
      iexists abl, lg, tm
      iframe Hbe' Hb0 Hl0 Htypes' Hm'
      ipureintro; exact Hlg
    isplitr
    · ileft; ipureintro; exact ⟨rfl, hnoty id⟩
    iapply (backend.rbPart_congr d.γB _ _ _ (fun n hn => by
        rw [hn, hbk', alarmClear_of_not_mem _ _ (by first | exact hnot | exact hnoty id), hbkS])).1 $$ Hrb
  | some tv =>
    -- the set of this type
    simp only [Option.getD_some]
    iunfold alarmSetsAt at Hs
    icases (BigSepM.bigSepM_delete (Φ := fun k t => alarmSetAt (GF := GF) (DFrac.own 1) S k t)
      hlk).1 $$ Hs with ⟨Ht, Hs⟩
    iunfold alarmSetAt at Ht
    icases Ht with ⟨%im, Htv, %Hr, Hb⟩
    ihave %Htvn := ownMap_not_nil _ _ _ $$ Htv
    try rw [_root_.decide_eq_false Htvn]
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv im id) $$ [$Htv] as Htv
    cases hj : im !! id with
    | none =>
      -- no alarm of `id`: `nil`
      have hnot : (id, at') ∉ S := fun h => by
        have := (Hr id).2 h
        rw [hj] at this
        cases this
      simp only [Option.getD_none]
      try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
      (try wp_auto)
      ihave HM : alarmMapAt (GF := GF) (DFrac.own 1) tm S $$ [Hm Htv Hb Hs]
      · iunfold alarmMapAt
        iexists gm
        iframe Hm
        isplitl [Htv Hb Hs]
        · iunfold alarmSetsAt
          iapply (BigSepM.bigSepM_delete (Φ := fun k t => alarmSetAt (GF := GF) (DFrac.own 1) S k t)
            hlk).2
          iframe Hs
          iunfold alarmSetAt; iexists im; iframe Htv Hb; ipureintro; exact Hr
        · ipureintro; exact HS
      icases alarmMapAt_split tm _ $$ HM with ⟨Hm, Hm'⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
      · inext
        iunfold alarmLockInv
        iexists tm, _, alarmBkIface abl
        iframe
        ipureintro
        rw [← alarmClear_of_not_mem _ _ hnot]; exact hPA
      (try wp_auto)
      rw [alarmClear_of_not_mem _ _ hnot]
      iapply HΦ
      iframe Hrt
      isplitl [Hpre]
      · iright; iframe Hpre; ipureintro; exact hnot
      isplitl [Hbe' Htypes' Hm']
      · iunfold alarmSt
        iexists abl, lg, tm
        iframe Hbe' Hb0 Hl0 Htypes' Hm'
        ipureintro; exact Hlg
      isplitr
      · ileft; ipureintro; exact ⟨rfl, hnot⟩
      iapply (backend.rbPart_congr d.γB _ _ _ (fun n hn => by
          rw [hn, hbk', alarmClear_of_not_mem _ _ (by first | exact hnot | exact hnoty id), hbkS])).1 $$ Hrb
    | some m0 =>
      -- its alarm: removed from the set, deleted from the bucket, returned
      have hin : (id, at') ∈ S := (Hr id).1 (by rw [hj]; rfl)
      simp only [Option.getD_some]
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (x : Loc) => alarmMemAt (GF := GF) x j at')
        hj).1 $$ Hb with ⟨#Hat0, Hb⟩
      iunfold alarmMemAt at Hat0
      icases EtcdPb.alarmMemRoC_fields m0 _ $$ Hat0 with ⟨%Hm0, -, #Hal0⟩
      try rw [_root_.decide_eq_false Hm0]
      (try wp_auto)
      wp_apply (wp_mapDelete_underlying (K := w64) (V := Loc) (t := v3alarm.alarmSet.ty) tv im id)
        $$ [$Htv] as Htv
      (try wp_auto)
      wp_apply (hDel abl d Pk f Pre Q Post bk W m0 (alarmMemOf (id, at')) Pr hbk hhas rfl)
        $$ [$Hspkg $Hb0 $Hhk $Hpre $Hrun $Hwt $Hrt $HB $Hrb $Hat0 Hcl] as ⟨HPost, Hrt, Hrb⟩
      · isplit
        · ipureintro; exact Hf
        iapply rbCloseS_congr d.γB Pk Q Post Pr _ bk _ _ (fun n hn => by
          rw [hn, hbk']; exact (alarm_bkDel_clear bk S (id, at') hbkS).symm) $$ Hcl
      ihave Hrb := backend.rbOwnIn_part d.γB _ _ $$ Hrb
      (try wp_auto)
      ihave Hs : alarmSetsAt (GF := GF) (DFrac.own 1) (Std.delete gm at') S $$ [Hs]
      · iunfold alarmSetsAt; iexact Hs
      ihave Hs := alarmSetsAt_congr (GF := GF) (DFrac.own 1) _ (S := S)
        (S' := alarmClear S (id, at')) (fun k t hk => alarm_clear_other S _ k (by
          rintro rfl
          exact absurd hk (by simp [Std.delete, GMap.lookup_delete])) ) $$ Hs
      ihave HM : alarmMapAt (GF := GF) (DFrac.own 1) tm (alarmClear S (id, at')) $$ [Hm Htv Hb Hs]
      · iunfold alarmMapAt
        iexists gm
        iframe Hm
        isplitl [Htv Hb Hs]
        · iunfold alarmSetsAt
          iapply (BigSepM.bigSepM_delete (Φ := fun k t =>
            alarmSetAt (GF := GF) (DFrac.own 1) (alarmClear S (id, at')) k t) hlk).2
          isplitl [Htv Hb]
          · iunfold alarmSetAt
            iexists _
            iframe Htv Hb
            ipureintro
            intro j
            rw [mem_alarmClear, GMap.lookup_delete_iff]
            split
            · rename_i h
              subst h
              simp
            · rename_i h
              rw [Hr j]
              simp [Prod.ext_iff, Ne.symm h]
          · iunfold alarmSetsAt at Hs; iexact Hs
        · ipureintro
          refine ⟨alarmClear_nodup _ _ HS.1, fun p hp => HS.2 p ((mem_alarmClear _ _ _).1 hp).1⟩
      icases alarmMapAt_split tm _ $$ HM with ⟨Hm, Hm'⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
      · inext
        iunfold alarmLockInv
        iexists tm, _, alarmBkIface abl
        iframe
        ipureintro
        exact hPA
      (try wp_auto)
      iapply HΦ
      iframe Hrt
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe' Htypes' Hm']
      · iunfold alarmSt
        iexists abl, lg, tm
        iframe Hbe' Hb0 Hl0 Htypes' Hm'
        ipureintro; exact Hlg
      isplitr
      · iright
        isplitr
        · ipureintro; exact hin
        isplitr
        · iunfold alarmMemAt; iexact Hat0
        iunfold apply.alarmMemberIs
        isplitr
        · ipureintro; exact Hm0
        iexists _; iexact Hal0
      iapply (backend.rbPart_congr d.γB _ _ _ (fun n hn => by
          rw [hn, hbk']; exact alarm_bkDel_clear bk S (id, at') hbkS)).1 $$ Hrb

end proof

end EtcdGrove
end Perennial
