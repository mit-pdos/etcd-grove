/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__addToMap.lean`. Lean-first
(alarm-noax, 2026-12-05).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__addToMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]

/-- The other types' sets are those of the set with a pair raised. -/
theorem alarm_raise_other (S : AlarmSet) (p : w64 × w32) (k : w32) (hk : k ≠ p.2) (j : w64) :
    (j, k) ∈ S ↔ (j, k) ∈ alarmRaise S p := by
  rw [mem_alarmRaise]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · exact absurd (congrArg Prod.snd h) hk

theorem v3alarm.AlarmStore.addToMap.wp_proof :
    v3alarm.AlarmStore.addToMap.spec (GF := GF) (hG := hG) := by
  intro a dq tm S m c hu
  wp_start as ⟨Htypes, HM, #Hro⟩
  ihave #Hat0 := alarmMemAt_of_roC' m c hu $$ Hro
  icases EtcdPb.alarmMemRoC_fields m c $$ Hro with ⟨%Hmn, #Hid, #Hat⟩
  iunfold alarmMapAt at HM
  icases HM with ⟨%gm, Hm, Hs, %HS⟩
  wp_auto
  wp_apply (wp_map_lookup1 (K := w32) (V := GoMap) _ _ tm gm c.alarm) $$ [$Hm] as Hm
  (try wp_auto)
  cases hlk : gm !! c.alarm with
  | none =>
    -- no set of this type: made, and put in `a.types`; no pair of the type in `S`
    have hnoty : ∀ j, (j, c.alarm) ∉ S := fun j h => by
      have := HS.2 _ h
      simp only at this
      rw [hlk] at this
      cases this
    simp only [Option.getD_none]
    try rw [show (zero_val GoMap : GoMap) = map.nil from rfl, _root_.decide_eq_true rfl]
    (try wp_auto)
    wp_apply (wp_map_make1 (K := w64) (V := Loc) _ _) as %tv Htv
    (try wp_auto)
    wp_apply (wp_mapInsert (K := w32) (V := GoMap) _ tm gm c.alarm tv) $$ [$Hm] as Hm
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv ∅ c.memberID) $$ [$Htv] as Htv
    try simp only [GMap.lookup_empty, Option.getD_none]
    try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
    (try wp_auto)
    wp_apply (wp_mapInsert (K := w64) (V := Loc) _ tv ∅ c.memberID m) $$ [$Htv] as Htv
    (try wp_auto)
    ihave Hs := alarmSetsAt_congr (GF := GF) (DFrac.own 1) gm (S := S)
      (S' := alarmRaise S (c.memberID, c.alarm)) (fun k t hk => alarm_raise_other S _ k (by
        rintro rfl
        rw [hlk] at hk
        cases hk)) $$ Hs
    iapply HΦ
    iframe Htypes Hat0
    isplitl [Hm Htv Hs]
    · iunfold alarmMapAt
      iexists _
      iframe Hm
      isplitl [Htv Hs]
      · iunfold alarmSetsAt
        iapply (BigSepM.bigSepM_insert (Φ := fun k t =>
          alarmSetAt (GF := GF) (DFrac.own 1) (alarmRaise S (c.memberID, c.alarm)) k t) hlk).2
        isplitl [Htv]
        · iunfold alarmSetAt
          iexists _
          iframe Htv
          isplitr
          · ipureintro
            intro j
            rw [mem_alarmRaise, GMap.lookup_insert_eq_iff, GMap.lookup_empty]
            split
            · rename_i h
              subst h
              simp
            · rename_i h
              simp [hnoty j, Prod.ext_iff, Ne.symm h]
          · iapply (BigSepM.bigSepM_insert (Φ := fun (j : w64) (x : Loc) =>
              alarmMemAt (GF := GF) x j c.alarm) (GMap.lookup_empty c.memberID)).2
            iframe Hat0
            iapply BigSepM.bigSepM_empty.2; iempintro
        · iunfold alarmSetsAt at Hs; iexact Hs
      · ipureintro
        refine ⟨alarmRaise_nodup _ _ HS.1, fun p hp => ?_⟩
        rw [GMap.lookup_insert_eq_iff]
        split
        · rfl
        · rename_i h
          rcases (mem_alarmRaise _ _ _).1 hp with hp | rfl
          · exact HS.2 p hp
          · exact absurd rfl h
    · ipureintro; intro _; rfl
  | some tv =>
    -- the set of this type
    simp only [Option.getD_some]
    iunfold alarmSetsAt at Hs
    icases (BigSepM.bigSepM_delete (Φ := fun k t => alarmSetAt (GF := GF) (DFrac.own 1) S k t)
      hlk).1 $$ Hs with ⟨Ht, Hs⟩
    iunfold alarmSetAt at Ht
    icases Ht with ⟨%im, Htv, %Hr, #Hb⟩
    ihave %Htvn := ownMap_not_nil _ _ _ $$ Htv
    try rw [_root_.decide_eq_false Htvn]
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv im c.memberID) $$ [$Htv] as Htv
    cases hj : im !! c.memberID with
    | none =>
      -- not there: added
      have hnot : (c.memberID, c.alarm) ∉ S := fun h => by
        have := (Hr c.memberID).2 h
        rw [hj] at this
        cases this
      simp only [Option.getD_none]
      try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
      (try wp_auto)
      wp_apply (wp_mapInsert (K := w64) (V := Loc) _ tv im c.memberID m) $$ [$Htv] as Htv
      (try wp_auto)
      ihave Hs : alarmSetsAt (GF := GF) (DFrac.own 1) (Std.delete gm c.alarm) S $$ [Hs]
      · iunfold alarmSetsAt; iexact Hs
      ihave Hs := alarmSetsAt_congr (GF := GF) (DFrac.own 1) _ (S := S)
        (S' := alarmRaise S (c.memberID, c.alarm)) (fun k t hk => alarm_raise_other S _ k (by
          rintro rfl
          exact absurd hk (by simp [Std.delete, GMap.lookup_delete])) ) $$ Hs
      iapply HΦ
      iframe Htypes Hat0
      isplitl [Hm Htv Hs]
      · iunfold alarmMapAt
        iexists gm
        iframe Hm
        isplitl [Htv Hs]
        · iunfold alarmSetsAt
          iapply (BigSepM.bigSepM_delete (Φ := fun k t =>
            alarmSetAt (GF := GF) (DFrac.own 1) (alarmRaise S (c.memberID, c.alarm)) k t) hlk).2
          isplitl [Htv]
          · iunfold alarmSetAt
            iexists _
            iframe Htv
            isplitr
            · ipureintro
              intro j
              rw [mem_alarmRaise, GMap.lookup_insert_eq_iff]
              split
              · rename_i h
                subst h
                simp
              · rename_i h
                rw [Hr j]
                simp [Prod.ext_iff, Ne.symm h]
            · iapply (BigSepM.bigSepM_insert (Φ := fun (j : w64) (x : Loc) =>
                alarmMemAt (GF := GF) x j c.alarm) hj).2
              iframe Hat0 Hb
          · iunfold alarmSetsAt at Hs; iexact Hs
        · ipureintro
          refine ⟨alarmRaise_nodup _ _ HS.1, fun p hp => ?_⟩
          rcases (mem_alarmRaise _ _ _).1 hp with hp | rfl
          · exact HS.2 p hp
          · simp only; rw [hlk]; rfl
      · ipureintro; intro _; rfl
    | some m0 =>
      -- there: returned
      have hin : (c.memberID, c.alarm) ∈ S := (Hr c.memberID).1 (by rw [hj]; rfl)
      simp only [Option.getD_some]
      icases (BigSepM.bigSepM_lookup_acc (Φ := fun (j : w64) (x : Loc) =>
        alarmMemAt (GF := GF) x j c.alarm) hj).1 $$ Hb with ⟨#Hm0, -⟩
      ihave %Hm0n : ⌜m0 ≠ null⌝ $$ []
      · iunfold alarmMemAt at Hm0
        icases EtcdPb.alarmMemRoC_fields m0 _ $$ Hm0 with ⟨%H0, -⟩
        ipureintro; exact H0
      try rw [_root_.decide_eq_false Hm0n]
      (try wp_auto)
      rw [alarmRaise_of_mem _ _ hin]
      iapply HΦ
      iframe Htypes Hm0
      isplitl [Hm Htv Hs]
      · iunfold alarmMapAt
        iexists gm
        iframe Hm
        isplitl [Htv Hs]
        · iunfold alarmSetsAt
          iapply (BigSepM.bigSepM_delete (Φ := fun k t => alarmSetAt (GF := GF) (DFrac.own 1) S k t)
            hlk).2
          isplitl [Htv]
          · iunfold alarmSetAt; iexists im; iframe Htv Hb; ipureintro; exact Hr
          · iexact Hs
        · ipureintro; exact HS
      · ipureintro; intro h; exact absurd hin h

end proof

end EtcdGrove
end Perennial
