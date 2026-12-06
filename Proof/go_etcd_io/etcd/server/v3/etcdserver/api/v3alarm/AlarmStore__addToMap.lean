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

theorem v3alarm.AlarmStore.addToMap.wp_proof :
    v3alarm.AlarmStore.addToMap.spec (GF := GF) (hG := hG) := by
  intro a dq tm gm m
  wp_start as ⟨Htypes, Hm, Hin, #Hok⟩
  ihave #Hok0 : alarmMemOk (GF := GF) m $$ [Hok]
  · iexact Hok
  iunfold alarmMemOk at Hok
  icases Hok with ⟨%c, #Hro, %Huf⟩
  icases EtcdPb.alarmMemRoC_fields m c $$ Hro with ⟨%Hmn, #Hid, #Hat⟩
  wp_auto
  wp_apply (wp_map_lookup1 (K := w32) (V := GoMap) _ _ tm gm c.alarm) $$ [$Hm] as Hm
  (try wp_auto)
  cases hlk : gm !! c.alarm with
  | none =>
    -- no set of this type: made, and put in `a.types`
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
    iapply HΦ
    iexists _
    iframe Htypes Hm Hok0
    iapply (BigSepM.bigSepM_insert (Φ := fun (_k : w32) (t : GoMap) =>
      iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)) hlk).2
    iframe Hin
    iexists _
    iframe Htv
    iapply (BigSepM.bigSepM_insert (Φ := fun (_j : w64) (x : Loc) => alarmMemOk (GF := GF) x)
      (GMap.lookup_empty c.memberID)).2
    iframe Hok0
    iapply BigSepM.bigSepM_empty.2; iempintro
  | some tv =>
    -- the set of this type
    simp only [Option.getD_some]
    icases (BigSepM.bigSepM_insert_acc (Φ := fun (_k : w32) (t : GoMap) =>
        iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)) hlk) $$ Hin
      with ⟨⟨%im, Htv, Hims⟩, Hback⟩
    ihave %Htvn := ownMap_not_nil _ _ _ $$ Htv
    try rw [_root_.decide_eq_false Htvn]
    (try wp_auto)
    wp_apply (wp_map_lookup1 (K := w64) (V := Loc) _ _ tv im c.memberID) $$ [$Htv] as Htv
    cases hj : im !! c.memberID with
    | none =>
      -- not there: added
      simp only [Option.getD_none]
      try rw [show (zero_val Loc) = null from rfl, _root_.decide_eq_true rfl]
      (try wp_auto)
      wp_apply (wp_mapInsert (K := w64) (V := Loc) _ tv im c.memberID m) $$ [$Htv] as Htv
      (try wp_auto)
      ihave Hin : [∗map] _k ↦ t ∈ <[c.alarm := tv]> gm,
          iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)
        $$ [Hback Htv Hims]
      · iapply Hback
        iexists _
        iframe Htv
        iapply (BigSepM.bigSepM_insert (Φ := fun (_j : w64) (x : Loc) => alarmMemOk (GF := GF) x) hj).2
        iframe Hok0 Hims
      rw [GMap.insert_id _ _ _ hlk]
      iapply HΦ
      iexists _
      iframe Htypes Hm Hok0 Hin
    | some m0 =>
      -- there: returned
      simp only [Option.getD_some]
      icases (BigSepM.bigSepM_lookup_acc (Φ := fun (_j : w64) (x : Loc) => alarmMemOk (GF := GF) x)
        hj).1 $$ Hims with ⟨#Hok1, Hims⟩
      ihave Hims := Hims $$ Hok1
      ihave %Hm0 : ⌜m0 ≠ null⌝ $$ [Hok1]
      · iunfold alarmMemOk at Hok1
        icases Hok1 with ⟨%c0, #Hro0, -⟩
        icases EtcdPb.alarmMemRoC_fields m0 c0 $$ Hro0 with ⟨%H0, -⟩
        ipureintro; exact H0
      try rw [_root_.decide_eq_false Hm0]
      (try wp_auto)
      ihave Hin : [∗map] _k ↦ t ∈ <[c.alarm := tv]> gm,
          iprop(∃ im : GMap w64 Loc, t ↦$ im ∗ [∗map] _j ↦ x ∈ im, alarmMemOk (GF := GF) x)
        $$ [Hback Htv Hims]
      · iapply Hback
        iexists _
        iframe Htv Hims
      rw [GMap.insert_id _ _ _ hlk]
      iapply HΦ
      iexists _
      iframe Htypes Hm Hok1 Hin

end proof

end EtcdGrove
end Perennial
