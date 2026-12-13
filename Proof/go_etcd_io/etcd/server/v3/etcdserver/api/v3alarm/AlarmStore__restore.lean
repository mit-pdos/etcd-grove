/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__restore.lean`
(prove-ps2-v3alarm, 2026-11-24; until then a trust-boundary axiom): `restore`'s body over schema's alarm
backend, translated with its bodies (`CreateAlarmBucket`, `GetAllAlarms`, `ForceCommit`): the bucket
created (the part idle, one write-back), every alarm read (none: the idle-read law), no record added to
`a.types` (the loop over an empty slice), the commit (the second write-back). Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__restoreObs
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__CreateAlarmBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__GetAllAlarms
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__ForceCommitObs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__addToMap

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]

/-- The set after `restore`'s loop has added the first `n + 1` decoded pairs. -/
theorem alarm_restore_step (ds Sn : AlarmSet) (n : Nat) (x : w64 × w32) (hds : ds.Nodup)
    (hx : ds[n]? = some x) (hSn : Sn.Perm (ds.take n)) :
    (alarmRaise Sn x).Perm (ds.take (n + 1)) := by
  have hnot : x ∉ Sn := fun h => by
    have h' := hSn.mem_iff.1 h
    -- `x` is `ds[n]`, not among the first `n`
    have hd := List.take_append_drop n ds
    have hdrop : ds.drop n = x :: ds.drop (n + 1) := by
      rw [List.drop_eq_getElem_cons (by
        rcases (List.getElem?_eq_some_iff.1 hx) with ⟨hl, -⟩; exact hl)]
      rw [(List.getElem?_eq_some_iff.1 hx).2]
    rw [← hd, hdrop] at hds
    exact (List.nodup_append.1 hds).2.2 x h' x (List.mem_cons_self ..) rfl
  unfold alarmRaise
  rw [if_neg hnot, List.take_add_one, hx, Option.toList_some]
  exact hSn.append_right _

theorem v3alarm.AlarmStore.restore.wp_proof
    (hCAB : schema.alarmBackend.CreateAlarmBucket.spec (GF := GF) (hG := hG))
    (hGAA : schema.alarmBackend.GetAllAlarms.spec (GF := GF) (hG := hG))
    (hFC : schema.alarmBackend.ForceCommit.spec (GF := GF) (hG := hG))
    (hAdd : v3alarm.AlarmStore.addToMap.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.restore.spec (GF := GF) (hG := hG) := by
  intro a abl lg be dq γB P W Pk qo S r tm Sb hS hRB hhas
  wp_start as ⟨Hbe, #Hbb, #Hbl, %Hlgnn, %Hablnn, Htypes, Hm, #HB, Ho, Hwb1, Hwb2, Hpl, Htk, Hrb, %Hr, Hct⟩
  obtain ⟨Hr, hSb⟩ := Hr
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold backend.bkRPool at Hpl
  icases Hpl with ⟨#Hrp, Hpo⟩
  wp_auto
  -- `a.be.CreateAlarmBucket()`: the bucket present, the part idle
  wp_apply (hCAB abl γB P W Pk be qo S r (fun _ => iprop(True)) hS hRB hhas) $$ [$Hspkg $Hbb $HB $Ho $Hwb1 $Hrb]
    as ⟨Ho, Hrb⟩
  · iapply backend.rbUpdS_true
  rw [Hr]
  -- the alarm bucket's idle part apart from the rest
  have hsplit : ∀ n, S n ↔ (n = go!"alarm" ∨ (S n ∧ n ≠ go!"alarm")) := by
    intro n; by_cases hn : n = go!"alarm"
    · subst hn; exact ⟨fun _ => Or.inl rfl, fun _ => hS⟩
    · exact ⟨fun h => Or.inr ⟨h, hn⟩, fun h => h.elim (fun e => absurd e hn) And.left⟩
  ihave Hrb := (backend.rbOwnIn_set γB S _ _ hsplit).1 $$ Hrb
  icases (backend.rbOwnIn_split γB (· = go!"alarm") (fun n => S n ∧ n ≠ go!"alarm") _
    (fun n h1 h2 => h2.2 h1)).1 $$ Hrb with ⟨HrbA, HrbR⟩
  -- `a.be.GetAllAlarms()`: a record per pair of `Sb`, no error
  wp_apply (hGAA abl γB P W Pk (fun _ => iprop(True)) be qo (r.insert go!"alarm" (alarmBk Sb)) Sb hRB hhas
      (by rw [GMap.lookup_insert]; rfl) hSb) $$ [$Hspkg $Hbb $HB $Ho $Hrp $Htk $HrbA $Hct]
    as %ms %err ⟨%Herr, ⟨%ps, %ds, Hms, Hps, %Hds⟩, Ho, Htk, HrbA, Hct⟩
  subst Herr
  have hdsn : ds.Nodup := Hds.symm.nodup_iff.1 hSb
  ihave %Hlen := ownSlice_len ms _ _ $$ Hms
  icases BigSepL2.bigSepL2_length $$ Hps with %Hlen2
  (try wp_auto)
  -- the range over `ms`: each record frozen and added to `a.types`
  ihave IH : iprop(∃ (n : Nat), "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "m" ∷ (∃ y : Loc, m_ptr ↦ y) ∗
      "Hm" ∷ (∃ Sn : AlarmSet, alarmMapAt (GF := GF) (DFrac.own 1) tm Sn ∗ ⌜Sn.Perm (ds.take n)⌝) ∗
      "Hps" ∷ ([∗list] l; x ∈ ps.drop n; ds.drop n, EtcdPb.alarmMemOwnC l (alarmMemOf x)) ∗
      "%Hn" ∷ ⌜n ≤ ps.length⌝) $$ [i m Hm Hps]
  · iexists 0
    simp only [List.drop_zero, List.take_zero]
    iframe i Hps
    isplitl [m]
    · iexists _; iexact m
    isplitl [Hm]
    · iexists []; iframe Hm; ipureintro; simp
    ipureintro; omega
  wp_for IH
  wp_if_destruct
  · icases m with ⟨%y, m⟩
    have Hlt : n < ps.length := by word
    obtain ⟨l, Hl⟩ : ∃ l, ps[n]? = some l := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x, Hx⟩ : ∃ x, ds[n]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
    have hz : sint.Z (W64 (n : Int)) = n := by word
    wp_apply wp_load_slice_index ms (sint.Z (W64 (n : Int))) _ _ l (by word) $$ [Hms] as Hms
    · iframe; ipureintro; rw [hz]; simpa using Hl
    try wp_auto
    rw [List.drop_eq_getElem_cons (by omega : n < ps.length),
      List.drop_eq_getElem_cons (by omega : n < ds.length)]
    rw [(List.getElem?_eq_some_iff.1 Hl).2, (List.getElem?_eq_some_iff.1 Hx).2]
    icases Hps with ⟨Hl1, Hps⟩
    imod alarmMemOwnC_roC l (alarmMemOf x) rfl ⊤ $$ Hl1 with #Hro
    icases Hm with ⟨%Sn, HM, %HSn⟩
    wp_apply (hAdd a (DFrac.own 1) tm Sn l (alarmMemOf x) rfl) $$ [$Hpkg $Htypes $HM $Hro]
      as %m' ⟨Htypes, HM, -, -⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists (n + 1)
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    isplitl [m]
    · iexists _; iexact m
    isplitl [HM]
    · iexists _
      iframe HM
      ipureintro
      exact alarm_restore_step ds Sn n x hdsn Hx HSn
    ipureintro; omega
  · have Hn' : n = ps.length := by word
    subst Hn'
    icases Hm with ⟨%Sn, HM, %HSn⟩
    rw [Hlen2, List.take_length] at HSn
    ihave HM := alarmMapAt_perm (DFrac.own 1) tm (HSn.trans Hds) $$ HM
    (try wp_auto)
    -- `a.be.ForceCommit()`: the value method on the loaded `*abl`
    ihave #Habl : abl ↦□ (go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.mk lg
        (interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be)) $$ []
    · iapply typedPointsto_combine _ _ _ Hablnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe #
    wp_method_call
    (try wp_auto)
    wp_apply (hFC (go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.mk lg
        (interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be)) γB P W Pk (fun _ => iprop(True)) be qo rfl) $$ [$Hspkg $HB $Ho $Hwb2] as Ho
    (try wp_auto)
    ihave Hrb := (backend.rbOwnIn_split γB (· = go!"alarm") (fun n => S n ∧ n ≠ go!"alarm") _
      (fun n h1 h2 => h2.2 h1)).2 $$ [$HrbA $HrbR]
    ihave Hrb := (backend.rbOwnIn_set γB S _ _ hsplit).2 $$ Hrb
    iapply HΦ
    iframe Hbe Htypes HM Ho Htk Hrb Hct
    isplitr
    · ipureintro; rfl
    iunfold backend.bkRPool
    iframe Hrp Hpo

theorem v3alarm.AlarmStore.restore.wp_proofObs
    (hCAB : schema.alarmBackend.CreateAlarmBucket.spec (GF := GF) (hG := hG))
    (hGAA : schema.alarmBackend.GetAllAlarms.spec (GF := GF) (hG := hG))
    (hFC : schema.alarmBackend.ForceCommit.specObs (GF := GF) (hG := hG))
    (hAdd : v3alarm.AlarmStore.addToMap.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.restore.specObs (GF := GF) (hG := hG) := by
  intro a abl lg be dq γB P W Pk qo S r tm Sb Pr Q hS hRB hhas
  wp_start as ⟨Hbe, #Hbb, #Hbl, %Hlgnn, %Hablnn, Htypes, Hm, #HB, Ho, Hwb1, Hwb2, Hpl, Htk, Hrb, %Hr, Hct, Hupd, Hcb⟩
  obtain ⟨Hr, hSb⟩ := Hr
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold backend.bkRPool at Hpl
  icases Hpl with ⟨#Hrp, Hpo⟩
  wp_auto
  -- `a.be.CreateAlarmBucket()`: the bucket present, the part idle
  wp_apply (hCAB abl γB P W Pk be qo S r Pr hS hRB hhas) $$ [$Hspkg $Hbb $HB $Ho $Hwb1 $Hrb $Hupd]
    as ⟨Ho, Hrb⟩
  rw [Hr]
  -- the alarm bucket's idle part apart from the rest
  have hsplit : ∀ n, S n ↔ (n = go!"alarm" ∨ (S n ∧ n ≠ go!"alarm")) := by
    intro n; by_cases hn : n = go!"alarm"
    · subst hn; exact ⟨fun _ => Or.inl rfl, fun _ => hS⟩
    · exact ⟨fun h => Or.inr ⟨h, hn⟩, fun h => h.elim (fun e => absurd e hn) And.left⟩
  ihave Hrb := (backend.rbOwnIn_set γB S _ _ hsplit).1 $$ Hrb
  icases (backend.rbOwnIn_split γB (· = go!"alarm") (fun n => S n ∧ n ≠ go!"alarm") _
    (fun n h1 h2 => h2.2 h1)).1 $$ Hrb with ⟨HrbA, HrbR⟩
  -- `a.be.GetAllAlarms()`: a record per pair of `Sb`, no error
  wp_apply (hGAA abl γB P W Pk Pr be qo (r.insert go!"alarm" (alarmBk Sb)) Sb hRB hhas
      (by rw [GMap.lookup_insert]; rfl) hSb) $$ [$Hspkg $Hbb $HB $Ho $Hrp $Htk $HrbA $Hct]
    as %ms %err ⟨%Herr, ⟨%ps, %ds, Hms, Hps, %Hds⟩, Ho, Htk, HrbA, Hct⟩
  subst Herr
  have hdsn : ds.Nodup := Hds.symm.nodup_iff.1 hSb
  ihave %Hlen := ownSlice_len ms _ _ $$ Hms
  icases BigSepL2.bigSepL2_length $$ Hps with %Hlen2
  (try wp_auto)
  -- the range over `ms`: each record frozen and added to `a.types`
  ihave IH : iprop(∃ (n : Nat), "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "m" ∷ (∃ y : Loc, m_ptr ↦ y) ∗
      "Hm" ∷ (∃ Sn : AlarmSet, alarmMapAt (GF := GF) (DFrac.own 1) tm Sn ∗ ⌜Sn.Perm (ds.take n)⌝) ∗
      "Hps" ∷ ([∗list] l; x ∈ ps.drop n; ds.drop n, EtcdPb.alarmMemOwnC l (alarmMemOf x)) ∗
      "%Hn" ∷ ⌜n ≤ ps.length⌝) $$ [i m Hm Hps]
  · iexists 0
    simp only [List.drop_zero, List.take_zero]
    iframe i Hps
    isplitl [m]
    · iexists _; iexact m
    isplitl [Hm]
    · iexists []; iframe Hm; ipureintro; simp
    ipureintro; omega
  wp_for IH
  wp_if_destruct
  · icases m with ⟨%y, m⟩
    have Hlt : n < ps.length := by word
    obtain ⟨l, Hl⟩ : ∃ l, ps[n]? = some l := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x, Hx⟩ : ∃ x, ds[n]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
    have hz : sint.Z (W64 (n : Int)) = n := by word
    wp_apply wp_load_slice_index ms (sint.Z (W64 (n : Int))) _ _ l (by word) $$ [Hms] as Hms
    · iframe; ipureintro; rw [hz]; simpa using Hl
    try wp_auto
    rw [List.drop_eq_getElem_cons (by omega : n < ps.length),
      List.drop_eq_getElem_cons (by omega : n < ds.length)]
    rw [(List.getElem?_eq_some_iff.1 Hl).2, (List.getElem?_eq_some_iff.1 Hx).2]
    icases Hps with ⟨Hl1, Hps⟩
    imod alarmMemOwnC_roC l (alarmMemOf x) rfl ⊤ $$ Hl1 with #Hro
    icases Hm with ⟨%Sn, HM, %HSn⟩
    wp_apply (hAdd a (DFrac.own 1) tm Sn l (alarmMemOf x) rfl) $$ [$Hpkg $Htypes $HM $Hro]
      as %m' ⟨Htypes, HM, -, -⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists (n + 1)
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    isplitl [m]
    · iexists _; iexact m
    isplitl [HM]
    · iexists _
      iframe HM
      ipureintro
      exact alarm_restore_step ds Sn n x hdsn Hx HSn
    ipureintro; omega
  · have Hn' : n = ps.length := by word
    subst Hn'
    icases Hm with ⟨%Sn, HM, %HSn⟩
    rw [Hlen2, List.take_length] at HSn
    ihave HM := alarmMapAt_perm (DFrac.own 1) tm (HSn.trans Hds) $$ HM
    (try wp_auto)
    -- `a.be.ForceCommit()`: the value method on the loaded `*abl`
    ihave #Habl : abl ↦□ (go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.mk lg
        (interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be)) $$ []
    · iapply typedPointsto_combine _ _ _ Hablnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe #
    wp_method_call
    (try wp_auto)
    ihave Hrb := (backend.rbOwnIn_split γB (· = go!"alarm") (fun n => S n ∧ n ≠ go!"alarm") _
      (fun n h1 h2 => h2.2 h1)).2 $$ [$HrbA $HrbR]
    ihave Hrb := (backend.rbOwnIn_set γB S _ _ hsplit).2 $$ Hrb
    iunfold backend.alarmSyncObs at Hcb
    ihave Hcb := Hcb $$ Hrb
    wp_apply (hFC (go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.mk lg
        (interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be)) γB P W Pk Pr be qo
          iprop(backend.rbOwnIn γB S (r.insert go!"alarm" (alarmBk Sb)) ∗ Q) rfl)
      $$ [$Hspkg $HB $Ho $Hwb2 $Hcb] as ⟨Ho, Hrb, HQ⟩
    (try wp_auto)
    iapply HΦ
    iframe Hbe Htypes HM Ho Htk Hrb HQ Hct
    isplitr
    · ipureintro; rfl
    iunfold backend.bkRPool
    iframe Hrp Hpo

end proof

end EtcdGrove
end Perennial
