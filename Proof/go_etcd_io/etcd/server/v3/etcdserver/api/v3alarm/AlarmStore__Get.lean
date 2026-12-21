/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__Get.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]

instance (priority := high) alarmStore_typeRepr_u :
    TypeRepr v3alarm.AlarmStore.underlying v3alarm.AlarmStore :=
  go.type_repr_underlying (u := v3alarm.AlarmStore.underlying)

/-- What `Get` accumulates in its result `ret`: some owned slice, each element a frozen alarm of some pair
(`alarmMemAt`, from the lock's half of the sets). -/
def alarmRet (ret : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (l : List Loc), ret ↦ sl ∗ sl ↦* l ∗
    ownSliceCap Loc sl (DFrac.own 1) ∗ [∗list] p ∈ l, ∃ (j : w64) (k : w32), alarmMemAt p j k)

theorem alarmRet_nil (ret : Loc) : ret ↦ (zero_val GoSlice) ⊢ alarmRet (GF := GF) ret := by
  iintro Hr
  iunfold alarmRet
  iexists slice.nil, []
  iframe Hr
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  · iapply BigSepL.bigSepL_nil.2; iempintro

/-- What `Get` accumulates in its result `ret`, with the user's half: an owned slice of the alarms of the
pairs `l`, in order. -/
def alarmRetS (ret : Loc) (l : AlarmSet) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc), ret ↦ sl ∗ sl ↦* ps ∗ ownSliceCap Loc sl (DFrac.own 1) ∗
    [∗list] p; x ∈ ps; l, alarmMemAt p x.1 x.2)

theorem alarmRetS_nil (ret : Loc) : ret ↦ (zero_val GoSlice) ⊢ alarmRetS (GF := GF) ret [] := by
  iintro Hr
  iunfold alarmRetS
  iexists slice.nil, []
  iframe Hr
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  · iapply BigSepL2.bigSepL2_nil.2; iempintro

theorem alarm_take_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : l[n]? = some x) :
    l.take (n + 1) = l.take n ++ [x] := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    cases n with
    | zero => simp at h; subst h; simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, ih n h, List.cons_append]

theorem alarm_not_mem_take {α : Type} (l : List α) (hl : l.Nodup) (n : Nat) (x : α)
    (h : l[n]? = some x) : x ∉ l.take n := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.mem_cons, not_or]
      refine ⟨?_, ih hl.2 n h⟩
      rintro rfl
      exact hl.1 (List.mem_of_getElem? h)

/-- A step of `Get`'s accumulation: a pair not yet there appended. -/
theorem alarm_acc_step (l : AlarmSet) (R : w64 × w32 → Prop) (x : w64 × w32)
    (hl : l.Nodup ∧ ∀ p, p ∈ l ↔ R p) (hx : ¬ R x) :
    (l ++ [x]).Nodup ∧ ∀ p, p ∈ l ++ [x] ↔ R p ∨ p = x := by
  refine ⟨List.nodup_append.2 ⟨hl.1, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩, ?_⟩
  · intro a ha b hb e
    rw [List.mem_singleton] at hb
    subst hb; subst e
    exact hx ((hl.2 _).1 ha)
  · intro p
    rw [List.mem_append, List.mem_singleton, hl.2]

theorem v3alarm.AlarmStore.Get.wp_proof :
    v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG) := by
  intro a aty ob
  cases ob with
  | none =>
    wp_start as ⟨#Ha, -⟩
    iunfold isAlarmStore at Ha
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    wp_auto
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    icases Ha with ⟨%γHa, #Ha⟩
    wp_apply sync.Mutex.wp_Lock $$ [$Ha] as ⟨Hlocked, HR⟩
    iunfold alarmLockInv at HR
    icases HR with ⟨%tm, %S1, %ab, Htypes, HM, Hbe⟩
    iunfold alarmMapAt at HM
    icases HM with ⟨%gm, Hm, Hin, %HS⟩
    iunfold alarmSetsAt at Hin
    ihave Hret := alarmRet_nil ret_ptr $$ ret
    (try wp_auto)
    wp_if_destruct
    · -- every type
      (try wp_func_lits)
      (try wp_auto)
      wp_bind (App (App (Val (map.forRange _ _)) _) _)
      iapply wp_map_for_range (fun (_keys : List w32) (_i : Int) => iprop(alarmRet ret_ptr ∗
          (∃ x : GoMap, t_ptr ↦ x) ∗ [∗map] k ↦ t ∈ gm, alarmSetAt (DFrac.own (1 : Qp).half) S1 k t)) $$ Hm
      iintro %keys %_
      isplitl [Hret t Hin]
      · iframe Hret Hin; iexists _; iframe t
      isplitr
      · imodintro
        iintro %i %key %tv ⟨%Hkey, %Htv⟩ ⟨Hret, ⟨%x, Ht⟩, Hin⟩
        (try wp_auto)
        icases (BigSepM.bigSepM_lookup_acc (Φ := fun k t =>
            alarmSetAt (GF := GF) (DFrac.own (1 : Qp).half) S1 k t) Htv).1 $$ Hin with ⟨Hst, Hback⟩
        iunfold alarmSetAt at Hst
        icases Hst with ⟨%im, Him, %Hr, #Hims⟩
        (try wp_func_lits)
        (try wp_auto)
        wp_bind (App (App (Val (map.forRange _ _)) _) _)
        iapply wp_map_for_range (fun (_keys : List w64) (_i : Int) => iprop(alarmRet ret_ptr ∗
            (∃ x : Loc, m_ptr ↦ x))) $$ Him
        iintro %keys' %_
        isplitl [Hret m]
        · iframe Hret; iexists _; iframe m
        isplitr
        · imodintro
          iintro %i' %j %vv ⟨%Hj, %Hvv⟩ ⟨Hret, %x, Hmp⟩
          (try wp_auto)
          iunfold alarmRet at Hret
          icases Hret with ⟨%sl, %l, Hret, Hsl, Hcap, Hps⟩
          (try wp_auto)
          wp_apply wp_slice_literal (V := Loc) [vv]
          isplitr
          · ipureintro; rfl
          iintro %sl2 ⟨Hsl2, -⟩
          (try wp_auto)
          wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
          (try wp_auto)
          icases (BigSepM.bigSepM_lookup_acc (Φ := fun (j : w64) (x : Loc) =>
            alarmMemAt (GF := GF) x j key) Hvv).1 $$ Hims with ⟨#Hvm, -⟩
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          isplitl [Hret Hsl Hcap Hps]
          · iunfold alarmRet; iexists sl3, l ++ [vv]; iframe Hret Hsl Hcap
            iapply BigSepL.bigSepL_snoc.2
            iframe Hps
            iexists j, key; iexact Hvm
          · iexists vv; iframe
        iintro ⟨Hret, Hmp⟩ Him
        (try wp_auto)
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hret
        isplitl [Ht]
        · iexists _; iframe Ht
        iapply Hback
        iunfold alarmSetAt
        iexists im; iframe Him Hims; ipureintro; exact Hr
      iintro ⟨Hret, -, Hin⟩ Hm
      (try wp_auto)
      iunfold alarmRet at Hret
      icases Hret with ⟨%sl, %l, Hret, Hsl, Hcap, Hps⟩
      (try wp_auto)
      wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Hbe]
      · inext
        iunfold alarmLockInv
        iexists tm, S1, ab
        iframe
        iunfold alarmMapAt; iexists gm; iframe Hm
        isplitl [Hin]
        · iunfold alarmSetsAt; iexact Hin
        ipureintro; exact HS
      (try wp_auto)
      iapply HΦ
      iexists l; iframe Hsl Hps
    · -- one type: its set, if any
      (try wp_auto)
      wp_apply (wp_map_lookup1 (K := w32) (V := GoMap) _ _ tm gm aty) $$ [$Hm] as Hm
      (try wp_func_lits)
      (try wp_auto)
      cases hlk : gm !! aty with
      | none =>
        simp only [Option.getD_none]
        rw [show (zero_val GoMap : GoMap) = map.nil from rfl]
        (try wp_auto)
        iunfold alarmRet at Hret
        icases Hret with ⟨%sl, %l, Hret, Hsl, Hcap, Hps⟩
        (try wp_auto)
        wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hin Hbe]
        · inext
          iunfold alarmLockInv
          iexists tm, S1, ab
          iframe
          iunfold alarmMapAt; iexists gm; iframe Hm
          isplitl [Hin]
          · iunfold alarmSetsAt; iexact Hin
          ipureintro; exact HS
        (try wp_auto)
        iapply HΦ
        iexists l; iframe Hsl Hps
      | some tv =>
        simp only [Option.getD_some]
        icases (BigSepM.bigSepM_lookup_acc (Φ := fun k t =>
            alarmSetAt (GF := GF) (DFrac.own (1 : Qp).half) S1 k t) hlk).1 $$ Hin with ⟨Hst, Hback⟩
        iunfold alarmSetAt at Hst
        icases Hst with ⟨%im, Him, %Hr, #Hims⟩
        wp_bind (App (App (Val (map.forRange _ _)) _) _)
        iapply wp_map_for_range (fun (_keys : List w64) (_i : Int) => iprop(alarmRet ret_ptr ∗
            (∃ x : Loc, m_ptr ↦ x))) $$ Him
        iintro %keys' %_
        isplitl [Hret m]
        · iframe Hret; iexists _; iframe m
        isplitr
        · imodintro
          iintro %i' %j %vv ⟨%Hj, %Hvv⟩ ⟨Hret, %x, Hmp⟩
          (try wp_auto)
          iunfold alarmRet at Hret
          icases Hret with ⟨%sl, %l, Hret, Hsl, Hcap, Hps⟩
          (try wp_auto)
          wp_apply wp_slice_literal (V := Loc) [vv]
          isplitr
          · ipureintro; rfl
          iintro %sl2 ⟨Hsl2, -⟩
          (try wp_auto)
          wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
          (try wp_auto)
          icases (BigSepM.bigSepM_lookup_acc (Φ := fun (j : w64) (x : Loc) =>
            alarmMemAt (GF := GF) x j aty) Hvv).1 $$ Hims with ⟨#Hvm, -⟩
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          isplitl [Hret Hsl Hcap Hps]
          · iunfold alarmRet; iexists sl3, l ++ [vv]; iframe Hret Hsl Hcap
            iapply BigSepL.bigSepL_snoc.2
            iframe Hps
            iexists j, aty; iexact Hvm
          · iexists vv; iframe
        iintro ⟨Hret, Hmp⟩ Him
        (try wp_auto)
        iunfold alarmRet at Hret
        icases Hret with ⟨%sl, %l, Hret, Hsl, Hcap, Hps⟩
        (try wp_auto)
        wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hback Him Hbe]
        · inext
          iunfold alarmLockInv
          iexists tm, S1, ab
          iframe
          iunfold alarmMapAt; iexists gm; iframe Hm
          isplitl [Hback Him]
          · iunfold alarmSetsAt
            iapply Hback
            iunfold alarmSetAt
            iexists im; iframe Him Hims; ipureintro; exact Hr
          ipureintro; exact HS
        (try wp_auto)
        iapply HΦ
        iexists l; iframe Hsl Hps
  | some bS =>
    obtain ⟨be, S⟩ := bS
    -- (#89 step 4) the alarms of `S` of the type, each from its set
    wp_start as ⟨#Ha, Hon⟩
    iunfold isAlarmStore at Ha
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    wp_auto
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    icases Ha with ⟨%γHa, #Ha⟩
    wp_apply sync.Mutex.wp_Lock $$ [$Ha] as ⟨Hlocked, HR⟩
    iunfold alarmLockInv at HR
    icases HR with ⟨%tm, %S1, %ab, Htypes, Hm, Hbe⟩
    iunfold alarmSt at Hon
    icases Hon with ⟨%abl, %lg, %tm', %Hlg, Hbe', #Hb, #Hl, Htypes', Hm'⟩
    icombine Htypes Htypes' gives %Htm
    subst Htm
    icases alarmMapAt_join tm S S1 $$ [Hm' Hm] with ⟨HM, -⟩
    · iframe Hm Hm'
    iunfold alarmMapAt at HM
    icases HM with ⟨%gm, Hm, Hs, %HS⟩
    ihave Hret := alarmRetS_nil ret_ptr $$ ret
    (try wp_auto)
    wp_if_destruct
    · -- every type
      (try wp_func_lits)
      (try wp_auto)
      wp_bind (App (App (Val (map.forRange _ _)) _) _)
      iapply wp_map_for_range (fun (keys : List w32) (i : Int) => iprop(⌜0 ≤ i⌝ ∗
          (∃ l : AlarmSet, alarmRetS ret_ptr l ∗
            ⌜l.Nodup ∧ ∀ p, p ∈ l ↔ p ∈ S ∧ p.2 ∈ keys.take i.toNat⌝) ∗
          (∃ x : GoMap, t_ptr ↦ x) ∗ alarmSetsAt (GF := GF) (DFrac.own 1) gm S)) $$ Hm
      iintro %keys %Hkeys
      isplitl [Hret t Hs]
      · iframe Hs
        isplitr
        · ipureintro; omega
        isplitl [Hret]
        · iexists []; iframe Hret; ipureintro; simp
        · iexists _; iframe t
      isplitr
      · imodintro
        iintro %i %key %tv ⟨%Hkey, %Htv⟩ ⟨%Hi0, ⟨%l, Hret, %Hl⟩, ⟨%x, Ht⟩, Hs⟩
        (try wp_auto)
        iunfold alarmSetsAt at Hs
        icases (BigSepM.bigSepM_lookup_acc (Φ := fun k t =>
            alarmSetAt (GF := GF) (DFrac.own 1) S k t) Htv).1 $$ Hs with ⟨Hst, Hback⟩
        iunfold alarmSetAt at Hst
        icases Hst with ⟨%im, Him, %Hr, #Hims⟩
        (try wp_func_lits)
        (try wp_auto)
        wp_bind (App (App (Val (map.forRange _ _)) _) _)
        iapply wp_map_for_range (fun (keys' : List w64) (i' : Int) => iprop(⌜0 ≤ i'⌝ ∗
            (∃ l' : AlarmSet, alarmRetS ret_ptr l' ∗ ⌜l'.Nodup ∧ ∀ p, p ∈ l' ↔
              (p ∈ S ∧ p.2 ∈ keys.take i.toNat) ∨ (p.2 = key ∧ p.1 ∈ keys'.take i'.toNat)⌝) ∗
            (∃ x : Loc, m_ptr ↦ x))) $$ Him
        iintro %keys' %Hkeys'
        isplitl [Hret m]
        · isplitr
          · ipureintro; omega
          isplitl [Hret]
          · iexists l; iframe Hret; ipureintro
            refine ⟨Hl.1, fun p => ?_⟩
            rw [Hl.2]; simp
          · iexists _; iframe m
        isplitr
        · imodintro
          iintro %i' %j %vv ⟨%Hj, %Hvv⟩ ⟨%Hi0', ⟨%l', Hret, %Hl'⟩, %y, Hmp⟩
          (try wp_auto)
          iunfold alarmRetS at Hret
          icases Hret with ⟨%sl, %ps, Hret, Hsl, Hcap, Hps⟩
          (try wp_auto)
          wp_apply wp_slice_literal (V := Loc) [vv]
          isplitr
          · ipureintro; rfl
          iintro %sl2 ⟨Hsl2, -⟩
          (try wp_auto)
          wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
          (try wp_auto)
          icases (BigSepM.bigSepM_lookup_acc (Φ := fun (j : w64) (x : Loc) =>
            alarmMemAt (GF := GF) x j key) Hvv).1 $$ Hims with ⟨#Hvm, -⟩
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          isplitr
          · ipureintro; omega
          isplitl [Hret Hsl Hcap Hps]
          · iexists l' ++ [(j, key)]
            isplitl
            · iunfold alarmRetS; iexists sl3, ps ++ [vv]; iframe Hret Hsl Hcap
              iapply BigSepL2.bigSepL2_snoc.2
              iframe Hps Hvm
            · ipureintro
              have hstep := alarm_acc_step l' _ (j, key) Hl' (by
                rintro (⟨-, h⟩ | ⟨-, h⟩)
                · exact alarm_not_mem_take keys Hkeys.2.2 _ key Hkey h
                · exact alarm_not_mem_take keys' Hkeys'.2.2 _ j Hj h)
              refine ⟨hstep.1, fun p => ?_⟩
              rw [hstep.2, show (i' + 1).toNat = i'.toNat + 1 by omega,
                alarm_take_succ keys' _ j Hj]
              rcases p with ⟨p1, p2⟩
              simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
                · exact Or.inl h
                · exact Or.inr ⟨h1, Or.inl h2⟩
                · exact Or.inr ⟨h2, Or.inr h1⟩
              · rintro (h | ⟨h1, h2 | h2⟩)
                · exact Or.inl (Or.inl h)
                · exact Or.inl (Or.inr ⟨h1, h2⟩)
                · exact Or.inr ⟨h2, h1⟩
          · iexists vv; iframe
        iintro ⟨%Hi0', ⟨%l', Hret, %Hl'⟩, Hmp⟩ Him
        (try wp_auto)
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        isplitr
        · ipureintro; omega
        isplitl [Hret]
        · iexists l'; iframe Hret; ipureintro
          refine ⟨Hl'.1, fun p => ?_⟩
          rw [Hl'.2, show (i + 1).toNat = i.toNat + 1 by omega, alarm_take_succ keys _ key Hkey,
            show ((GMap.size im : Nat) : Int).toNat = keys'.length by rw [Hkeys'.2.1]; simp,
            List.take_length, Hkeys'.1, Hr]
          rcases p with ⟨p1, p2⟩
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
            · exact ⟨h1, Or.inl h2⟩
            · exact ⟨h, Or.inr rfl⟩
          · rintro ⟨h1, h2 | rfl⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨rfl, h1⟩
        isplitl [Ht]
        · iexists _; iframe Ht
        iunfold alarmSetsAt
        iapply Hback
        iunfold alarmSetAt
        iexists im; iframe Him Hims; ipureintro; exact Hr
      iintro ⟨%Hi0, ⟨%l, Hret, %Hl⟩, -, Hs⟩ Hm
      (try wp_auto)
      iunfold alarmRetS at Hret
      icases Hret with ⟨%sl, %ps, Hret, Hsl, Hcap, Hps⟩
      (try wp_auto)
      ihave HM : alarmMapAt (GF := GF) (DFrac.own 1) tm S $$ [Hm Hs]
      · iunfold alarmMapAt; iexists gm; iframe Hm Hs; ipureintro; exact HS
      icases alarmMapAt_split tm S $$ HM with ⟨Hm, Hm'⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
      · inext
        iunfold alarmLockInv
        iexists tm, S, ab
        iframe
      (try wp_auto)
      iapply HΦ
      isplitl [Hbe' Htypes' Hm']
      · iunfold alarmSt; iexists abl, lg, tm; iframe; iframe #
        ipureintro; exact Hlg
      iexists ps, l
      iframe Hsl Hps
      ipureintro
      apply alarmSet_perm_of_mem Hl.1
      · unfold alarmGetOf; rw [if_pos (show (W32 0 : w32) = 0 from rfl)]; exact HS.1
      · intro p
        unfold alarmGetOf; rw [if_pos (show (W32 0 : w32) = 0 from rfl), Hl.2,
          show ((GMap.size gm : Nat) : Int).toNat = keys.length by rw [Hkeys.2.1]; simp,
          List.take_length, Hkeys.1]
        exact ⟨And.left, fun h => ⟨h, HS.2 p h⟩⟩
    · -- one type: its set, if any
      (try wp_auto)
      wp_apply (wp_map_lookup1 (K := w32) (V := GoMap) _ _ tm gm aty) $$ [$Hm] as Hm
      (try wp_func_lits)
      (try wp_auto)
      cases hlk : gm !! aty with
      | none =>
        have hnoty : ∀ j, (j, aty) ∉ S := fun j h => by
          have := HS.2 _ h
          simp only at this
          rw [hlk] at this
          cases this
        simp only [Option.getD_none]
        rw [show (zero_val GoMap : GoMap) = map.nil from rfl]
        (try wp_auto)
        iunfold alarmRetS at Hret
        icases Hret with ⟨%sl, %ps, Hret, Hsl, Hcap, Hps⟩
        (try wp_auto)
        ihave HM : alarmMapAt (GF := GF) (DFrac.own 1) tm S $$ [Hm Hs]
        · iunfold alarmMapAt; iexists gm; iframe Hm Hs; ipureintro; exact HS
        icases alarmMapAt_split tm S $$ HM with ⟨Hm, Hm'⟩
        wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
        · inext
          iunfold alarmLockInv
          iexists tm, S, ab
          iframe
        (try wp_auto)
        iapply HΦ
        isplitl [Hbe' Htypes' Hm']
        · iunfold alarmSt; iexists abl, lg, tm; iframe; iframe #
          ipureintro; exact Hlg
        iexists ps, []
        iframe Hsl Hps
        ipureintro
        unfold alarmGetOf
        rw [if_neg (show ¬ aty = 0 from Hif)]
        rw [List.filter_eq_nil_iff.2]
        intro p hp
        rcases p with ⟨p1, p2⟩
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hnoty p1 hp
      | some tv =>
        simp only [Option.getD_some]
        iunfold alarmSetsAt at Hs
        icases (BigSepM.bigSepM_lookup_acc (Φ := fun k t =>
            alarmSetAt (GF := GF) (DFrac.own 1) S k t) hlk).1 $$ Hs with ⟨Hst, Hback⟩
        iunfold alarmSetAt at Hst
        icases Hst with ⟨%im, Him, %Hr, #Hims⟩
        wp_bind (App (App (Val (map.forRange _ _)) _) _)
        iapply wp_map_for_range (fun (keys' : List w64) (i' : Int) => iprop(⌜0 ≤ i'⌝ ∗
            (∃ l' : AlarmSet, alarmRetS ret_ptr l' ∗ ⌜l'.Nodup ∧ ∀ p, p ∈ l' ↔
              (p.2 = aty ∧ p.1 ∈ keys'.take i'.toNat)⌝) ∗
            (∃ x : Loc, m_ptr ↦ x))) $$ Him
        iintro %keys' %Hkeys'
        isplitl [Hret m]
        · isplitr
          · ipureintro; omega
          isplitl [Hret]
          · iexists []; iframe Hret; ipureintro; simp
          · iexists _; iframe m
        isplitr
        · imodintro
          iintro %i' %j %vv ⟨%Hj, %Hvv⟩ ⟨%Hi0', ⟨%l', Hret, %Hl'⟩, %y, Hmp⟩
          (try wp_auto)
          iunfold alarmRetS at Hret
          icases Hret with ⟨%sl, %ps, Hret, Hsl, Hcap, Hps⟩
          (try wp_auto)
          wp_apply wp_slice_literal (V := Loc) [vv]
          isplitr
          · ipureintro; rfl
          iintro %sl2 ⟨Hsl2, -⟩
          (try wp_auto)
          wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
          (try wp_auto)
          icases (BigSepM.bigSepM_lookup_acc (Φ := fun (j : w64) (x : Loc) =>
            alarmMemAt (GF := GF) x j aty) Hvv).1 $$ Hims with ⟨#Hvm, -⟩
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          isplitr
          · ipureintro; omega
          isplitl [Hret Hsl Hcap Hps]
          · iexists l' ++ [(j, aty)]
            isplitl
            · iunfold alarmRetS; iexists sl3, ps ++ [vv]; iframe Hret Hsl Hcap
              iapply BigSepL2.bigSepL2_snoc.2
              iframe Hps Hvm
            · ipureintro
              have hstep := alarm_acc_step l' _ (j, aty) Hl' (by
                rintro ⟨-, h⟩
                exact alarm_not_mem_take keys' Hkeys'.2.2 _ j Hj h)
              refine ⟨hstep.1, fun p => ?_⟩
              rw [hstep.2, show (i' + 1).toNat = i'.toNat + 1 by omega,
                alarm_take_succ keys' _ j Hj]
              rcases p with ⟨p1, p2⟩
              simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h1, Or.inl h2⟩
                · exact ⟨h2, Or.inr h1⟩
              · rintro ⟨h1, h2 | h2⟩
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
          · iexists vv; iframe
        iintro ⟨%Hi0', ⟨%l', Hret, %Hl'⟩, Hmp⟩ Him
        (try wp_auto)
        iunfold alarmRetS at Hret
        icases Hret with ⟨%sl, %ps, Hret, Hsl, Hcap, Hps⟩
        (try wp_auto)
        ihave Hs : alarmSetsAt (GF := GF) (DFrac.own 1) gm S $$ [Hback Him]
        · iunfold alarmSetsAt
          iapply Hback
          iunfold alarmSetAt
          iexists im; iframe Him Hims; ipureintro; exact Hr
        ihave HM : alarmMapAt (GF := GF) (DFrac.own 1) tm S $$ [Hm Hs]
        · iunfold alarmMapAt; iexists gm; iframe Hm Hs; ipureintro; exact HS
        icases alarmMapAt_split tm S $$ HM with ⟨Hm, Hm'⟩
        wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm Hbe]
        · inext
          iunfold alarmLockInv
          iexists tm, S, ab
          iframe
        (try wp_auto)
        iapply HΦ
        isplitl [Hbe' Htypes' Hm']
        · iunfold alarmSt; iexists abl, lg, tm; iframe; iframe #
          ipureintro; exact Hlg
        iexists ps, l'
        iframe Hsl Hps
        ipureintro
        apply alarmSet_perm_of_mem Hl'.1
        · unfold alarmGetOf; rw [if_neg (show ¬ aty = 0 from Hif)]; exact HS.1.filter _
        · intro p
          unfold alarmGetOf
          rw [if_neg (show ¬ aty = 0 from Hif), Hl'.2,
            show ((GMap.size im : Nat) : Int).toNat = keys'.length by rw [Hkeys'.2.1]; simp,
            List.take_length, Hkeys'.1, Hr]
          rcases p with ⟨p1, p2⟩
          simp only [List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
          · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩

end proof

end EtcdGrove
end Perennial
