/-
The entry `getCheckedEntry` hands out, reset (p2-su-zap, 2026-12-24; its proof was inline in
`Proof/go_uber_org/zap/Logger__check.lean`), and `CheckedEntry.AddCore` on it.
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreWrites
public import Spec.go_uber_org.zap.internal.pool.Pool__Get
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- An entry of the pool, reset: no hooks and no cores (exclusive). -/
def zapcore.freshEntry (ce : Loc) : IProp GF :=
  iprop(∃ v : zap.zapcore.CheckedEntry, ce ↦ v ∗
    ⌜v.dirty' = false ∧ v.after' = GoInterface.nil ∧ v.ErrorOutput' = GoInterface.nil⌝ ∗
    v.before' ↦* ([] : List GoFunc) ∗ v.cores' ↦* ([] : List GoInterface) ∗
    ownSliceCap GoInterface v.cores' (DFrac.own 1))

/-- A slice's capacity is not negative, given its ownership. -/
theorem zapcore.ownSlice_cap_nonneg {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (s : GoSlice)
    (vs : List V) (dq : DFrac) : (s ↦*{dq} vs : IProp GF) ⊢ ⌜0 ≤ sint.Z s.cap⌝ := by
  iintro Hs
  ihave %Hl := ownSlice_wf s dq vs $$ Hs
  ipureintro; omega

theorem zapcore.wp_getCheckedEntry
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore }}
      (App (Val (@! zap.zapcore.getCheckedEntry)) (Val #()))
    {{ (ce : Loc), RET #ce; ⌜ce ≠ null⌝ ∗ zapcore.freshEntry ce }} := by
  wp_start
  ihave #Hzci := _root_.Perennial.go_uber_org.zap.zapcore.isInit_access $$ Hpkg
  icases Hzci with ⟨-, ⟨%pce, #Hpce, #Hpool⟩⟩
  wp_auto
  wp_apply wp_Get _ pce zapcore.pooledEntry $$ [$Hpool] as %e He
  unfold zapcore.pooledEntry
  icases He with ⟨%v, Hv, ⟨%bs, Hb⟩, ⟨%cs, Hc⟩, Hcap⟩
  try wp_auto
  -- `reset`
  wp_method_call
  wp_call
  try wp_auto
  isimp only at Hv
  ihave %Hcn := ownSlice_len $$ Hc
  rename_i ki
  ihave HI : (∃ (j : w64) (xs : List GoInterface),
      "i" ∷ i_ptr ↦ j ∗ "Hc" ∷ v.cores' ↦* xs ∗
      "%Hj" ∷ ⌜xs.length = sint.nat v.cores'.len ∧ 0 ≤ sint.Z j⌝ : IProp GF) $$ [i Hc]
  · iexists W64 0, cs
    iframe
    ipureintro
    exact ⟨Hcn.1, by decide⟩
  ihave HK : (∃ k : w64, ki ↦ k : IProp GF) $$ [i]
  · iexists _; iexact i
  wp_for HI
  icases HK with ⟨%k, HK⟩
  by_cases Hlt : sint.Z j < sint.Z v.cores'.len
  · rw [decide_eq_true Hlt]; simp only [↓reduceIte]
    have hjl : (sint.Z j).toNat < xs.length := by
      have h4 : sint.nat v.cores'.len = (sint.Z v.cores'.len).toNat := rfl
      have := Hj.1; omega
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.cores'.len := ⟨Hj.2, Hlt⟩
    (try wp_auto)
    (try simp only [hb, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index v.cores' (sint.Z j) xs (DFrac.own 1) (xs[(sint.Z j).toNat]'hjl)
      Hj.2 $$ [Hc] as Hc
    · iframe; ipureintro; exact List.getElem?_eq_getElem hjl
    (try wp_auto)
    (try simp only [hb, _root_.and_self, ↓reduceIte])
    wp_apply (wp_store_slice_index (V := GoInterface) v.cores' (sint.Z j) xs GoInterface.nil) $$ [Hc] as Hc
    · iframe; ipureintro; omega
    (try wp_auto)
    wp_for_post
    iframe
    isplitl [i Hc]
    · iexists j + W64 1, _
      iframe
      ipureintro; constructor
      · rw [List.length_set]; exact Hj.1
      · word
    · iexists _; iexact HK
  · rw [decide_eq_false Hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    ihave %Hccap := zapcore.ownSlice_cap_nonneg $$ Hc
    have hs0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
        sint.Z (W64 0) ≤ sint.Z v.cores'.cap := ⟨by decide, by decide, Hccap⟩
    simp only [hs0, _root_.and_self, ↓reduceIte]
    (try wp_auto)
    isimp only at Hv
    ihave %Hbn := ownSlice_len $$ Hb
    rename_i kb
    ihave HI2 : (∃ (j : w64) (ys : List GoFunc),
        "i" ∷ i_ptr ↦ j ∗ "Hb" ∷ v.before' ↦* ys ∗
        "%Hj" ∷ ⌜ys.length = sint.nat v.before'.len ∧ 0 ≤ sint.Z j⌝ : IProp GF) $$ [i Hb]
    · iexists W64 0, bs
      iframe
      ipureintro
      exact ⟨Hbn.1, by decide⟩
    ihave HK2 : (∃ k : w64, kb ↦ k : IProp GF) $$ [i]
    · iexists _; iexact i
    wp_for HI2
    icases HK2 with ⟨%k2, HK2⟩
    by_cases Hlt2 : sint.Z j < sint.Z v.before'.len
    · rw [decide_eq_true Hlt2]; simp only [↓reduceIte]
      have hjl : (sint.Z j).toNat < ys.length := by
        have h4 : sint.nat v.before'.len = (sint.Z v.before'.len).toNat := rfl
        have := Hj.1; omega
      have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.before'.len := ⟨Hj.2, Hlt2⟩
      (try wp_auto)
      (try simp only [hb, _root_.and_self, ↓reduceIte])
      wp_apply wp_load_slice_index v.before' (sint.Z j) ys (DFrac.own 1) (ys[(sint.Z j).toNat]'hjl)
        Hj.2 $$ [Hb] as Hb
      · iframe; ipureintro; exact List.getElem?_eq_getElem hjl
      (try wp_auto)
      (try simp only [hb, _root_.and_self, ↓reduceIte])
      wp_apply (wp_store_slice_index (V := GoFunc) v.before' (sint.Z j) ys func.nil) $$ [Hb] as Hb
      · iframe; ipureintro; omega
      (try wp_auto)
      wp_for_post
      iframe
      isplitl [i Hb]
      · iexists j + W64 1, _
        iframe
        ipureintro; constructor
        · rw [List.length_set]; exact Hj.1
        · word
      · iexists _; iexact HK2
    · rw [decide_eq_false Hlt2]; simp only [Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      ihave %Hbcap := zapcore.ownSlice_cap_nonneg $$ Hb
      have hs1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
          sint.Z (W64 0) ≤ sint.Z v.before'.cap := ⟨by decide, by decide, Hbcap⟩
      simp only [hs1, _root_.and_self, ↓reduceIte]
      (try wp_auto)
      isimp only at Hv
      ihave %Hen := typedPointsto_not_null _ _ _ $$ Hv
      iapply HΦ
      unfold zapcore.freshEntry
      isplitr
      · ipureintro; exact Hen
      iexists _
      iframe Hv
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      isimp only
      have hz : sint.Z (W64 0) = 0 := rfl
      have hcw := Hcn.2
      have hbw := Hbn.2
      icases (ownSlice_slice (W64 0) (W64 0) v.before' _ ys ⟨by omega, by omega, by omega⟩).1 $$ Hb
        with ⟨-, Hb, -⟩
      icases ownSlice_slice_with_cap (W64 0) (W64 0) v.cores' xs ⟨by omega, by omega, by omega⟩
        $$ [$Hc $Hcap] with ⟨-, Hc, Hcap⟩
      simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
      iframe

theorem zapcore.CheckedEntry.wp_AddCore_nil
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (ent : zap.zapcore.Entry) (core : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ zapcore.coreWrites core }}
      (App (App (Val ((null : Loc) @!! go.GoType.PointerType zap.zapcore.CheckedEntry.ty @!! go!"AddCore"))
        (Val #ent)) (Val #core))
    {{ (ce : Loc), RET #ce; zapcore.loggedEntry ce ent.Message' GoInterface.nil }} := by
  wp_start as #Hw
  wp_auto
  wp_apply zapcore.wp_getCheckedEntry wp_Get $$ Hpkg as %ce ⟨%Hnn, Hce⟩
  unfold zapcore.freshEntry
  icases Hce with ⟨%v, Hv, %hv, Hb, Hc, Hcap⟩
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [core]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append (V := GoInterface) $$ [$Hc $Hcap $Hsl] as %cs' ⟨Hc, Hcap, -⟩
  iapply HΦ
  unfold zapcore.loggedEntry
  iexists _, [core]
  iframe Hv
  isimp only
  simp only [List.nil_append]
  isplitr
  · ipureintro; exact ⟨hv.1, hv.2.1, by simp, by simp⟩
  isplitr
  · ileft; ipureintro; exact hv.2.2
  iframe Hb Hc Hcap
  iapply BigSepL.bigSepL_singleton.2
  iexact Hw

end proof

end EtcdGrove
end Perennial
