/-
Proof of `Spec/go_uber_org/zap/internal/stacktrace/Capture.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Capture
public import Spec.go_uber_org.zap.internal.pool.Pool__Get
public import Perennial.Spec.runtime.Callers
public import Perennial.Spec.runtime.CallersFrames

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
variable [package_sem : go_uber_org.zap.internal.stacktrace.Assumptions]

/-- Slicing the start off an owned slice, and putting it back. -/
private theorem slice_prefix (s : GoSlice) (xs : List w64) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len) :
    (s ↦* xs : IProp GF) ⊢ slice.slice s w64 (W64 0) k ↦* xs.take (sint.nat k) ∗
      (∀ ys : List w64, ⌜ys.length = sint.nat k⌝ -∗ slice.slice s w64 (W64 0) k ↦* ys -∗
        s ↦* (ys ++ xs.drop (sint.nat k))) := by
  iintro Hs
  icases (ownSlice_split_all k s (DFrac.own 1) xs hk).1 $$ Hs with ⟨H1, H2⟩
  iframe H1
  iintro %ys %hy H1
  iapply (ownSlice_trivial_slice s (DFrac.own 1) _).2
  iapply ownSlice_combine k s (DFrac.own 1) ys _ (W64 0) s.len ⟨by rw [hy]; word, by decide, by word, hk.2⟩ $$ H1 H2

theorem zap.stacktrace.Capture.wp_proof
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (wp_Callers : runtime.Callers.spec (GF := GF) (hG := hG))
    (wp_CallersFrames : runtime.CallersFrames.spec (GF := GF) (hG := hG)) :
    zap.stacktrace.Capture.spec (GF := GF) (hG := hG) := by
  intro skip depth hd
  wp_start as -
  ihave #Hi : (∃ p : Loc, typedPointsto (globalAddr zap.internal.stacktrace._stackPool) p DFrac.discard ∗
      zap.internal.pool.isPool (go.GoType.PointerType zap.internal.stacktrace.Stack.ty) p zap.stacktrace.pooledStack : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨%p, #Hsp, #Hpool⟩
  wp_auto
  wp_apply wp_Get _ _ zap.stacktrace.pooledStack $$ [$Hpool] as %st Hs
  unfold zap.stacktrace.pooledStack
  icases Hs with ⟨%v, %xs, Hs, Hst, %Hl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hst
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hst
  try wp_auto
  have hcap : 1 ≤ sint.Z v.storage'.cap := by
    have h1 := Hlen.1; have h2 := Hl.1; have h3 := Hwf.2; have h4 := Hwf.1
    word
  have hlen1 : sint.Z (W64 1) ≤ sint.Z v.storage'.len := by
    have h1 := Hlen.1; have h2 := Hl.1; have h4 := Hwf.1
    word
  rcases hd with rfl | rfl
  · wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 1) ∧
      sint.Z (W64 1) ≤ sint.Z v.storage'.cap from ⟨by decide, by decide, hcap⟩)]
    wp_auto
    icases slice_prefix v.storage' xs (W64 1) ⟨by decide, hlen1⟩ $$ Hst with ⟨H1, Hback⟩
    wp_apply wp_Callers _ _ (xs.take (sint.nat (W64 1))) $$ H1 as %n ⟨%ys, %hy, H1⟩
    have hyl : ys.length = sint.nat (W64 1) := by
      rw [hy.2.2.2.1, List.length_take]; have : sint.nat (W64 1) = 1 := rfl
      omega
    ihave Hst := Hback $$ [] H1
    · ipureintro; exact hyl
    try wp_auto
    have hn : sint.nat n ≤ 1 := by
      have h := hy.2.1; rw [List.length_take] at h
      have : sint.nat (W64 1) = 1 := rfl
      omega
    have hnc : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧
        sint.Z n ≤ sint.Z (v.storage'.cap - W64 0) := by
      refine ⟨by decide, hy.1, ?_⟩
      have h0 := hy.1
      word
    rw [ite_eq_left hnc]
    wp_auto
    wp_apply wp_CallersFrames as %f Hf
    try wp_auto
    iapply HΦ
    unfold zap.ownStack
    iexists _, _
    iframe Hs Hst Hf
    ipureintro
    rw [List.length_append, hyl, List.length_drop]
    have : sint.nat (W64 1) = 1 := rfl
    omega
  · wp_auto
    wp_apply wp_Callers _ _ xs $$ Hst as %n ⟨%ys, %hy, Hst⟩
    try wp_auto
    ihave Hloop : (∃ (sl : GoSlice) (zs : List w64) (k : w64), "pcs" ∷ pcs_ptr ↦ sl ∗ "numFrames" ∷ numFrames_ptr ↦ k ∗
        "Hsl" ∷ sl ↦* zs ∗ "%Hz" ∷ ⌜1 ≤ zs.length ∧ zs.length < 2 ^ 42 ∧ 0 ≤ sint.Z k ∧ sint.nat k ≤ zs.length ∧
          sint.Z k < 2 ^ 40⌝ : IProp GF) $$ [pcs numFrames Hst]
    · iexists _, _, _
      iframe
      ipureintro
      rw [hy.2.2.2.1]
      exact ⟨Hl.1, Hl.2, hy.1, hy.2.1, hy.2.2.1⟩
    wp_for Hloop
    ihave %Hzl := ownSlice_len _ _ _ $$ Hsl
    ihave %Hzw := ownSlice_wf _ _ _ $$ Hsl
    by_cases hk : k = sl.len
    · rw [decide_eq_true hk]; simp only [↓reduceIte]
      try wp_auto
      have hk40 : 0 ≤ sint.Z (sl.len * W64 2) ∧ sint.nat (sl.len * W64 2) = 2 * sint.nat sl.len ∧
          sint.nat sl.len < 2 ^ 40 := by
        have h1 := Hz.2.2.2.2; have h2 := Hzw.1
        rw [hk] at h1
        refine ⟨by word, by word, by word⟩
      wp_apply wp_slice_make2 (V := w64) (sl.len * W64 2) as %sl2 ⟨Hsl2, -⟩
      · ipureintro; exact hk40.1
      try wp_auto
      wp_apply wp_Callers _ _ _ $$ Hsl2 as %n2 ⟨%zs2, %hy2, Hsl2⟩
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      have h3 := hy2.2.2.2.1
      rw [List.length_replicate] at h3
      have h4 := hy2.2.1
      rw [List.length_replicate] at h4
      have h5 := Hz.1; have h6 := Hzl.1
      exact ⟨by omega, by omega, hy2.1, by omega, hy2.2.2.1⟩
    · rw [decide_eq_false hk]; simp only [Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      have hkc : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.cap := by
        have h1 := Hz.2.2.1; have h2 := Hz.2.2.2.1; have h3 := Hzl.1; have h4 := Hzw.1; have h5 := Hzw.2
        exact ⟨by decide, h1, by word⟩
      rw [ite_eq_left hkc]
      wp_auto
      wp_apply wp_CallersFrames as %f Hf
      try wp_auto
      iapply HΦ
      unfold zap.ownStack
      iexists _, _
      iframe Hs Hsl Hf
      ipureintro; exact ⟨Hz.1, Hz.2.1⟩

end proof

end EtcdGrove
end Perennial
