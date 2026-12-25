/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/logutil/mergePaths.lean`, over `slices.Compact`'s spec, which has no proof.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.mergePaths
public import Spec.slices.Compact
public import Proof.slices.CompactLemmas
public import Spec.slices.Contains
public import Perennial.Spec.slices.Clone
public import Perennial.Spec.slices.Sort
public import Perennial.Spec.cmp.Less
public import Perennial.Golang.Theory.SliceBounds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]

theorem logutil.mergePaths.wp_proof (wp_Contains : slices.Contains.spec (GF := GF) (hG := hG))
    (wp_Clone : _root_.Perennial.slices.Clone.spec (GF := GF) (hG := hG))
    (wp_Sort : _root_.Perennial.slices.Sort.spec (GF := GF) (hG := hG))
    (wp_Less : _root_.Perennial.cmp.Less.spec (GF := GF) (hG := hG))
    (wp_Compact : slices.Compact.spec (GF := GF) (hG := hG)) :
    logutil.mergePaths.spec (GF := GF) (hG := hG) := by
  intro old dq xs
  wp_start as Hold
  ihave %Hlen := ownSlice_len _ _ _ $$ Hold
  wp_auto
  by_cases h0 : old.len = W64 0
  · rw [decide_eq_true h0]
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, h0]; rfl)
    subst hx
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral _))) (Val (LiteralValueV _)))
    iapply wp_slice_literal_nonnull (V := GoString) (t := go.string) []
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %q %Hnn ⟨Hq, -⟩
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact ⟨fun h => Hnn (congrArg (·.ptr) h), by unfold logutil.mergedPaths; simp⟩
  rw [decide_eq_false h0]
  wp_auto
  wp_apply wp_Contains old dq xs go!"/dev/null" $$ Hold as %b ⟨Hold, %Hb⟩
  rcases Bool.eq_false_or_eq_true b with rfl | rfl
  · have hy : go!"/dev/null" ∈ xs := Hb.1 rfl
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral _))) (Val (LiteralValueV _)))
    iapply wp_slice_literal_nonnull (V := GoString) (t := go.string) [go!"/dev/null"]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %q %Hnn ⟨Hq, -⟩
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact ⟨fun h => Hnn (congrArg (·.ptr) h), by unfold logutil.mergedPaths; rw [ite_eq_left hy]⟩
  have hn : go!"/dev/null" ∉ xs := fun h => absurd (Hb.2 h) (by decide)
  wp_auto
  wp_apply wp_Clone old dq xs $$ Hold as %dup ⟨Hold, Hdup, -, %Hnil⟩
  ihave ⟨Hdup, %Hmax⟩ : (dup ↦* xs ∗ ⌜(xs.length : Int) < maxAddr⌝ : IProp GF) $$ [Hdup]
  · ihave %H := ownSlice_string_length_lt_maxAddr _ _ $$ Hdup
    iframe; ipureintro; exact H
  wp_apply wp_Sort go.GoStringLt dup xs _root_.Perennial.slices.StrictWeakOrder_goStringLt $$ [Hdup] as %zs ⟨Hdup, %Hperm, %Hsorted⟩
  · iframe Hdup
    isplit
    · ipureintro; unfold maxAddr at Hmax; omega
    · iapply _root_.Perennial.slices.lessImplements_string_of wp_Less
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hdup
  ihave %Hdl := ownSlice_len _ _ _ $$ Hdup
  wp_apply wp_Compact dup zs $$ Hdup as Hdup
  have hle := slices.compact_length_le zs
  have hk : 0 ≤ sint.Z (W64 (slices.compact zs).length) ∧ sint.Z (W64 (slices.compact zs).length) ≤ sint.Z dup.len := by
    constructor <;> word
  have hkn : sint.nat (W64 (slices.compact zs).length) = (slices.compact zs).length := by word
  icases (ownSlice_split_all (W64 (slices.compact zs).length) dup (DFrac.own 1) _ hk).1 $$ Hdup with ⟨Hs, -⟩
  rw [hkn, List.take_left, show slice.slice dup GoString (W64 0) (W64 (slices.compact zs).length) =
    slice.mk dup.ptr (W64 (slices.compact zs).length) dup.cap by
      simp only [slice.slice, sliceIndexRef]
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
      congr 1 <;> word]
  iapply HΦ $$ %_ %(slices.compact zs)
  iframe Hold Hs
  ipureintro
  constructor
  · intro h
    have hp : dup.ptr = null := congrArg (·.ptr) h
    have hc : dup.cap = W64 0 := congrArg (·.cap) h
    refine h0 (congrArg (·.len) (Hnil.1 (?_ : dup = slice.nil)))
    have hl : dup.len = W64 0 := by rw [hc] at Hwf; word
    cases dup
    simp only at hp hc hl
    subst hp hc hl
    rfl
  · unfold logutil.mergedPaths
    rw [ite_eq_right hn]
    refine ⟨fun p => (slices.mem_compact p zs).trans Hperm.mem_iff.symm, slices.compact_pairwise zs ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact Hsorted i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij

end proof

end EtcdGrove
end Perennial
