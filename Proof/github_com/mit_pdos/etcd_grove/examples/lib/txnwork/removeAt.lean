/-
Lean-first (no Rocq counterpart).

The proof of `removeAt`: the two subslices appended (as `linkv`'s).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.removeAt

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- The inputs after the first, with their models. -/
theorem inOwn_drop1 (xs : List Input) (ms : List InM) :
    ([∗list] x;m ∈ xs;ms, inOwn (GF := GF) x m) ⊢ [∗list] x;m ∈ xs.drop 1;ms.drop 1, inOwn (GF := GF) x m := by
  iintro H
  ihave %h := BigSepL2.bigSepL2_length $$ H
  cases xs <;> cases ms
  · simp only [List.drop_nil]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  · simp at h
  · simp at h
  · simp only [List.drop_succ_cons, List.drop_zero]
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨-, H⟩
    iexact H

theorem removeAt.wp_proof : removeAt.spec (GF := GF) (hG := hG) := by
  intro sl xs ms i
  wp_start as ⟨#Hs, #Hb, %Hi⟩
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hb
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_auto
  wp_apply wp_slice_make3 (V := Input) (W64 0) sl.len ⟨by word, by word⟩
    as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  icases (ownSlice_slice i (i + W64 1) sl DFrac.discard xs ⟨Hi.1, by word, by word⟩).1 $$ Hs
    with ⟨#H1, -, #H3⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, Hi.1, by word⟩)]
  wp_apply wp_slice_append $$ [$Ho $Hocap] as %o1 ⟨Ho, Hocap, -⟩
  · iexact H1
  ipersist Ho
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
  wp_apply wp_slice_append_persistent o1 _ (slice.slice sl Input (i + W64 1) sl.len) _ DFrac.discard
    $$ [$Ho $Hocap $H3] as %o2 ⟨#Ho, Hocap, -⟩
  iapply HΦ
  rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.nil_append]
  iexists xs.take (sint.nat i) ++ xs.drop (sint.nat i + 1)
  isplit
  · iexact Ho
  ihave Hb2 : [∗list] x;m ∈ xs.take (sint.nat i) ++ xs.drop (sint.nat i);
      ms.take (sint.nat i) ++ ms.drop (sint.nat i), inOwn x m $$ [Hb]
  · rw [List.take_append_drop, List.take_append_drop]; iexact Hb
  icases (BigSepL2.bigSepL2_append (Or.inl (by simp [Hlen]))).1 $$ Hb2 with ⟨Hb1, Hb3⟩
  unfold removeAtL
  iapply (BigSepL2.bigSepL2_append (Or.inl (by simp [Hlen]))).2
  isplitl [Hb1]
  · iexact Hb1
  · rw [← List.drop_drop, ← List.drop_drop]
    iapply inOwn_drop1
    iexact Hb3

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
