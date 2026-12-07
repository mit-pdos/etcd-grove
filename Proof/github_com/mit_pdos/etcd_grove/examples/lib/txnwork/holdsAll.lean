/-
Lean-first (no Rocq counterpart).

The proof of `holdsAll`: the loop's invariant is that the comparisons before the index hold.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holds

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem holdsAll.wp_proof (wp_holds : holds.spec (GF := GF) (hG := hG)) :
    holdsAll.spec (GF := GF) (hG := hG) := by
  intro sl es dq csl cs dq'
  wp_start as ⟨Hs, %Hsort, Hc⟩
  ihave %Hl := ownSlice_len $$ Hc
  wp_auto
  ihave HI : (∃ (i : w64) (c0 : Cmp),
      "i" ∷ i_ptr ↦ i ∗ "c" ∷ c_ptr ↦ c0 ∗ "Hc" ∷ csl ↦*{dq'} cs ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z csl.len ∧
        holdsAllL es (cs.take (sint.nat i)) = true⌝ : IProp GF) $$ [i c Hc]
  · iexists W64 0, _
    iframe
    ipureintro
    have h2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z csl.len := by constructor <;> word
    refine ⟨h2.1, h2.2, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp [holdsAllL]
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z csl.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem cs (sint.nat i) as x
    wp_apply wp_load_slice_index csl (sint.Z i) cs dq' x Hi.1 $$ [Hc] as Hc
    · iframe; ipureintro; exact Hx_lookup
    wp_apply wp_holds sl es dq x $$ [$Hs] as Hs
    · ipureintro; exact Hsort
    cases Hhx : holdsL es x
    · wp_auto
      wp_for_post
      have hx : x ∈ cs := List.mem_of_getElem? Hx_lookup
      rw [show holdsAllL es cs = false by
        simp only [holdsAllL, List.all_eq_false]; exact ⟨x, hx, by simp [Hhx]⟩]
      iapply HΦ
      iframe
    · wp_auto
      wp_for_post
      iframe
      iexists i + W64 1, _
      iframe
      ipureintro
      have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z csl.len := by
        constructor <;> word
      refine ⟨h2.1, h2.2, ?_⟩
      rw [h1, List.take_add_one, Hx_lookup]
      simp only [holdsAllL, List.all_append] at Hi ⊢
      simp [Hi.2.2, Hhx]
  · have hle : cs.length ≤ sint.nat i := by word
    have : cs.take (sint.nat i) = cs := List.take_of_length_le hle
    rw [this] at Hi
    rw [Hi.2.2]
    iapply HΦ
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
