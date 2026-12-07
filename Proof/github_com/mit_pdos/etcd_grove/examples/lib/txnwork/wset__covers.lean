/-
Lean-first (no Rocq counterpart).

The proof of `wset.covers`: `hasKey` of the puts, then a loop over the deleted ranges.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.wset__covers
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.hasKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inRange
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

theorem wset.covers.wp_proof (wp_hasKey : hasKey.spec (GF := GF) (hG := hG))
    (wp_inRange : inRange.spec (GF := GF) (hG := hG)) :
    wset.covers.spec (GF := GF) (hG := hG) := by
  intro w wm k
  wp_start as ⟨Hw, %Hlen⟩
  iunfold wsetOwn at Hw
  icases Hw with ⟨#Hp, #Hk, #He⟩
  ihave %Hkl := ownSlice_len $$ Hk
  ihave %Hel := ownSlice_len $$ He
  wp_auto
  wp_apply wp_hasKey $$ [$Hp] as -
  cases Hh : decide (k ∈ wm.puts)
  · wp_auto
    rename_i iu
    irename : (iu ↦ (zero_val w64) : IProp GF) => Hiu
    ihave HI : (∃ (j u : w64),
        "i" ∷ i_ptr ↦ j ∗ "Hiu" ∷ iu ↦ u ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z w.delKeys'.len ∧
          ((wm.delKeys.zip wm.delEnds).take (sint.nat j)).any (fun p => inRangeL k p.1 p.2) = false⌝ : IProp GF)
        $$ [i Hiu]
    · iexists W64 0, _
      iframe
      ipureintro
      have h2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z w.delKeys'.len := by constructor <;> word
      refine ⟨h2.1, h2.2, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl]; simp
    wp_for HI
    wp_if_destruct
    · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z w.delKeys'.len := ⟨Hj.1, Hif⟩
      simp only [Hb', _root_.and_self, ↓reduceIte]
      list_elem wm.delKeys (sint.nat j) as dk
      have Hje : sint.nat j < wm.delEnds.length := by rw [← Hlen]; word
      list_elem wm.delEnds (sint.nat j) as de
      wp_apply wp_load_slice_index w.delKeys' (sint.Z j) wm.delKeys DFrac.discard dk Hj.1 $$ [Hk] as -
      · isplit
        · iexact Hk
        · ipureintro; exact Hdk_lookup
      simp only [Hb', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index w.delKeys' (sint.Z j) wm.delKeys DFrac.discard dk Hj.1 $$ [Hk] as -
      · isplit
        · iexact Hk
        · ipureintro; exact Hdk_lookup
      have He' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z w.delEnds'.len := ⟨Hj.1, by word⟩
      simp only [He', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index w.delEnds' (sint.Z j) wm.delEnds DFrac.discard de Hj.1 $$ [He] as -
      · isplit
        · iexact He
        · ipureintro; exact Hde_lookup
      wp_apply wp_inRange
      have hz : (wm.delKeys.zip wm.delEnds)[sint.nat j]? = some (dk, de) := by
        rw [List.getElem?_zip_eq_some]; exact ⟨Hdk_lookup, Hde_lookup⟩
      cases Hr : inRangeL k dk de
      · wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, j
        iframe
        ipureintro
        have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
        have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z w.delKeys'.len := by
          constructor <;> word
        refine ⟨h2.1, h2.2, ?_⟩
        rw [h1, List.take_add_one, hz]
        simp [Hj.2.2, Hr]
      · wp_auto
        wp_for_post
        have : coversL wm k = true := by
          simp only [coversL, Hh, Bool.false_or, List.any_eq_true]
          exact ⟨(dk, de), List.mem_of_getElem? hz, Hr⟩
        rw [this]
        iapply HΦ; ipureintro; trivial
    · have hle : (wm.delKeys.zip wm.delEnds).length ≤ sint.nat j := by
        rw [List.length_zip]; word
      rw [List.take_of_length_le hle] at Hj
      have : coversL wm k = false := by simp only [coversL, Hh, Hj.2.2, Bool.false_or]
      rw [this]
      iapply HΦ; ipureintro; trivial
  · wp_auto
    have : k ∈ wm.puts := of_decide_eq_true Hh
    simp only [coversL, this, _root_.decide_true, Bool.true_or]
    iapply HΦ; ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
