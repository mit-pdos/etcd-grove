/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/Kind__String.lean`. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Kind__String
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.kindNames

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

theorem Kind.String.wp_proof (hNames : etcd_dist.kindNames.spec (GF := GF) (hG := hG)) :
    etcd_dist.Kind.String.spec (GF := GF) (hG := hG) := by
  intro k
  have hlen := kindNameList_length
  by_cases hk : kindKnown k
  · rw [show kindName k = kindNameList.getD (sint.nat k) [] from if_pos hk]
    obtain ⟨hk0, hk1, hk13⟩ := hk
    have hlt : sint.nat k < kindNameList.length := by rw [hlen]; word
    obtain ⟨x, hx⟩ : ∃ x, kindNameList[sint.nat k]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hxne : x ≠ ([] : GoString) := by
      intro he; subst he
      have := (kindNameList_empty_iff ⟨sint.nat k, by rw [← hlen]; exact hlt⟩).1 hx
      simp only at this
      obtain ⟨k13, k15, k16, k17⟩ := hk13
      rcases this with h | h | h | h
      · exact k13 (by word)
      · exact k15 (by word)
      · exact k16 (by word)
      · exact k17 (by word)
    wp_start
    wp_auto
    wp_if_destruct
    · exfalso; word
    · wp_apply hNames as %sl Hsl
      ihave %Hl := ownSlice_len _ _ _ $$ Hsl
      wp_if_destruct
      · exfalso; word
      · wp_apply hNames as %sl3 Hsl3
        ihave %Hl3 := ownSlice_len _ _ _ $$ Hsl3
        have hb3 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl3.len := ⟨hk0, by word⟩
        rw [if_pos hb3]
        wp_apply (wp_load_slice_index sl3 (sint.Z k) kindNameList (DFrac.own 1) x hk0) $$ [Hsl3] as Hsl3
        · iframe; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word]; exact hx
        wp_if_destruct
        · exfalso; exact hxne rfl
        · wp_apply hNames as %sl2 Hsl2
          ihave %Hl2 := ownSlice_len _ _ _ $$ Hsl2
          have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl2.len := ⟨hk0, by word⟩
          rw [if_pos hb]
          wp_apply (wp_load_slice_index sl2 (sint.Z k) kindNameList (DFrac.own 1) x hk0) $$ [Hsl2] as Hsl2
          · iframe; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word]; exact hx
          rw [show kindNameList.getD (sint.nat k) [] = x by rw [List.getD_eq_getElem?_getD, hx]; rfl]
          wp_end
  · rw [show kindName k = go!"unknown" from if_neg hk]
    unfold kindKnown at hk
    wp_start
    wp_auto
    wp_if_destruct
    · wp_end
    · wp_apply hNames as %sl Hsl
      ihave %Hl := ownSlice_len _ _ _ $$ Hsl
      wp_if_destruct
      · wp_end
      · have hk0 : 0 ≤ sint.Z k := by word
        have hlt : sint.nat k < 19 := by word
        have hgap : sint.nat k = 13 ∨ sint.nat k = 15 ∨ sint.nat k = 16 ∨ sint.nat k = 17 := by
          apply Classical.byContradiction
          intro hc
          simp only [not_or] at hc
          obtain ⟨c13, c15, c16, c17⟩ := hc
          exact hk ⟨hk0, by word, by word, by word, by word, by word⟩
        have hx : kindNameList[sint.nat k]? = some ([] : GoString) :=
          (kindNameList_empty_iff ⟨sint.nat k, hlt⟩).2 hgap
        wp_apply hNames as %sl3 Hsl3
        ihave %Hl3 := ownSlice_len _ _ _ $$ Hsl3
        have hb3 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl3.len := ⟨hk0, by word⟩
        rw [if_pos hb3]
        wp_apply (wp_load_slice_index sl3 (sint.Z k) kindNameList (DFrac.own 1) [] hk0) $$ [Hsl3] as Hsl3
        · iframe; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word]; exact hx
        (try wp_auto)
        wp_end
end proof

end etcd_dist
end EtcdGrove
end Perennial
