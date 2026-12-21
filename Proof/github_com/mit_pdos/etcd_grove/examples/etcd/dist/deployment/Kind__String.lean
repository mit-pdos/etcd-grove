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
  wp_start
  wp_auto
  wp_if_destruct
  · rw [show kindName k = go!"unknown" from ite_eq_right (fun h => by have := h.1; word)]
    wp_end
  have hk0 : 0 ≤ sint.Z k := by word
  have hlen : kindNameList.length = 14 := rfl
  wp_apply hNames as %sl Hsl
  ihave %Hl := ownSlice_len _ _ _ $$ Hsl
  wp_if_destruct
  · have hk : ¬ kindKnown k := by intro h; have := h.2.1; word
    rw [show kindName k = go!"unknown" from ite_eq_right hk]
    wp_end
  have hk1 : sint.Z k < 14 := by word
  have hlt : sint.nat k < kindNameList.length := by word
  obtain ⟨x, hx⟩ : ∃ x, kindNameList[sint.nat k]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hx' : kindNameList.getD (sint.nat k) [] = x := by rw [List.getD_eq_getElem?_getD, hx]; rfl
  wp_apply hNames as %sl2 Hsl2
  ihave %Hl2 := ownSlice_len _ _ _ $$ Hsl2
  have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl2.len := ⟨hk0, by word⟩
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index sl2 (sint.Z k) kindNameList (DFrac.own 1) x hk0) $$ [Hsl2] as Hsl2
  · iframe; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word]; exact hx
  wp_if_destruct
  · have hk : ¬ kindKnown k := fun h => h.2.2 hx'
    rw [show kindName k = go!"unknown" from ite_eq_right hk]
    wp_end
  have hk : kindKnown k := ⟨hk0, hk1, by rw [hx']; exact Hif⟩
  rw [show kindName k = kindNameList.getD (sint.nat k) [] from ite_eq_left hk, hx']
  wp_apply hNames as %sl3 Hsl3
  ihave %Hl3 := ownSlice_len _ _ _ $$ Hsl3
  have hb3 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl3.len := ⟨hk0, by word⟩
  simp only [hb3, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index sl3 (sint.Z k) kindNameList (DFrac.own 1) x hk0) $$ [Hsl3] as Hsl3
  · iframe; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word]; exact hx
  wp_end
end proof

end etcd_dist
end EtcdGrove
end Perennial
