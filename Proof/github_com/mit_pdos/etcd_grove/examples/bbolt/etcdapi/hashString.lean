/-
Lean-first (no Rocq counterpart).

The proof of `hashString`: before the `i`-th byte, `h` is FNV-1a of the first `i` bytes.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashString

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem fnv1a_take_succ (s : GoString) (n : Nat) (c : w8) (h : s[n]? = some c) :
    fnv1a (s.take (n + 1)) = (fnv1a (s.take n) ^^^ BitVec.setWidth 64 c) * W64 1099511628211 := by
  unfold fnv1a
  rw [List.take_add_one, h]
  simp [List.foldl_append]

theorem hashString.wp_proof : hashString.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  ihave HI : (∃ (i : w64),
      "i" ∷ i_ptr ↦ i ∗ "h" ∷ h_ptr ↦ fnv1a (s.take (sint.nat i)) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ s.length⌝ : IProp GF) $$ [i h]
  · iexists W64 0
    iframe
    ipureintro; word
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_if_destruct
  · have Hlt : sint.Z i < sint.Z (W64 ↑(List.length s)) := of_decide_eq_true (go.intoVal_inj Hif)
    have Hlt' : sint.nat i < s.length := by word
    obtain ⟨c, Hc⟩ : ∃ c, s[sint.nat i]? = some c := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    simp only [Hi, ↓reduceIte, Hc]
    wp_auto
    wp_for_post
    iframe
    iexists i + W64 1
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, fnv1a_take_succ s _ c Hc]
    rw [show W64 (uint.Z c) = BitVec.setWidth 64 c by
      word]
    iframe
    ipureintro; word
  · have Hlt : decide (sint.Z i < sint.Z (W64 ↑(List.length s))) = false := by
      cases h : decide (sint.Z i < sint.Z (W64 ↑(List.length s)))
      · rfl
      · rw [h] at Hif; exact absurd rfl Hif
    rw [Hlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [show sint.nat i = s.length by
      have := of_decide_eq_false Hlt; word, List.take_length]
    iapply HΦ
    ipureintro; trivial

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
