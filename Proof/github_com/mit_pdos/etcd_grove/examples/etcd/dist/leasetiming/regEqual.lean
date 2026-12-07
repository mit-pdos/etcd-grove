/-
Lean-first (no Rocq counterpart).

The proof of `regEqual`: after the keys, values and lengths, the loop's invariant is that the pending
values before the index are equal.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.regEqual

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

theorem regEqual.wp_proof : regEqual.spec (GF := GF) (hG := hG) := by
  intro a b pa pb dqa dqb
  wp_start as ⟨Ha, Hb⟩
  ihave %Hla := ownSlice_len $$ Ha
  ihave %Hlb := ownSlice_len $$ Hb
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · wp_if_destruct
      · rename_i hk hc gi_ptr
        have Hlen : a.pend'.len = b.pend'.len := Hif
        irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
        ihave HI : (∃ (j k : w64),
            "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ k ∗
            "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z a.pend'.len ∧
              pa.take (sint.nat j) = pb.take (sint.nat j)⌝ : IProp GF) $$ [i gi]
        · iexists W64 0, _
          iframe
          ipureintro; refine ⟨by word, by word, rfl⟩
        wp_for HI
        wp_if_destruct
        · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z a.pend'.len := ⟨Hj.1, Hif⟩
          have Hb2 : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z b.pend'.len := by rw [← Hlen]; exact Hb'
          list_elem pa (sint.nat j) as u
          list_elem pb (sint.nat j) as w
          simp only [Hb', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index a.pend' (sint.Z j) pa dqa u Hj.1 $$ [Ha] as Ha
          · iframe; ipureintro; exact Hu_lookup
          (try simp only [Hb', Hb2, _root_.and_self, ↓reduceIte])
          wp_apply wp_load_slice_index a.pend' (sint.Z j) pa dqa u Hj.1 $$ [Ha] as Ha
          · iframe; ipureintro; exact Hu_lookup
          (try simp only [Hb', Hb2, _root_.and_self, ↓reduceIte])
          wp_apply wp_load_slice_index b.pend' (sint.Z j) pb dqb w Hj.1 $$ [Hb] as Hb
          · iframe; ipureintro; exact Hw_lookup
          wp_if_destruct
          · wp_for_post
            iframe
            iexists j + W64 1, _
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one,
              List.take_add_one, Hj.2.2, Hu_lookup, Hw_lookup, Hif]
          · wp_for_post
            iapply HΦ
            iframe
            ipureintro
            symm
            rw [decide_eq_false_iff_not]
            rintro ⟨-, -, h3⟩
            subst h3
            rw [Hu_lookup] at Hw_lookup
            exact Hif (Option.some.inj Hw_lookup)
        · iapply HΦ
          iframe
          ipureintro
          have h1 : pa.length = sint.nat j := by word
          have h2 : pb.length = sint.nat j := by
            rw [Hlb.1, ← Hlen]; word
          have heq : pa = pb := by
            have := Hj.2.2
            rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
          symm
          rw [decide_eq_true_iff]
          exact ⟨hk, hc, heq⟩
      · -- different lengths
        iapply HΦ
        iframe
        ipureintro
        symm
        rw [decide_eq_false_iff_not]
        rintro ⟨-, -, h3⟩
        apply Hif
        subst h3
        have : sint.Z a.pend'.len = sint.Z b.pend'.len := by word
        word
    · iapply HΦ
      iframe
      ipureintro
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨-, h2, -⟩
      exact Hif h2
  · iapply HΦ
    iframe
    ipureintro
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨h1, -, -⟩
    exact Hif h1

end proof

end leasetiming
end EtcdGrove
end Perennial
