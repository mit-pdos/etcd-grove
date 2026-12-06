/-
Lean-first (no Rocq counterpart).

The proof of `sameBucket`: the sizes, then Perennial's `for range` rule over `a`; before the
`i`-th key, `b` agrees with `a` at the first `i` keys. Included and of the same size, they are equal.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameBucket
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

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

theorem sameBucket.wp_proof : sameBucket.spec (GF := GF) (hG := hG) := by
  intro a b ma mb dqa dqb
  wp_start as ⟨Ha, Hb⟩
  wp_auto
  wp_apply (wp_map_len_lt (K := GoString) (V := GoString)) $$ [Ha] as ⟨Ha, %Hsa⟩
  · iexact Ha
  wp_apply (wp_map_len_lt (K := GoString) (V := GoString)) $$ [Hb] as ⟨Hb, %Hsb⟩
  · iexact Hb
  try wp_auto
  wp_if_destruct
  · have Hs : GMap.size ma = GMap.size mb := w64_size_inj _ _ Hsa Hsb Hif
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (fun (keys : List GoString) (i : Int) => iprop(∃ (x y : GoString),
        "%Hi" ∷ ⌜0 ≤ i⌝ ∗
        "%Hag" ∷ ⌜∀ k v, k ∈ keys.take i.toNat → ma !! k = some v → mb !! k = some v⌝ ∗
        "k" ∷ k_ptr ↦ x ∗ "v" ∷ v_ptr ↦ y ∗ "bp" ∷ b_ptr ↦ b ∗ "Hb" ∷ b ↦${dqb} mb ∗
        "res" ∷ «$res0_ptr» ↦ zero_val Bool ∗
        "HΦ" ∷ (∀ r, a ↦${dqa} ma ∗ b ↦${dqb} mb ∗ ⌜r = true ↔ ma = mb⌝ -∗ Φ #r))) $$ Ha
    iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
    isplitl [k v b Hb «$res0» HΦ]
    · iexists _, _
      simp only [named]
      iframe
      ipureintro
      refine ⟨Int.le_refl _, ?_⟩
      simp
    isplitr
    · imodintro
      iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
      iNamed HP
      wp_auto
      wp_apply wp_map_lookup2 $$ Hb as Hb
      have Htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
        rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
      cases hb : mb !! key with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, decide_false, Bool.not_false]
        wp_auto
        unfold forMapPostcondition
        iright; iright; iright; ileft
        iexists #()
        isplitr
        · ipureintro; rfl
        iintro Ha
        wp_auto
        iapply HΦ
        iframe
        ipureintro
        simp only [Bool.false_eq_true, false_iff]
        intro h; subst h
        rw [Hvv] at hb; cases hb
      | some w =>
        simp only [Option.isSome_some, decide_true, Bool.not_true, Option.getD_some]
        wp_auto
        wp_if_destruct
        · unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists key, vv
          simp only [named]
          iframe
          ipureintro
          refine ⟨by omega, ?_⟩
          rw [Htake]
          intro k v hk hv
          rcases List.mem_append.1 hk with hk | hk
          · exact Hag k v hk hv
          · simp only [List.mem_singleton] at hk; subst hk
            rw [Hvv] at hv; cases hv; rw [hb, Hif]
        · have Hne : ¬ vv = w := Hif
          unfold forMapPostcondition
          iright; iright; iright; ileft
          iexists #()
          isplitr
          · ipureintro; rfl
          iintro Ha
          wp_auto
          iapply HΦ
          iframe
          ipureintro
          simp only [Bool.false_eq_true, false_iff]
          intro h; subst h
          rw [Hvv] at hb; exact Hne (Option.some.inj hb)
    iintro HP Ha
    iNamed HP
    rw [Int.toNat_natCast, ← Hklen, List.take_length] at Hag
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [true_iff]
    exact gmap_eq_of_sub_size ma mb (fun k v hv => Hag k v ((Hkset k).2 (by rw [hv]; rfl)) hv) Hs
  · iapply HΦ
    iframe
    ipureintro
    simp only [Bool.false_eq_true, false_iff]
    intro h; subst h; exact Hif rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
