/-
Lean-first (no Rocq counterpart).

The proof of `sameState`: the sizes, then Perennial's `for range` rule over `a`'s map; before
the `i`-th name, `D'` agrees with `D` at the first `i` names (each bucket by `sameBucket`). Included and
of the same size, the states are equal.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameState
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

theorem sameState.wp_proof (wp_sameBucket : sameBucket.spec (GF := GF) (hG := hG)) :
    sameState.spec (GF := GF) (hG := hG) := by
  intro a b D D' dqa dqb
  wp_start as ⟨Ha, Hb⟩
  unfold stateOwn
  icases Ha with ⟨%Ma, Ha, %Hdoma, #Hbka⟩
  icases Hb with ⟨%Mb, Hb, %Hdomb, #Hbkb⟩
  have HsA : GMap.size Ma = GMap.size D := gmap_size_eq Ma D Hdoma
  have HsB : GMap.size Mb = GMap.size D' := gmap_size_eq Mb D' Hdomb
  wp_auto
  wp_apply (wp_map_len_lt (K := GoString) (V := GoMap)) $$ [Ha] as ⟨Ha, %Hsa⟩
  · iexact Ha
  wp_apply (wp_map_len_lt (K := GoString) (V := GoMap)) $$ [Hb] as ⟨Hb, %Hsb⟩
  · iexact Hb
  try wp_auto
  wp_if_destruct
  · have Hs : GMap.size D = GMap.size D' := by
      rw [← HsA, ← HsB]; exact w64_size_inj _ _ Hsa Hsb Hif
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (fun (keys : List GoString) (i : Int) => iprop(∃ (x0 : GoString) (y0 : GoMap),
        "%Hi" ∷ ⌜0 ≤ i⌝ ∗
        "%Hag" ∷ ⌜∀ k v, k ∈ keys.take i.toNat → D !! k = some v → D' !! k = some v⌝ ∗
        "k" ∷ k_ptr ↦ x0 ∗ "x" ∷ x_ptr ↦ y0 ∗ "bp" ∷ b_ptr ↦ b ∗ "Hb" ∷ b ↦${dqb} Mb ∗
        "res" ∷ «$res0_ptr» ↦ zero_val Bool ∗
        "HΦ" ∷ (∀ r, (∃ M, a ↦${dqa} M ∗ ⌜∀ n, (M !! n).isSome = (D !! n).isSome⌝ ∗
              □ ∀ n ml, ⌜M !! n = some ml⌝ → ∃ bk, ⌜D !! n = some bk⌝ ∗ ml ↦$□ bk) ∗
            (∃ M, b ↦${dqb} M ∗ ⌜∀ n, (M !! n).isSome = (D' !! n).isSome⌝ ∗
              □ ∀ n ml, ⌜M !! n = some ml⌝ → ∃ bk, ⌜D' !! n = some bk⌝ ∗ ml ↦$□ bk) ∗
            ⌜r = true ↔ D = D'⌝ -∗ Φ #r))) $$ Ha
    iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
    isplitl [k x b Hb «$res0» HΦ]
    · iexists _, _
      simp only [named]
      iframe
      ipureintro
      refine ⟨Int.le_refl _, ?_⟩
      simp
    isplitr
    · imodintro
      iintro %i %key %xa ⟨%Hkey, %Hxa⟩ HP
      iNamed HP
      wp_auto
      wp_apply wp_map_lookup2 $$ Hb as Hb
      have Htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
        rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
      ihave Hx := Hbka $$ %key %xa %Hxa
      icases Hx with ⟨%ba, %Hba, #Hxa⟩
      cases hb : Mb !! key with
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
        isplitl [Ha]
        · iexists Ma; iframe; isplitr; · ipureintro; exact Hdoma
          iexact Hbka
        isplitl [Hb]
        · iexists Mb; iframe; isplitr; · ipureintro; exact Hdomb
          iexact Hbkb
        ipureintro
        simp only [Bool.false_eq_true, false_iff]
        intro h; subst h
        have := Hdomb key; rw [hb, Hba] at this; cases this
      | some ya =>
        simp only [Option.isSome_some, decide_true, Bool.not_true, Option.getD_some]
        wp_auto
        ihave Hy := Hbkb $$ %key %ya %hb
        icases Hy with ⟨%bb, %Hbb, #Hya⟩
        wp_apply wp_sameBucket xa ya ba bb DFrac.discard DFrac.discard $$ [$Hxa $Hya] as %r ⟨-, -, %Hr⟩
        rcases r with _ | _
        · simp only [Bool.not_false]
          wp_auto
          unfold forMapPostcondition
          iright; iright; iright; ileft
          iexists #()
          isplitr
          · ipureintro; rfl
          iintro Ha
          wp_auto
          iapply HΦ
          isplitl [Ha]
          · iexists Ma; iframe; isplitr; · ipureintro; exact Hdoma
            iexact Hbka
          isplitl [Hb]
          · iexists Mb; iframe; isplitr; · ipureintro; exact Hdomb
            iexact Hbkb
          ipureintro
          simp only [Bool.false_eq_true, false_iff]
          intro h; subst h
          rw [Hba] at Hbb; cases Hbb
          exact Bool.false_ne_true (Hr.2 rfl)
        · simp only [Bool.not_true]
          wp_auto
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists key, xa
          simp only [named]
          iframe
          ipureintro
          refine ⟨by omega, ?_⟩
          rw [Htake]
          intro k v hk hv
          rcases List.mem_append.1 hk with hk | hk
          · exact Hag k v hk hv
          · simp only [List.mem_singleton] at hk; subst hk
            rw [Hba] at hv; cases hv; rw [Hbb, Hr.1 rfl]
    iintro HP Ha
    iNamed HP
    rw [Int.toNat_natCast, ← Hklen, List.take_length] at Hag
    wp_auto
    iapply HΦ
    isplitl [Ha]
    · iexists Ma; iframe; isplitr; · ipureintro; exact Hdoma
      iexact Hbka
    isplitl [Hb]
    · iexists Mb; iframe; isplitr; · ipureintro; exact Hdomb
      iexact Hbkb
    ipureintro
    simp only [true_iff]
    exact gmap_eq_of_sub_size D D' (fun k v hv => Hag k v ((Hkset k).2 (by rw [Hdoma, hv]; rfl)) hv) Hs
  · iapply HΦ
    isplitl [Ha]
    · iexists Ma; iframe; isplitr; · ipureintro; exact Hdoma
      iexact Hbka
    isplitl [Hb]
    · iexists Mb; iframe; isplitr; · ipureintro; exact Hdomb
      iexact Hbkb
    ipureintro
    simp only [Bool.false_eq_true, false_iff]
    intro h; subst h; exact Hif (by rw [HsA, HsB])

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
