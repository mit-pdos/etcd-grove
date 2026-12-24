/-
`(*UniqueStringsValue).Set` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue__Set
public import Perennial.Spec.strings.Split

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.UniqueStringsValue.Set.wp_proof
    (wp_Split : _root_.Perennial.strings.Split.spec (GF := GF) (hG := hG)) :
    flags.UniqueStringsValue.Set.spec (GF := GF) (hG := hG) := by
  intro p l0 s
  wp_start as H
  unfold flags.ownUniqueStrings
  icases H with ⟨%r0, Hp, -, -⟩
  wp_auto
  wp_apply wp_Split s go!"," (by decide) as %sl ⟨Hsl, -⟩
  wp_apply (wp_map_make2 (K := GoString) (V := Unit) _ go.string (go.StructType [])) as %r Hr
  generalize hxs : _root_.Perennial.strings.split s go!"," = xs
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  ihave HI : ∃ (i : w64) (v0 : GoString) (m : GMap GoString Unit),
      "i" ∷ i_ptr ↦ i ∗ "v" ∷ v_ptr ↦ v0 ∗ "us" ∷ us_ptr ↦ p ∗ "Hp" ∷ p ↦ (go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.mk r) ∗ "Hr" ∷ r ↦$ m ∗ "Hsl" ∷ sl ↦* xs ∗
      "%Hm" ∷ ⌜∀ k, k ∈ (xs).take (sint.nat i) ↔ (m !! k).isSome⌝ ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len⌝
    $$ [i v us Hp Hr Hsl]
  · iexists (W64 0), _, ∅
    iframe
    ipureintro
    exact ⟨fun k => by rw [GMap.lookup_empty]; show k ∈ List.take 0 _ ↔ _; simp, by decide, Hsl.2⟩
  wp_for HI
  have hn : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
  have hni : sint.nat i = (sint.Z i).toNat := rfl
  wp_if_destruct
  · obtain ⟨x, hx⟩ : ∃ x, (xs)[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index sl (sint.Z i) (xs) _ x (by omega) $$ [Hsl] as Hsl
    · iframe Hsl
      ipureintro; exact hx
    wp_apply (wp_mapInsert go.string r m x ()) $$ Hr as Hr
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    have hsum : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    exact ⟨by rw [hsum]; exact flags.keys_step Hm hx, by word⟩
  · have hmem : ∀ k, k ∈ xs ↔ (m !! k).isSome := fun k => by
      rw [← Hm k, List.take_of_length_le (by omega)]
    obtain ⟨l, hl⟩ := flags.sortedSet_exists xs
    iapply HΦ $$ %l
    isplitr
    · ipureintro; exact hl
    iexists r
    iframe Hp
    unfold flags.ownKeys
    isplitl
    · iexists m
      iframe Hr
      ipureintro
      exact fun k => (hl.2 k).trans (hmem k)
    ipureintro; exact hl.1

end proof

end EtcdGrove
end Perennial
