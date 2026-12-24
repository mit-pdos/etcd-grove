/-
`NewUniqueURLsWithExceptions` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewUniqueURLsWithExceptions
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs__Set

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

theorem flags.NewUniqueURLsWithExceptions.wp_proof
    (wp_Set : flags.UniqueURLs.Set.spec (GF := GF) (hG := hG)) :
    flags.NewUniqueURLsWithExceptions.spec (GF := GF) (hG := hG) := by
  intro s sl dq ex hs
  wp_start as Hsl
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.StructType [])) as %r0 Hr0
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.StructType [])) as %r Hr
  irename : («$r0_ptr» ↦ go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.mk r0 slice.nil r : IProp GF) => Hp
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  ihave HI : ∃ (i : w64) (v0 : GoString) (m : GMap GoString Unit),
      "i" ∷ i_ptr ↦ i ∗ "v" ∷ v_ptr ↦ v0 ∗ "us" ∷ us_ptr ↦ «$r0_ptr» ∗ "Hp" ∷ «$r0_ptr» ↦ (go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.mk r0 slice.nil r) ∗ "Hr" ∷ r ↦$ m ∗ "Hsl" ∷ sl ↦*{dq} ex ∗
      "%Hm" ∷ ⌜∀ k, k ∈ (ex).take (sint.nat i) ↔ (m !! k).isSome⌝ ∗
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
  · obtain ⟨x, hx⟩ : ∃ x, (ex)[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index sl (sint.Z i) (ex) _ x (by omega) $$ [Hsl] as Hsl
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
  · have hmem : ∀ k, k ∈ ex ↔ (m !! k).isSome := fun k => by
      rw [← Hm k, List.take_of_length_le (by omega)]
    ihave H : flags.ownUniqueURLs «$r0_ptr» { allowed := ex } $$ [Hp Hr0 Hr]
    · unfold flags.ownUniqueURLs flags.ownKeys
      iexists r0, slice.nil, r
      iframe Hp
      isplitl [Hr0]
      · iexists ∅
        iframe Hr0
        ipureintro
        exact fun k => by rw [GMap.lookup_empty]; simp
      isplitr
      · iapply ownSlice_nil
      isplitl
      · iexists m
        iframe Hr
        ipureintro; exact hmem
      ipureintro; exact .nil
    wp_if_destruct
    · iapply HΦ $$ %_ %{ allowed := ex }
      iframe H
      ipureintro
      rfl
    · wp_apply wp_Set «$r0_ptr» { allowed := ex } s (.inr (hs.resolve_left (by assumption))) $$ [H] as %st ⟨%hst, H⟩
      · iframe H
      iapply HΦ $$ %_ %st
      iframe H
      ipureintro
      rw [ite_eq_right (by assumption)]; exact hst

end proof

end EtcdGrove
end Perennial
