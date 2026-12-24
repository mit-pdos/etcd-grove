/-
`(*UniqueURLs).Set` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs__Set
public import Perennial.Spec.strings.Split
public import Proof.go_etcd_io.etcd.pkg.v3.flags.URLText
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
public import Spec.net.url.URL__String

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

theorem flags.UniqueURLs.Set.wp_proof
    (wp_Split : _root_.Perennial.strings.Split.spec (GF := GF) (hG := hG))
    (wp_NewURLs : types.NewURLs.spec (GF := GF) (hG := hG))
    (wp_String : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG)) :
    flags.UniqueURLs.Set.spec (GF := GF) (hG := hG) := by
  intro p st s hs
  wp_start as H
  unfold flags.ownUniqueURLs flags.ownKeys
  icases H with ⟨%r, %us, %a, Hp, ⟨%m, Hr, %hm⟩, Hus, ⟨%ma, Ha, %hma⟩, %hl⟩
  wp_auto
  wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) r m s) $$ Hr as Hr
  wp_if_destruct
  · have hin : s ∈ st.texts := (hm s).2 (by assumption)
    iapply HΦ $$ %st
    isplitr
    · ipureintro; unfold flags.urlsSet; rw [ite_eq_left hin]
    iexists r, us, a
    iframe Hp Hus
    isplitl [Hr]
    · iexists m
      iframe Hr
      ipureintro; exact hm
    isplitl
    · iexists ma
      iframe Ha
      ipureintro; exact hma
    ipureintro; exact hl
  have hnin : s ∉ st.texts := fun h => absurd ((hm s).1 h) (by assumption)
  wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) a ma s) $$ Ha as Ha
  wp_if_destruct
  · have hin : s ∈ st.allowed := (hma s).2 (by assumption)
    wp_apply (wp_mapInsert go.string r m s ()) $$ Hr as Hr
    obtain ⟨l, hl'⟩ := flags.sortedSet_exists (s :: st.texts)
    iapply HΦ $$ %{ st with texts := l }
    isplitr
    · ipureintro; unfold flags.urlsSet; rw [ite_eq_right hnin, ite_eq_left hin]; exact ⟨l, hl', rfl⟩
    iexists r, us, a
    iframe Hp Hus
    isplitl [Hr]
    · iexists _
      iframe Hr
      ipureintro
      intro k
      rw [hl'.2 k, List.mem_cons]
      by_cases e : s = k
      · subst e; rw [GMap.lookup_insert]; simp
      · rw [GMap.lookup_insert_ne _ _ e, ← hm k]; simp [Ne.symm e]
    isplitl
    · iexists ma
      iframe Ha
      ipureintro; exact hma
    ipureintro; exact hl'.1
  have hnina : s ∉ st.allowed := fun h => absurd ((hma s).1 h) (by assumption)
  have hplain : types.plainPeerURL s := (hs.resolve_left hnin).resolve_left hnina
  wp_apply wp_Split s go!"," (by decide) as %sl ⟨Hsl, -⟩
  rw [flags.split_plain s hplain]
  wp_apply wp_NewURLs sl (DFrac.own 1) [s] (by simp) (by simpa using hplain) $$ [Hsl] as %ul %uvs ⟨-, Hul, %huvs⟩
  · iframe Hsl
  obtain ⟨hlen, hall⟩ := huvs
  obtain ⟨u, rfl⟩ : ∃ u, uvs = [u] := List.length_eq_one_iff.1 hlen
  have hu : types.parsedPeerURL s u := by simpa using hall u (by simp)
  have hf := flags.plain_fields hu
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.StructType [])) as %r' Hr'
  wp_apply wp_slice_make2 (V := _root_.Perennial.net.url.URL) as %us' ⟨Hus', Hcap⟩
  · ipureintro; decide
  ihave %Hul := ownSlice_len _ _ _ $$ Hul
  ihave HI : ∃ (i : w64) (m' : GMap GoString Unit) (us1 : GoSlice) (vs : List _root_.Perennial.net.url.URL),
      "i" ∷ i_ptr ↦ i ∗ "us" ∷ us_ptr ↦ p ∗ "Hp" ∷ p ↦ (go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.mk r' us1 a) ∗
      "Hr'" ∷ r' ↦$ m' ∗ "Hul" ∷ ul ↦* [u] ∗ "Hus'" ∷ us1 ↦* vs ∗
      "Hcap" ∷ ownSliceCap _root_.Perennial.net.url.URL us1 (DFrac.own 1) ∗
      "%Hi" ∷ ⌜(i = W64 0 ∧ m' = ∅ ∧ vs = []) ∨ (i = W64 1 ∧ (∀ k, k ∈ [s] ↔ (m' !! k).isSome) ∧ vs = [u])⌝
    $$ [i us Hp Hr' Hul Hus' Hcap]
  · iexists (W64 0), ∅, us', []
    iframe
    ipureintro
    exact .inl ⟨rfl, rfl, rfl⟩
  wp_for HI
  have hz : sint.Z (W64 0) = 0 := by decide
  have ho : sint.Z (W64 1) = 1 := by decide
  have hn : sint.nat ul.len = (sint.Z ul.len).toNat := rfl
  have hone : ([u] : List _root_.Perennial.net.url.URL).length = 1 := rfl
  rcases Hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hm', rfl⟩
  · wp_if_destruct
    rotate_left
    · exfalso; omega
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index ul (sint.Z (W64 0)) [u] _ u (by omega) $$ [Hul] as Hul
    · iframe Hul
      ipureintro; rfl
    wp_apply wp_String v_ptr (DFrac.own 1) u hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2 $$ [v] as v
    · iframe v
    rw [flags.urlString_plain s u hu]
    wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) r' ∅ s) $$ Hr' as Hr'
    wp_apply (wp_mapInsert go.string r' ∅ s ()) $$ Hr' as Hr'
    wp_apply wp_slice_literal (V := _root_.Perennial.net.url.URL) [u]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_apply (wp_slice_append us1 [] _ [u] (DFrac.own 1)) $$ [Hus' Hcap Hlit] as %us2 ⟨Hus', Hcap, -⟩
    · iframe
    wp_for_post
    iframe
    iexists _, _, _, _
    iframe
    ipureintro
    refine .inr ⟨by decide, fun k => ?_, rfl⟩
    by_cases e : s = k
    · subst e; rw [GMap.lookup_insert]; simp
    · rw [GMap.lookup_insert_ne _ _ e, GMap.lookup_empty]; simp [Ne.symm e]
  · wp_if_destruct
    · exfalso; omega
    iapply HΦ $$ %{ st with texts := [s], urls := [u] }
    isplitr
    · ipureintro; unfold flags.urlsSet; rw [ite_eq_right hnin, ite_eq_right hnina]; exact ⟨u, hu, rfl⟩
    iexists r', us1, a
    iframe Hp Hus'
    isplitl [Hr']
    · iexists _
      iframe Hr'
      ipureintro; exact hm'
    isplitl
    · iexists ma
      iframe Ha
      ipureintro; exact hma
    ipureintro; exact List.pairwise_singleton _ _

end proof

end EtcdGrove
end Perennial
