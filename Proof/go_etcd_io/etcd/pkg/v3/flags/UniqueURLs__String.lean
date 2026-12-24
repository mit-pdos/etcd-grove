/-
`(*UniqueURLs).String` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs__String
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.strings.Join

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

theorem flags.UniqueURLs.String.wp_proof
    (wp_Strings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    flags.UniqueURLs.String.spec (GF := GF) (hG := hG) := by
  intro p st hb' hj
  wp_start as H
  unfold flags.ownUniqueURLs flags.ownKeys
  icases H with ⟨%r, %us, %a, Hp, ⟨%m, Hr, %hm⟩, Hus, Ha, %hl⟩
  have hnd : st.texts.Nodup := flags.sorted_nodup hl
  wp_auto
  wp_apply wp_map_len_lt $$ Hr as ⟨Hr, %Hsz⟩
  wp_apply wp_slice_make3 (V := GoString) (W64 0) (W64 (GMap.size m)) (by word) as %s0 ⟨Hs0, Hcap0, -⟩
  wp_auto
  wp_apply (wp_map_for_range (K := GoString) (V := Unit) (fun keys (j : Int) => iprop(
      ∃ (sl : GoSlice) (k0 : GoString), all_ptr ↦ sl ∗ u_ptr ↦ k0 ∗ sl ↦* keys.take j.toNat ∗
        ownSliceCap GoString sl (DFrac.own 1) ∗ ⌜0 ≤ j⌝))) $$ Hr
  iintro %keys %Hkeys
  obtain ⟨Hmem, Hsize, Hnd⟩ := Hkeys
  have hperm : keys.Perm st.texts := (List.perm_ext_iff_of_nodup Hnd hnd).2 fun k => (Hmem k).trans (hm k).symm
  isplitl [all u Hs0 Hcap0]
  · iexists _, _
    iframe all u
    isplitl [Hs0]
    · iExactEq Hs0; rfl
    isplitl
    · iapply ownSliceCapZero_ownSliceCap $$ Hcap0
    ipureintro; decide
  isplitr
  · imodintro
    iintro %j %key %u %Hk ⟨%sl, %k0, all, u, Hsl, Hcap, %hj⟩
    obtain ⟨Hk, -⟩ := Hk
    wp_auto
    wp_apply wp_slice_literal (V := GoString) [key]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_apply (wp_slice_append sl (keys.take j.toNat) _ [key] (DFrac.own 1)) $$ [Hsl Hcap Hlit] as %sl' ⟨Hsl, Hcap, -⟩
    · iframe
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · itrivial
    have hnext : keys.take j.toNat ++ [key] = keys.take (j + 1).toNat := by
      have hsum : (j + 1).toNat = j.toNat + 1 := by omega
      rw [hsum, List.take_add_one, Hk]; rfl
    rw [hnext]
    iexists _, _
    iframe
    ipureintro; omega
  iintro ⟨%sl, %k0, all, u, Hsl, Hcap, -⟩ Hr
  rw [List.take_of_length_le (by omega)]
  wp_auto
  wp_apply wp_Strings sl keys $$ [Hsl] as %xs ⟨Hsl, %hxs, %hsorted⟩
  · iframe Hsl
    ipureintro
    rw [hperm.length_eq]; exact hb'
  have hxl := flags.sorted_of_keys hl Hnd (fun k => (Hmem k).trans (hm k).symm) hxs hsorted
  subst hxl
  wp_apply wp_Join sl st.texts (DFrac.own 1) go!"," $$ [Hsl] as Hsl
  · iframe Hsl
    ipureintro; exact hj
  unfold flags.joinComma
  iapply HΦ
  iexists r, us, a
  iframe Hp Hus Ha
  isplitl
  · iexists m
    iframe Hr
    ipureintro; exact hm
  ipureintro; exact hl

end proof

end EtcdGrove
end Perennial
