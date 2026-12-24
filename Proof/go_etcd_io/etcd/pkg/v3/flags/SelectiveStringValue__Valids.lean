/-
`(*SelectiveStringValue).Valids` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__Valids
public import Perennial.Spec.sort.Strings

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

theorem flags.SelectiveStringValue.Valids.wp_proof
    (wp_Strings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG)) :
    flags.SelectiveStringValue.Valids.spec (GF := GF) (hG := hG) := by
  intro p valids l v hset hb'
  have hl := hset.1
  wp_start as H
  unfold flags.ownSelective flags.ownKeys
  icases H with ⟨%r, Hp, %m, Hr, %hm0⟩
  have hm : ∀ k, k ∈ l ↔ (m !! k).isSome := fun k => (hset.2 k).trans (hm0 k)
  have hnd : l.Nodup := flags.sorted_nodup hl
  wp_auto
  wp_apply wp_map_len_lt $$ Hr as ⟨Hr, %Hsz⟩
  wp_apply wp_slice_make3 (V := GoString) (W64 0) (W64 (GMap.size m)) (by word) as %s0 ⟨Hs0, Hcap0, -⟩
  wp_auto
  wp_apply (wp_map_for_range (K := GoString) (V := Unit) (fun keys (j : Int) => iprop(
      ∃ (sl : GoSlice) (k0 : GoString), s_ptr ↦ sl ∗ k_ptr ↦ k0 ∗ sl ↦* keys.take j.toNat ∗
        ownSliceCap GoString sl (DFrac.own 1) ∗ ⌜0 ≤ j⌝))) $$ Hr
  iintro %keys %Hkeys
  obtain ⟨Hmem, Hsize, Hnd⟩ := Hkeys
  have hperm : keys.Perm l := (List.perm_ext_iff_of_nodup Hnd hnd).2 fun k => (Hmem k).trans (hm k).symm
  isplitl [s k Hs0 Hcap0]
  · iexists _, _
    iframe s k
    isplitl [Hs0]
    · iExactEq Hs0; rfl
    isplitl
    · iapply ownSliceCapZero_ownSliceCap $$ Hcap0
    ipureintro; decide
  isplitr
  · imodintro
    iintro %j %key %u %Hk ⟨%sl, %k0, s, k, Hsl, Hcap, %hj⟩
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
  iintro ⟨%sl, %k0, s, k, Hsl, Hcap, -⟩ Hr
  rw [List.take_of_length_le (by omega)]
  wp_auto
  wp_apply wp_Strings sl keys $$ [Hsl] as %xs ⟨Hsl, %hxs, %hsorted⟩
  · iframe Hsl
    ipureintro
    rw [hperm.length_eq]; exact hb'
  obtain rfl := flags.sorted_of_keys hl Hnd (fun k => (Hmem k).trans (hm k).symm) hxs hsorted
  iapply HΦ
  iframe Hsl
  iexists r
  iframe Hp
  iexists m
  iframe Hr
  ipureintro; exact hm0

end proof

end EtcdGrove
end Perennial
