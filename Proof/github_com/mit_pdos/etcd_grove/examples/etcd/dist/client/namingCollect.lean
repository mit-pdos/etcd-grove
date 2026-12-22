/-
Proof of `namingCollect.spec`: `got` is what the channel's values so far report (`resGot`), extended by each value
(`resGot_step`).
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingCollect
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
theorem namingCollect.wp_proof : namingCollect.spec (GF := GF) (hG := hG) := by
  intro wch key target γ γn σ₀ h₀
  wp_start as ⟨#Hp0, #Hch, Hr⟩
  iapply wp_fupd
  wp_auto
  ihave HI : (∃ (n c : Nat) (g : List EpUp) (sl ups0 : GoSlice) (ls : List Loc), "Hr" ∷ epConsumer γn n c ∗
      "#Hg" ∷ resGot γ target σ₀ n c g ∗ "got" ∷ got_ptr ↦ sl ∗ "ups" ∷ ups_ptr ↦ ups0 ∗ "Hsl" ∷ sl ↦* ls ∗
      "Hcap" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗ "#Hls" ∷ [∗list] l;u ∈ ls;g, l ↦□ u.val : IProp GF) $$ [Hr got ups]
  · iexists 0, σ₀.rev, [], slice.nil, _, []
    iframe
    isplitl []
    · iunfold resGot
      ileft; ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  wp_for HI
  wp_apply (wp_epChan_receive wch γ target γn σ₀ n c) $$ [$Hch $Hr] as %v %ok H
  cases ok with
  | false =>
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    imodintro
    iapply HΦ
    iintro %h; cases h
  | true =>
  simp only [↓reduceIte]
  icases H with ⟨%us, %c', #Hus, #Hst, Hr⟩
  ihave ⟨%hcc, #Hsin⟩ := resGot_step γ target σ₀ n c c' g us h₀ $$ [$Hp0 $Hg $Hst]
  iunfold updsAt at Hus
  icases Hus with ⟨%vls, #Hvls, #Hvu⟩
  ihave %Hvlen := BigSepL2.bigSepL2_length $$ Hvu
  ihave %Hvl := ownSlice_len $$ Hvls
  (try wp_auto)
  ihave HJ : (∃ (j : w64) (sl' : GoSlice) (u0 : Loc) (ls' : List Loc), "i" ∷ i_ptr ↦ j ∗ "got" ∷ got_ptr ↦ sl' ∗
      "up" ∷ up_ptr ↦ u0 ∗ "Hsl" ∷ sl' ↦* ls' ∗ "Hcap" ∷ ownSliceCap Loc sl' (DFrac.own 1) ∗
      "#Hls'" ∷ ([∗list] l;u ∈ ls';g ++ us.take (sint.nat j), l ↦□ u.val) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z v.len⌝ : IProp GF) $$ [i got up Hsl Hcap]
  · iexists W64 0, _, _, ls
    iframe
    rw [show us.take (sint.nat (W64 0)) = [] from rfl, List.append_nil]
    iframe Hls
    ipureintro; exact ⟨by word, Hvl.2⟩
  wp_for HJ
  wp_if_destruct
  · have Hj' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.len := ⟨Hj.1, by assumption⟩
    simp only [Hj', _root_.and_self, ↓reduceIte]
    list_elem vls (sint.nat j) as q
    obtain ⟨u, hu⟩ : ∃ u, us[sint.nat j]? = some u := ⟨_, List.getElem?_eq_getElem (by word)⟩
    wp_apply wp_load_slice_index v (sint.Z j) vls DFrac.discard q Hj.1 $$ [Hvls] as -
    · iframe #; ipureintro; exact Hq_lookup
    ihave #Hq := BigSepL2.bigSepL2_lookup Hq_lookup hu $$ Hvu
    ihave #Hq' := Hq
    iStructNamedPrefix Hq' "p"
    (try wp_auto)
    wp_apply wp_slice_literal (V := Loc)
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    (try wp_auto)
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hl1] as %sl2 ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    have hj1 : us.take (sint.nat (j + W64 1)) = us.take (sint.nat j) ++ [u] := by
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hu]; rfl
    ihave #Hls2 : ([∗list] l;u ∈ ls' ++ [q];(g ++ us.take (sint.nat j)) ++ [u], l ↦□ u.val) $$ []
    · iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ (l : Loc) (u : EpUp) => iprop(l ↦□ u.val))).2
      iframe #
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      wp_for_post
      imod ownSlice_persist $$ Hsl with #Hsl
      imodintro
      iapply HΦ
      iintro -
      iexists g ++ us.take (sint.nat j), us.drop (sint.nat j + 1), u, c'
      isplitl []
      · iunfold updsAt
        iexists _
        iframe Hsl Hls2
      isplitl []
      · ipureintro; rfl
      rw [show g ++ us.take (sint.nat j) ++ [u] ++ us.drop (sint.nat j + 1) = g ++ us by
        rw [List.append_assoc, List.append_assoc]
        congr 1
        rw [← List.append_assoc, ← Option.toList_some, ← hu, ← List.take_add_one, List.take_append_drop]]
      iexact Hsin
    · (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _, _, _
      iframe
      rw [hj1, ← List.append_assoc]
      iframe Hls2
      ipureintro; exact ⟨by word, by word⟩
  · (try wp_auto)
    wp_for_post
    iframe
    iexists n + 1, c', g ++ us, _, _, ls'
    iframe
    rw [show us.take (sint.nat j) = us from List.take_of_length_le (by word)]
    iframe Hls'
    iunfold resGot
    iright
    iframe Hsin
    ipureintro; omega

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
