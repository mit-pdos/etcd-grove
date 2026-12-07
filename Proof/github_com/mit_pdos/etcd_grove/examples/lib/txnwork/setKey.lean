/-
Lean-first (no Rocq counterpart).

The proof of `setKey`: the entries before `find`'s place, the new entry, then the entries from
the place on, past `k`'s old entry if it is there (`ownSlice_split_all`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.setKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.find
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem setKey.wp_proof (wp_find : find.spec (GF := GF) (hG := hG)) :
    setKey.spec (GF := GF) (hG := hG) := by
  intro sl es dq k r
  wp_start as ⟨Hs, %Hsort, %Hlen⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_find sl es dq k $$ [$Hs] as Hs
  · ipureintro; exact Hsort
  have Hle := findL_le es k
  have Hi0 : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) ≤ sint.Z sl.len := by
    constructor <;> word
  have Hin : sint.nat (W64 ↑(findL es k)) = findL es k := by word
  wp_apply wp_slice_make3 (V := entry) (W64 0) (sl.len + W64 1) (by constructor <;> word)
    as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  ihave %Hwf := ownSlice_wf $$ Hs
  icases (ownSlice_split_all (W64 ↑(findL es k)) sl dq es Hi0).1 $$ Hs with ⟨H1, H2⟩
  rw [Hin]
  have Hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 ↑(findL es k)) ∧
      sint.Z (W64 ↑(findL es k)) ≤ sint.Z sl.cap := by
    refine ⟨?_, ?_, ?_⟩ <;> word
  simp only [Hb1, _root_.and_self, ↓reduceIte]
  wp_apply wp_slice_append $$ [$Ho $Hocap $H1] as %o1 ⟨Ho, Hocap, H1⟩
  have Hsp := ownSlice_split_all (GF := GF) (W64 ↑(findL es k)) sl dq es Hi0
  rw [Hin] at Hsp
  ihave Hs := Hsp.2 $$ [$H1 $H2]
  wp_apply wp_slice_literal (l := [(⟨k, r⟩ : entry)])
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hl1, _⟩
  wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) < sint.Z sl.len := by
      constructor <;> word
    list_elem es (findL es k) as x
    have Hx' : es[(sint.Z (W64 ↑(findL es k))).toNat]? = some x := by
      rw [show (sint.Z (W64 ↑(findL es k))).toNat = findL es k by word]; exact Hx_lookup
    simp only [Hb', _root_.and_self, ↓reduceIte]
    icases entry_key_acc sl es dq _ x Hb'.1 Hx' $$ Hs with ⟨Hk, Hc⟩
    wp_auto
    ihave Hs := Hc $$ Hk
    wp_if_destruct
    · have Hjb : 0 ≤ sint.Z (W64 ↑(findL es x.key') + W64 1) ∧ sint.Z (W64 ↑(findL es x.key') + W64 1) ≤ sint.Z sl.len := by
        constructor <;> word
      icases (ownSlice_split_all (W64 ↑(findL es x.key') + W64 1) sl dq es Hjb).1 $$ Hs with ⟨H1, H2⟩
      have Hb2 : 0 ≤ sint.Z (W64 ↑(findL es x.key') + W64 1) ∧ sint.Z (W64 ↑(findL es x.key') + W64 1) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
        refine ⟨Hjb.1, Hjb.2, ?_⟩; word
      simp only [Hb2, _root_.and_self, ↓reduceIte]
      wp_apply wp_slice_append $$ [$Ho $Hocap $H2] as %o3 ⟨Ho, Hocap, H2⟩
      ihave Hs := (ownSlice_split_all (W64 ↑(findL es x.key') + W64 1) sl dq es Hjb).2 $$ [$H1 $H2]
      iapply HΦ
      have Hset : setKeyL es x.key' r = [] ++ List.take (findL es x.key') es ++ [⟨x.key', r⟩] ++ List.drop (sint.nat (W64 ↑(findL es x.key') + W64 1)) es := by
        rw [show sint.nat (W64 ↑(findL es x.key') + W64 1) = findL es x.key' + 1 by word]; simp [setKeyL, Hx_lookup]
      rw [Hset]
      iframe
    · have Hjb : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) ≤ sint.Z sl.len := by
        constructor <;> word
      icases (ownSlice_split_all (W64 ↑(findL es k)) sl dq es Hjb).1 $$ Hs with ⟨H1, H2⟩
      have Hb2 : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
        refine ⟨Hjb.1, Hjb.2, ?_⟩; word
      simp only [Hb2, _root_.and_self, ↓reduceIte]
      wp_apply wp_slice_append $$ [$Ho $Hocap $H2] as %o3 ⟨Ho, Hocap, H2⟩
      ihave Hs := (ownSlice_split_all (W64 ↑(findL es k)) sl dq es Hjb).2 $$ [$H1 $H2]
      iapply HΦ
      have Hset : setKeyL es k r = [] ++ List.take (findL es k) es ++ [⟨k, r⟩] ++ List.drop (sint.nat (W64 ↑(findL es k))) es := by
        rw [Hin]; simp [setKeyL, Hx_lookup, Hif]
      rw [Hset]
      iframe
  · have Hjb : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) ≤ sint.Z sl.len := by
      constructor <;> word
    icases (ownSlice_split_all (W64 ↑(findL es k)) sl dq es Hjb).1 $$ Hs with ⟨H1, H2⟩
    have Hb2 : 0 ≤ sint.Z (W64 ↑(findL es k)) ∧ sint.Z (W64 ↑(findL es k)) ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
      refine ⟨Hjb.1, Hjb.2, ?_⟩; word
    simp only [Hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_slice_append $$ [$Ho $Hocap $H2] as %o3 ⟨Ho, Hocap, H2⟩
    ihave Hs := (ownSlice_split_all (W64 ↑(findL es k)) sl dq es Hjb).2 $$ [$H1 $H2]
    iapply HΦ
    have Hset : setKeyL es k r = [] ++ List.take (findL es k) es ++ [⟨k, r⟩] ++ List.drop (sint.nat (W64 ↑(findL es k))) es := by
      have : es.length ≤ findL es k := by word
      rw [Hin]; simp [setKeyL, List.getElem?_eq_none this]
    rw [Hset]
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
