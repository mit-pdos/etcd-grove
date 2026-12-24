module

public import Spec.encoding.json.Codec.Decoder__badStart_reader
public import Spec.encoding.json.Codec.skipSpace
public import Proof.encoding.json.ValidLemmas

@[expose] public section
noncomputable section
namespace Perennial.encoding.json.Decoder
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [encoding.json.Assumptions]

theorem firstBadStart (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF)
    (fetch : Decoder.fetch_reader.spec rd S E)
    (skip : skipSpace.spec (hG := hG)) :
    firstBadStart.spec rd S E := by
  intro dec d bs dead xe ue hr hne hoff
  wp_start as ⟨#Hue, #Heof, Hd, Hb, Hcap, Htok⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hcw := ownSliceCap_wf _ _ $$ Hcap
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z d.buf'.len ∧
    sint.Z d.buf'.len ≤ sint.Z d.buf'.cap from ⟨by decide, Hlen.2, Hcw.2⟩)]
  ihave Hb := (ownSlice_trivial_slice d.buf' _ _).1 $$ Hb
  wp_apply skip _ (DFrac.own 1) bs $$ [Hb] with Hb
  · iexact Hb
  ihave Hb := (ownSlice_trivial_slice d.buf' _ _).2 $$ Hb
  -- Only a delimiter inside the buffer can enter the loop.
  generalize hkdef : W64 0 + W64 ↑(leadSpace bs) = k
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z d.buf'.len := by
    have h := leadSpace_le bs
    rw [← hkdef]
    simp only [sint.nat] at Hlen
    word
  wp_join (Q := fun v => iprop(∃ take : Bool, ⌜v = #take ∧
      (take = true → sint.Z k < sint.Z d.buf'.len)⌝ ∗ dec_ptr ↦ dec ∗
      dec ↦ d ∗ p_ptr ↦ k ∗ d.buf' ↦* bs))
    at (If (Val _) _ _) with [dec Hd p Hb]
  · wp_if_destruct
    · have hlt : sint.Z k < sint.Z d.buf'.len := by simpa using Hif
      have hi : (sint.Z k).toNat < bs.length := by
        rw [Hlen.1]; exact (Int.toNat_lt_toNat (Int.lt_of_le_of_lt hk.1 hlt)).2 hlt
      rw [ite_eq_left (And.intro hk.1 hlt)]
      wp_apply wp_load_slice_index _ _ _ _ bs[(sint.Z k).toNat] hk.1 $$ [Hb] with Hb
      · iframe; ipureintro; exact List.getElem?_eq_getElem hi
      wp_if_destruct
      · iexists true; iframe; ipureintro; exact ⟨rfl, fun _ => hlt⟩
      · rw [ite_eq_left (And.intro hk.1 hlt)]
        wp_apply wp_load_slice_index _ _ _ _ bs[(sint.Z k).toNat] hk.1 $$ [Hb] with Hb
        · iframe; ipureintro; exact List.getElem?_eq_getElem hi
        iexists _; iframe; ipureintro; exact ⟨rfl, fun _ => hlt⟩
    · iexists false; iframe; ipureintro; exact ⟨rfl, by simp⟩
  rename_i v
  iintro ⟨%take, ⟨%Hv, %Ht⟩, dec, Hd, p, Hb⟩
  subst Hv
  wp_auto
  wp_if_destruct
  · wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iexists d, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  have hlt := Ht (by simp)
  ihave HI : (∃ (j : w64) (q : Decoder) (xs : List w8) (t : Bool),
      dec_ptr ↦ dec ∗ p_ptr ↦ j ∗ dec ↦ q ∗ q.buf' ↦* xs ∗
      ownSliceCap w8 q.buf' (DFrac.own 1) ∗ S t ∗
      ⌜q.r' = d.r' ∧ q.err' = d.err' ∧ firstOffsets q ∧
        0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z q.buf'.len⌝ : IProp GF)
      $$ [dec p Hd Hb Hcap Htok]
  · iexists (k + W64 1), d, bs, dead
    iframe
    ipureintro
    exact ⟨rfl, rfl, hoff, by word⟩
  wp_for HI
  icases HI with ⟨dec, p, Hd, Hb, Hcap, Htok, %Hq⟩
  ihave %Hqc := ownSliceCap_wf _ _ $$ Hcap
  ihave %Hxl := ownSlice_len _ _ _ $$ Hb
  wp_auto
  -- Scan the unread suffix, then restore the full buffer before fetch.
  obtain ⟨hrq, heq, hoq, hj, hjl⟩ := Hq
  rw [ite_eq_left (And.intro hj (And.intro hjl Hqc.2))]
  have hb := And.intro hj (And.intro hjl (Int.le_refl (sint.Z q.buf'.len)))
  icases (ownSlice_slice j q.buf'.len q.buf' (DFrac.own 1) xs hb).1 $$ Hb with ⟨H0, H1, H2⟩
  wp_apply skip _ (DFrac.own 1) (subslice (sint.nat j) (sint.nat q.buf'.len) xs) $$ [H1] with H1
  · iexact H1
  ihave Hb := (ownSlice_slice j q.buf'.len q.buf' (DFrac.own 1) xs hb).2 $$ [H0 H1 H2]
  · iframe
  generalize hpdef : j + W64 ↑(leadSpace (subslice (sint.nat j) (sint.nat q.buf'.len) xs)) = pos
  have hp : 0 ≤ sint.Z pos ∧ sint.Z pos ≤ sint.Z q.buf'.len := by
    rw [← hpdef, ← Hxl.1]
    simp only [subslice, List.take_length]
    have h := leadSpace_le (xs.drop (sint.nat j))
    rw [List.length_drop, Hxl.1] at h
    word
  wp_if_destruct
  · wp_for_post
    wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iexists q, _
    iframe
    ipureintro; exact ⟨hrq, heq⟩
  -- The next buffer contains the current prefix, even after a resize.
  ihave %Hbnd := firstFetchBounds q xs hoq $$ [Hb Hcap]
  · iframe
  wp_apply fetch dec q xs t xe ue (hrq.trans hr) hne Hbnd.1 Hbnd.2
    $$ [Hd Hb Hcap Htok] as %err ⟨%q', %ys, %t', Hd, Hb, Hcap, Htok, %Hfl, Herr⟩
  · iframe; iframe Hue Heof
  obtain ⟨hr', he', hs', hend', ho', _⟩ := Hfl
  cases err with
  | ok i =>
    wp_auto
    wp_for_post
    wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iexists q', _
    iframe
    ipureintro; exact ⟨hr'.trans hrq, he'.trans heq⟩
  | nil =>
    wp_auto
    ihave %Hnext := firstFetchNext q q' xs ys pos hoq hs' hend' ho' $$ [Hb Hcap]
    · iframe
    rw [Hnext.2.1, hoq.1, show sint.nat (0 : w64) = 0 from rfl, List.drop_zero]
    ihave %Hnew := ownSlice_len _ _ _ $$ Hb
    wp_for_post
    iframe
    iexists pos, q', (xs ++ ys), t'
    iframe
    ipureintro
    refine ⟨hr'.trans hrq, he'.trans heq, Hnext.1, hp.1, ?_⟩
    rw [List.length_append, Hxl.1] at Hnew
    simp only [sint.nat, sint.Z] at Hnew hp Hxl ⊢
    omega

end Perennial.encoding.json.Decoder
