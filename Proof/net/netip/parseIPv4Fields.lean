/- The proof of `Spec/net/netip/parseIPv4Fields.lean`. -/
module
public import Spec.net.netip.parseIPv4Fields
public import Proof.net.netip.Ipv4Text
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem parseIPv4Fields.wp_proof : parseIPv4Fields.spec (GF := GF) (hG := hG) := by
  intro s hs hl f bs hbs
  wp_start as Hf
  wp_auto
  have hsN : sint.nat (W64 (s.length : Int)) = s.length := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (s.length : Int)) ∧
      sint.Z (W64 (s.length : Int)) ≤ (s.length : Int) from ⟨by word, by word, by word⟩)]
  have eall : List.take (sint.nat (W64 (s.length : Int)) - 0) (List.drop 0 s) = s := by
    rw [hsN]; simp
  try rw [eall]
  try wp_auto
  ihave HI : ∃ (pre cur rest bs' : List w8) (pos v : Nat),
      "Hf" ∷ f ↦* bs' ∗ "«$res0»" ∷ «$res0_ptr» ↦ (interface.nil : GoInterface) ∗ "fields" ∷ fields_ptr ↦ f ∗
      "«in»" ∷ in_ptr ↦ s ∗ "pos" ∷ pos_ptr ↦ W64 (pos : Int) ∗ "val" ∷ val_ptr ↦ W64 (v : Int) ∗
      "digLen" ∷ digLen_ptr ↦ W64 (cur.length : Int) ∗ "s" ∷ s_ptr ↦ s ∗
      "i" ∷ i_ptr ↦ W64 ((pre ++ cur.reverse).length : Int) ∗
      "%Hinv" ∷ ⌜s = pre ++ cur.reverse ++ rest ∧ scanOk cur rest pos ∧ Net.digitsVal cur.reverse 0 = some v ∧
        v ≤ 255 ∧ pos ≤ 3 ∧ bs'.length = 4 ∧ pre = fieldsText (bs'.take pos)⌝
    $$ [Hf «$res0» fields «in» pos val digLen s i]
  · iexists [], [], s, bs, 0, 0
    iframe
    ipureintro
    exact ⟨rfl, scanOk_of_host hs, rfl, by omega, by omega, hbs, rfl⟩
  wp_for HI
  obtain ⟨hsplit, hscan, hval, hv255, hpos, hbs', hpre⟩ := Hinv
  wp_apply wp_string_len as -
  have hlen : s.length = (pre ++ cur.reverse).length + rest.length := by
    rw [← List.length_append, ← hsplit]
  have hcl : (pre ++ cur.reverse).length = pre.length + cur.length := by simp
  generalize hidx : (pre ++ cur.reverse).length = n at *
  have hnN : sint.nat (W64 (n : Int)) = n := by word
  have hft : ¬ (#false : val) = #true := fun h => absurd (go.intoVal_inj h) (by decide)
  cases rest with
  | nil =>
    simp only [List.length_nil] at hlen
    rw [decide_eq_false (show ¬ sint.Z (W64 (n : Int)) < sint.Z (W64 (s.length : Int)) by word),
      ite_eq_right (by simp [hft]), ite_eq_left (by simp)]
    have h3 := scan_end hscan
    subst h3
    wp_auto
    ihave %Hfl := ownSlice_len _ _ _ $$ Hf
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 3) ∧ sint.Z (W64 3) < sint.Z f.len by
      rw [hbs'] at Hfl
      word)]
    wp_pures
    wp_apply wp_store_slice_index f _ _ _ $$ [Hf] with Hf
    · iframe Hf; ipureintro
      rw [hbs']; decide
    try wp_auto
    obtain ⟨hdec, -⟩ := octet_dec (scan_cur_end hscan) hval
    obtain ⟨⟨b0, b1, b2, b3⟩, rfl⟩ := V4.of_bytes hbs'
    rw [w8_of_w64 hv255]
    unfold V4.bytes
    simp only [List.set_cons_succ, List.set_cons_zero]
    iapply HΦ $$ %(⟨b0, b1, b2, W8 (v : Int)⟩ : V4)
    isplitl [Hf]
    · iexact Hf
    ipureintro
    rw [hsplit, hpre, hdec, List.append_nil, fieldsText_text]
    unfold dec
    rw [w8_toNat hv255]
    rfl
  | cons c rest =>
    simp only [List.length_cons] at hlen
    have hc : s[n]? = some c := by
      rw [hsplit, List.getElem?_append_right (by omega), hidx, Nat.sub_self]; rfl
    rw [decide_eq_true (show sint.Z (W64 (n : Int)) < sint.Z (W64 (s.length : Int)) by word),
      ite_eq_left (by simp)]
    wp_auto
    have hat : (if 0 ≤ sint.Z (W64 (n : Int)) then s[sint.nat (W64 (n : Int))]? else none) = some c := by
      rw [ite_eq_left (by word), hnN, hc]
    rw [hat]
    simp only []
    wp_auto
    have h48 : uint.Z (W8 48) = 48 := by decide
    have h57 : uint.Z (W8 57) = 57 := by decide
    have hcz : uint.Z c = (c.toNat : Int) := rfl
    by_cases h46 : c.toNat = 46
    · obtain ⟨hcur, hrest, hp3, hscan'⟩ := scan_dot hscan h46
      have hc46 : c = W8 46 := BitVec.eq_of_toNat_eq h46
      rw [decide_eq_false (show ¬ uint.Z (W8 48) ≤ uint.Z c by omega)]
      wp_auto
      rw [hat]
      simp only []
      wp_auto
      rw [decide_eq_true hc46]
      wp_auto
      obtain ⟨d, cur', rfl⟩ : ∃ d cur', cur = d :: cur' := List.exists_cons_of_ne_nil hcur
      obtain ⟨e, rest', rfl⟩ : ∃ e rest', rest = e :: rest' := List.exists_cons_of_ne_nil hrest
      simp only [List.length_cons] at hcl hlen
      have hd := EtcdGrove.netutil.digitsVal_digits _ _ _ hval d (by simp)
      simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      have hd46 : d ≠ W8 46 := fun h => by rw [h] at hd; exact absurd hd (by decide)
      rw [decide_eq_false (show ¬ W64 (n : Int) = W64 0 by word)]
      wp_auto
      wp_apply wp_string_len as -
      rw [decide_eq_false (show ¬ W64 (n : Int) = W64 (s.length : Int) - W64 1 by word)]
      wp_auto
      have hn1 : sint.nat (W64 (n : Int) - W64 1) = n - 1 := by word
      have hatp : (if 0 ≤ sint.Z (W64 (n : Int) - W64 1) then s[sint.nat (W64 (n : Int) - W64 1)]? else none) = some d := by
        rw [ite_eq_left (by word), hn1, hsplit, List.reverse_cons, ← List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by simp only [List.length_append, List.length_reverse]; omega),
          show n - 1 - (pre ++ cur'.reverse).length = 0 by simp only [List.length_append, List.length_reverse]; omega]
        rfl
      rw [hatp]
      simp only []
      wp_auto
      rw [decide_eq_false hd46]
      wp_auto
      rw [decide_eq_false (show ¬ W64 (pos : Int) = W64 3 by word)]
      wp_auto
      ihave %Hfl := ownSlice_len _ _ _ $$ Hf
      rw [hbs'] at Hfl
      rw [ite_eq_left (show 0 ≤ sint.Z (W64 (pos : Int)) ∧ sint.Z (W64 (pos : Int)) < sint.Z f.len by word)]
      wp_pures
      wp_apply wp_store_slice_index f _ _ _ $$ [Hf] with Hf
      · iframe Hf; ipureintro
        rw [hbs']; word
      try wp_auto
      wp_for_post
      isplitl [HΦ]
      · iexact HΦ
      iexists (pre ++ (d :: cur').reverse ++ [c]), [], (e :: rest'), _, (pos + 1), 0
      rw [show (W64 (pos : Int) + W64 1) = W64 ((pos + 1 : Nat) : Int) by word,
        show (W64 (n : Int) + W64 1) = W64 (((pre ++ (d :: cur').reverse ++ [c] ++ ([] : List w8).reverse).length : Nat) : Int) by
          rw [List.reverse_nil, List.append_nil, List.length_append, hidx]; simp only [List.length_singleton]; word]
      iframe
      ipureintro
      refine ⟨by rw [hsplit]; simp, hscan', rfl, by omega, by omega, ?_, ?_⟩
      · rw [List.length_set]; exact hbs'
      · obtain ⟨hdec, -⟩ := octet_dec (scan_cur_dot hscan h46) hval
        have hpn : (sint.Z (W64 (pos : Int))).toNat = pos := by word
        rw [hpn, w8_of_w64 hv255, fieldsText_set _ _ _ (by omega), ← hpre, hdec, hc46]
        unfold dec
        rw [w8_toNat hv255]
    · obtain ⟨hdig, hle, hlead, hscan', hval'⟩ := scan_digit hscan h46 hval
      simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
      rw [decide_eq_true (show uint.Z (W8 48) ≤ uint.Z c by omega)]
      wp_auto
      rw [hat]
      simp only []
      wp_auto
      rw [decide_eq_true (show uint.Z c ≤ uint.Z (W8 57) by omega)]
      wp_auto
      have hnv : W64 (v : Int) * W64 10 + W64 (uint.Z c) - W64 48 = W64 ((v * 10 + (c.toNat - 48) : Nat) : Int) := by
        rw [hcz]; word
      by_cases h1 : W64 (cur.length : Int) = W64 1
      · rw [decide_eq_true h1]
        wp_auto
        rw [decide_eq_false (show ¬ W64 (v : Int) = W64 0 by word)]
        wp_auto
        rw [hat]
        simp only []
        wp_auto
        rw [hnv]
        rw [decide_eq_false (show ¬ sint.Z (W64 255) < sint.Z (W64 ((v * 10 + (c.toNat - 48) : Nat) : Int)) by word)]
        wp_auto
        wp_for_post
        isplitl [HΦ]
        · iexact HΦ
        iexists pre, (c :: cur), rest, bs', pos, (v * 10 + (c.toNat - 48))
        rw [show (W64 (cur.length : Int) + W64 1) = W64 (((c :: cur).length : Nat) : Int) by
            simp only [List.length_cons]; word,
          show (W64 (n : Int) + W64 1) = W64 (((pre ++ (c :: cur).reverse).length : Nat) : Int) by
            simp only [List.length_append, List.length_reverse, List.length_cons]; word]
        iframe
        ipureintro
        exact ⟨by rw [hsplit]; simp, hscan', hval', hle, hpos, hbs', hpre⟩
      · rw [decide_eq_false h1]
        wp_auto
        rw [hat]
        simp only []
        wp_auto
        rw [hnv]
        rw [decide_eq_false (show ¬ sint.Z (W64 255) < sint.Z (W64 ((v * 10 + (c.toNat - 48) : Nat) : Int)) by word)]
        wp_auto
        wp_for_post
        isplitl [HΦ]
        · iexact HΦ
        iexists pre, (c :: cur), rest, bs', pos, (v * 10 + (c.toNat - 48))
        rw [show (W64 (cur.length : Int) + W64 1) = W64 (((c :: cur).length : Nat) : Int) by
            simp only [List.length_cons]; word,
          show (W64 (n : Int) + W64 1) = W64 (((pre ++ (c :: cur).reverse).length : Nat) : Int) by
            simp only [List.length_append, List.length_reverse, List.length_cons]; word]
        iframe
        ipureintro
        exact ⟨by rw [hsplit]; simp, hscan', hval', hle, hpos, hbs', hpre⟩

end net.netip
end Perennial
