/- The proof of `Spec/net/netip/ParseAddr.lean`. -/
module
public import Spec.net.netip.ParseAddr
public import Proof.net.netip.Ipv4Text
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Spec.net.netip.parseIPv4

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem ParseAddr.wp_proof
    (wp_parseIPv4 : parseIPv4.spec (GF := GF) (hG := hG)) : ParseAddr.spec (GF := GF) (hG := hG) := by
  intro s hs
  have hdot : (46 : w8) ∈ s := by
    refine Classical.byContradiction fun hn => ?_
    have h1 := EtcdGrove.netutil.splitBy_free 46 s (fun c hc h => hn (by
      have : c = 46 := BitVec.eq_of_toNat_eq h
      exact this ▸ hc))
    unfold EtcdGrove.netutil.ipv4Host at hs
    rw [h1] at hs
    exact hs
  wp_start as -
  wp_auto
  ihave HI : ∃ (pre rest : List w8),
      "«$res0»" ∷ «$res0_ptr» ↦ (_root_.Perennial.zero_val Addr) ∗ "«$res1»" ∷ «$res1_ptr» ↦ (interface.nil : GoInterface) ∗
      "s" ∷ s_ptr ↦ s ∗ "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗ "%Hinv" ∷ ⌜s = pre ++ rest ∧ (46 : w8) ∈ rest⌝
    $$ [«$res0» «$res1» s i]
  · iexists [], s
    iframe
    ipureintro
    exact ⟨rfl, hdot⟩
  wp_for HI
  obtain ⟨hsplit, hin⟩ := Hinv
  wp_apply wp_string_len as %hl
  obtain ⟨c, rest', rfl⟩ : ∃ c rest', rest = c :: rest' := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hin)
  have hlen : s.length = pre.length + (rest'.length + 1) := by
    rw [hsplit, List.length_append, List.length_cons]
  have hc : s[pre.length]? = some c := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  generalize hidx : pre.length = n at *
  have hnN : sint.nat (W64 (n : Int)) = n := by word
  rw [decide_eq_true (show sint.Z (W64 (n : Int)) < sint.Z (W64 (s.length : Int)) by word), ite_eq_left (by simp)]
  wp_auto
  have hat : (if 0 ≤ sint.Z (W64 (n : Int)) then s[sint.nat (W64 (n : Int))]? else none) = some c := by
    rw [ite_eq_left (by word), hnN, hc]
  rw [hat]
  simp only []
  wp_auto
  by_cases h46 : c = W8 46
  · rw [decide_eq_true h46]
    wp_auto
    wp_apply wp_parseIPv4 s hs as %a %b ⟨#Ha, %hb⟩
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Ha
    ipureintro; exact hb
  · have hd : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
      rcases EtcdGrove.netutil.ipv4Host_bytes hs c (by rw [hsplit]; simp) with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) h46
      · simpa only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] using h
    rw [decide_eq_false h46]
    wp_auto
    rw [decide_eq_false (show ¬ c = W8 58 from fun h => by rw [h] at hd; exact absurd hd (by decide))]
    wp_auto
    rw [decide_eq_false (show ¬ c = W8 37 from fun h => by rw [h] at hd; exact absurd hd (by decide))]
    wp_auto
    wp_for_post
    isplitl [HΦ]
    · iexact HΦ
    iexists (pre ++ [c]), rest'
    rw [show (W64 (n : Int) + W64 1) = W64 (((pre ++ [c]).length : Nat) : Int) by
      rw [List.length_append, hidx]; simp only [List.length_singleton]; word]
    iframe
    ipureintro
    refine ⟨by rw [hsplit]; simp, ?_⟩
    rcases List.mem_cons.1 hin with h | h
    · exact absurd h.symm h46
    · exact h

end net.netip
end Perennial
