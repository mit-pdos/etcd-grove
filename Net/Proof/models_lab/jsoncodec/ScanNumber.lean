/-
`jsoncodec.scanNumber` against `JsonScan.numL` (an internal function: `scanScalar` uses this
lemma). Ported from dsverify-lab's `examples/vr/proof/VsrProof/Proof/jsoncodec/GoNumber.lean`
(lab master 915f964).
-/
module

public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

/-- `scanNumber`'s state at a join point: it falls through with `j` at a `jv` such that `P jv`
and the rest of its resources, or it has returned with the post. -/
private def snQ (Φ : val → IProp GF) (b : GoSlice) (dq : DFrac) (bs : List w8) (eof : Bool) (N : Nat × Nat)
    (r0 r1 ep bp np jp : Loc) (P : w64 → Prop) : val → IProp GF := fun v =>
  iprop((⌜v = executeVal⌝ ∗ ∃ jv, ⌜P jv⌝ ∗ jp ↦ jv ∗ r0 ↦ zero_val w64 ∗ r1 ↦ zero_val w64 ∗
      ep ↦ eof ∗ bp ↦ b ∗ np ↦ b.len ∗ b ↦*{dq} bs ∗
      (b ↦*{dq} bs -∗ Φ (PairV #(W64 (N.1 : Int)) #(W64 (N.2 : Int))))) ∨
    (⌜v = returnVal #()⌝ ∗ ∃ (a c : w64), r0 ↦ a ∗ r1 ↦ c ∗ jp ↦ c ∗ ep ↦ eof ∗ bp ↦ b ∗
      np ↦ b.len ∗ Φ (PairV #a #c)))

set_option hygiene false in
/-- In a case of a join at `snQ`: fall through with `j` at `jv` (`pf : P jv`). -/
local macro "sn_fall " jv:term ", " pf:term : tactic => `(tactic| (
  unfold snQ
  ileft
  isplitl []
  · ipureintro; rfl
  iexists $jv
  iframe
  ipureintro
  exact $pf))

set_option hygiene false in
/-- In a case of a join at `snQ`: the case has returned the pair `e` says `N` is (the pair is
read off `$res0` and `$res1`). -/
local macro "sn_ret " e:term : tactic => `(tactic| (
  unfold snQ
  iright
  isplitl []
  · ipureintro; rfl
  iexists _, _
  isplitl [«$res0»]
  · iexact «$res0»
  isplitl [«$res1»]
  · iexact «$res1»
  iframe
  fin_ret $e))

set_option hygiene false in
/-- The continuation of a join at `snQ`: `j` at `jv` with `hK`, `hjl` (`P jv`), or the post if the
cases returned. -/
local macro "sn_join " jv:rcasesPat ", " hK:rcasesPat ", " hjl:rcasesPat : tactic => `(tactic| (
  unfold snQ
  iintro (⟨%Hv, %($jv), ⟨%($hK), %($hjl)⟩, j, «$res0», «$res1», eof, b, n, Hs, HΦ⟩ |
    ⟨%Hv, %a, %c, «$res0», «$res1», j, eof, b, n, HΦ⟩)
  rotate_left
  · subst Hv; wp_auto; iexact HΦ
  subst Hv
  wp_auto))

set_option maxHeartbeats 4000000 in
/-- `scanNumber(b, i, eof)`. -/
theorem scanNumber.wp_proof (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (eof : Bool)
    (hi : uint.nat i < bs.length) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (App (Val (@! models_lab.jsoncodec.scanNumber)) (Val #b)) (Val #i))
        (Val #eof))
    {{ RET (PairV #(W64 ((JsonScan.numL (bs.drop (uint.nat i)) (uint.nat i) eof).1 : Int))
          #(W64 ((JsonScan.numL (bs.drop (uint.nat i)) (uint.nat i) eof).2 : Int)));
        b ↦*{dq} bs }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  generalize hN : JsonScan.numL (bs.drop (uint.nat i)) (uint.nat i) eof = N
  simp only [models_lab.jsoncodec.Done, models_lab.jsoncodec.More,
    models_lab.jsoncodec.Bad]
  wp_auto
  ldidx i, c0, Hc0
  -- the sign: `j` falls through at `jv` with `N = intL …` there, or the case returns
  wp_join (Q := snQ Φ b dq bs eof N «$res0_ptr» «$res1_ptr» eof_ptr b_ptr n_ptr j_ptr
      (fun jv => N = JsonScan.intL (bs.drop (uint.nat jv)) (uint.nat jv) eof ∧
        uint.nat jv < bs.length)) with [-]
  · have hneg := JsonScan.numL_neg bs eof _ (by rw [Hc0]; rfl)
    rw [hN] at hneg
    wp_if_destruct
    · have e : N = (1, uint.nat i + 1) := by
        rw [hneg, List.getElem?_eq_none (by word)]
      sn_ret e
    ldidx (i + W64 1), d, Hd
    wp_apply isDigit.wp_proof d
    by_cases hdd : JsonScan.isDig d = false
    · simp only [hdd]
      wp_auto
      have e : N = (2, uint.nat i + 1) := by
        rw [hneg, show uint.nat i + 1 = uint.nat (i + W64 1) by word, Hd]; simp [hdd]
      sn_ret e
    simp only [Bool.not_eq_false] at hdd
    simp only [hdd]
    wp_auto
    have hK : N = JsonScan.intL (bs.drop (uint.nat (i + W64 1))) (uint.nat (i + W64 1)) eof := by
      rw [hneg, show uint.nat i + 1 = uint.nat (i + W64 1) by word, Hd]; simp [hdd]
    sn_fall (i + W64 1), ⟨hK, by word⟩
  · have hK : N = JsonScan.intL (bs.drop (uint.nat i)) (uint.nat i) eof := by
      rw [← hN]; exact JsonScan.numL_pos bs eof _ c0 Hc0 (by intro h; apply Hif; rw [h]; rfl)
    sn_fall i, ⟨hK, hi⟩
  sn_join jv, hK, hjl
  -- the integer part: `j` falls through at `jv2` with `N = fracL …` there
  ldidx jv, c1, Hc1
  wp_join (Q := snQ Φ b dq bs eof N «$res0_ptr» «$res1_ptr» eof_ptr b_ptr n_ptr j_ptr
      (fun jv2 => N = JsonScan.fracL (bs.drop (uint.nat jv2)) (uint.nat jv2) eof ∧
        uint.nat jv2 ≤ bs.length)) with [-]
  · have hK2 : N = JsonScan.fracL (bs.drop (uint.nat (jv + W64 1))) (uint.nat (jv + W64 1)) eof := by
      rw [hK, JsonScan.intL_zero bs eof _ (by rw [Hc1]; rfl),
        show uint.nat (jv + W64 1) = uint.nat jv + 1 by word]
    sn_fall (jv + W64 1), ⟨hK2, by word⟩
  · wp_apply scanDigits.wp_proof b dq bs jv (by omega) $$ Hs as Hs
    rw [JsonScan.digitsL_drop]
    have hde := digEnd_le bs (uint.nat jv) (by omega)
    have hdz : uint.nat (W64 (JsonScan.digEnd bs (uint.nat jv) : Int)) =
        JsonScan.digEnd bs (uint.nat jv) := by word
    have hK2 : N = JsonScan.fracL (bs.drop (uint.nat (W64 (JsonScan.digEnd bs (uint.nat jv) : Int))))
        (uint.nat (W64 (JsonScan.digEnd bs (uint.nat jv) : Int))) eof := by
      rw [hK, JsonScan.intL_dig bs eof _ c1 Hc1 (by intro h; apply Hif; rw [h]; rfl), hdz]
    sn_fall (W64 (JsonScan.digEnd bs (uint.nat jv) : Int)), ⟨hK2, by rw [hdz]; exact hde⟩
  sn_join jv2, hK2, hjl2
  -- the end after the integer part
  wp_if_destruct
  · have hend : bs.length ≤ uint.nat b.len := by word
    rw [JsonScan.fracL_end bs eof _ hend] at hK2
    wp_if_destruct
    · simp [JsonScan.endS] at hK2; fin_ret hK2
    · simp [JsonScan.endS] at hK2; fin_ret hK2
  have hjl3 : uint.nat jv2 < bs.length := by word
  -- the fraction: `j` falls through at `jv3` with `N = expL …` there, or the case returns
  ldidx jv2, c2, Hc2
  wp_join (Q := snQ Φ b dq bs eof N «$res0_ptr» «$res1_ptr» eof_ptr b_ptr n_ptr j_ptr
      (fun jv3 => N = JsonScan.expL (bs.drop (uint.nat jv3)) (uint.nat jv3) eof ∧
        uint.nat jv3 < bs.length)) with [-]
  · have hdot := JsonScan.fracL_dot bs eof _ (by rw [Hc2]; rfl)
    rw [hdot] at hK2
    wp_if_destruct
    · rw [List.getElem?_eq_none (by word)] at hK2
      sn_ret hK2
    ldidx (jv2 + W64 1), d2, Hd2
    rw [show uint.nat jv2 + 1 = uint.nat (jv2 + W64 1) by word, Hd2] at hK2
    wp_apply isDigit.wp_proof d2
    by_cases hd2 : JsonScan.isDig d2 = false
    · simp only [hd2]
      wp_auto
      simp only [hd2, Bool.not_false, if_true, ite_true] at hK2
      sn_ret hK2
    simp only [Bool.not_eq_false] at hd2
    simp only [hd2]
    wp_auto
    simp only [hd2, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at hK2
    wp_apply scanDigits.wp_proof b dq bs (jv2 + W64 1) (by word) $$ Hs as Hs
    rw [JsonScan.digitsL_drop]
    have hde := digEnd_le bs (uint.nat (jv2 + W64 1)) (by word)
    have hdz : uint.nat (W64 (JsonScan.digEnd bs (uint.nat (jv2 + W64 1)) : Int)) =
        JsonScan.digEnd bs (uint.nat (jv2 + W64 1)) := by word
    wp_if_destruct
    · have hend : bs.length ≤ JsonScan.digEnd bs (uint.nat (jv2 + W64 1)) := by
        rw [← hdz]; word
      rw [JsonScan.expL_end bs eof _ hend] at hK2
      wp_if_destruct
      · simp [JsonScan.endS] at hK2; sn_ret hK2
      · simp [JsonScan.endS] at hK2; sn_ret hK2
    have hK3 : N = JsonScan.expL
        (bs.drop (uint.nat (W64 (JsonScan.digEnd bs (uint.nat (jv2 + W64 1)) : Int))))
        (uint.nat (W64 (JsonScan.digEnd bs (uint.nat (jv2 + W64 1)) : Int))) eof := by
      rw [hK2, hdz]
    sn_fall (W64 (JsonScan.digEnd bs (uint.nat (jv2 + W64 1)) : Int)), ⟨hK3, by word⟩
  · have hK3 : N = JsonScan.expL (bs.drop (uint.nat jv2)) (uint.nat jv2) eof := by
      rw [hK2, JsonScan.fracL_nodot bs eof _ c2 Hc2 (by intro h; apply Hif; rw [h]; rfl)]
    sn_fall jv2, ⟨hK3, hjl3⟩
  sn_join jv3, hK3, hjl4
  -- the exponent
  ldidx jv3, c3, Hc3
  wp_if_destruct
  have hK4 := hK3
  rw [JsonScan.expL_e bs eof _ _ Hc3 (Or.inl rfl)] at hK4
  rotate_left
  have hn1 : ¬ c3 = W8 101 := Hif
  ldagain jv3, Hc3
  wp_if_destruct
  have hK4 := hK3
  rw [JsonScan.expL_e bs eof _ _ Hc3 (Or.inr rfl)] at hK4
  rotate_left
  · rw [JsonScan.expL_noe bs eof _ c3 Hc3 (by
      rintro (h | h)
      · apply hn1; rw [h]; rfl
      · apply Hif; rw [h]; rfl)] at hK3
    fin_ret hK3
  -- after `e`: the sign; `j` falls through at `jE` with `N = expAt … jE`
  all_goals
    wp_join (Q := snQ Φ b dq bs eof N «$res0_ptr» «$res1_ptr» eof_ptr b_ptr n_ptr j_ptr
        (fun jE => N = JsonScan.expAt bs eof (uint.nat jE) ∧ uint.nat jE ≤ bs.length)) with [-]
    · ldidx (jv3 + W64 1), sg, Hsg
      rw [show uint.nat jv3 + 1 = uint.nat (jv3 + W64 1) by word, Hsg] at hK4
      simp only at hK4
      wp_if_destruct
      · rw [if_pos (by decide), show uint.nat jv3 + 2 = uint.nat (jv3 + W64 1 + W64 1) by word] at hK4
        sn_fall (jv3 + W64 1 + W64 1), ⟨hK4, by word⟩
      have hn43 : ¬ sg = W8 43 := Hif
      ldagain (jv3 + W64 1), Hsg
      wp_if_destruct
      · rw [if_pos (by decide), show uint.nat jv3 + 2 = uint.nat (jv3 + W64 1 + W64 1) by word] at hK4
        sn_fall (jv3 + W64 1 + W64 1), ⟨hK4, by word⟩
      have hn45 : ¬ sg = W8 45 := Hif
      rw [if_neg (by
        rintro (h | h)
        · apply hn43; rw [h]; rfl
        · apply hn45; rw [h]; rfl)] at hK4
      sn_fall (jv3 + W64 1), ⟨hK4, by word⟩
    · rw [List.getElem?_eq_none (by word)] at hK4
      simp only at hK4
      rw [show uint.nat jv3 + 1 = uint.nat (jv3 + W64 1) by word] at hK4
      sn_fall (jv3 + W64 1), ⟨hK4, by word⟩
    sn_join jE, hK4, hjEl
  -- the exponent's digits
  all_goals
    unfold JsonScan.expAt at hK4
    wp_if_destruct
    · rw [show uint.nat b.len = bs.length by word, List.getElem?_eq_none (Nat.le_refl _)] at hK4
      simp only at hK4
      fin_ret hK4
    have hjE' : uint.nat jE < bs.length := by word
    ldidx jE, d3, Hd3
    rw [Hd3] at hK4
    simp only at hK4
    wp_apply isDigit.wp_proof d3
    by_cases hd3 : JsonScan.isDig d3 = false
    · simp only [hd3]
      wp_auto
      simp only [hd3, Bool.not_false, if_true, ite_true] at hK4
      fin_ret hK4
    simp only [Bool.not_eq_false] at hd3
    simp only [hd3]
    wp_auto
    simp only [hd3, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at hK4
    wp_apply scanDigits.wp_proof b dq bs jE (by omega) $$ Hs as Hs
    rw [JsonScan.digitsL_drop]
    have hde := digEnd_le bs (uint.nat jE) (by omega)
    wp_if_destruct
    · have hend : bs.length ≤ JsonScan.digEnd bs (uint.nat jE) := by word
      rw [if_pos hend] at hK4
      wp_if_destruct
      · simp [JsonScan.endS] at hK4; fin_ret hK4
      · simp [JsonScan.endS] at hK4; fin_ret hK4
    · have hend : ¬ bs.length ≤ JsonScan.digEnd bs (uint.nat jE) := by word
      rw [if_neg hend] at hK4
      fin_ret hK4

end spec


end models_lab.jsoncodec
end Perennial
