/-
The proof of `getScheme.spec` (`Spec/net/url/getScheme.lean`).
-/
module

public import Spec.net.url.getScheme
public import Perennial.Spec.errors.New

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

private theorem w64_eq_zero_iff (i : w64) (h : 0 ≤ sint.Z i) : i = W64 0 ↔ sint.nat i = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h'; word

private theorem aux_step (raw : GoString) (n : Nat) (x : w8) (cs : List w8)
    (h : isLetter x = true ∨ (isLetter x = false ∧ isSchemeRest x = true ∧ n ≠ 0)) :
    getSchemeAux raw n (x :: cs) = getSchemeAux raw (n + 1) cs := by
  rcases h with h | ⟨h1, h2, h3⟩
  · simp [getSchemeAux, h]
  · simp [getSchemeAux, h1, h2, h3]

private theorem aux_rest0 (raw : GoString) (x : w8) (cs : List w8)
    (h1 : isLetter x = false) (h2 : isSchemeRest x = true) :
    getSchemeAux raw 0 (x :: cs) = some ([], raw) := by
  simp [getSchemeAux, h1, h2]

private theorem aux_colon0 (raw : GoString) (x : w8) (cs : List w8)
    (h1 : isLetter x = false) (h2 : isSchemeRest x = false) (h3 : x = W8 58) :
    getSchemeAux raw 0 (x :: cs) = none := by
  rw [getSchemeAux, if_neg (by simp [h1]), if_neg (by simp [h2]), if_pos h3, if_pos rfl]

private theorem aux_colon (raw : GoString) (n : Nat) (x : w8) (cs : List w8)
    (h1 : isLetter x = false) (h2 : isSchemeRest x = false) (h3 : x = W8 58) (hn : n ≠ 0) :
    getSchemeAux raw n (x :: cs) = some (raw.take n, raw.drop (n + 1)) := by
  rw [getSchemeAux, if_neg (by simp [h1]), if_neg (by simp [h2]), if_pos h3, if_neg hn]

private theorem aux_other (raw : GoString) (n : Nat) (x : w8) (cs : List w8)
    (h1 : isLetter x = false) (h2 : isSchemeRest x = false) (h3 : x ≠ W8 58) :
    getSchemeAux raw n (x :: cs) = some ([], raw) := by
  rw [getSchemeAux, if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg h3]

set_option hygiene false in
/-- A byte class fact from the branch conditions. -/
local macro "cls" : tactic => `(tactic| (
  try simp only [eq_comm (a := true), decide_eq_true_eq] at *
  (try unfold isLetter)
  (try unfold isSchemeRest)
  try simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and, ne_eq]
  first | decide | assumption | word | (left; word) | (and_intros <;> first | word | assumption)))

set_option hygiene false in
/-- A continued iteration. -/
local macro "gs_cont" : tactic => `(tactic| (
  wp_for_post
  iframe
  iexists _
  iframe
  ipureintro
  refine ⟨by word, by word, ?_⟩
  try simp only [eq_comm (a := true), decide_eq_true_eq] at *
  rw [hn, Haux]
  apply aux_step
  first
    | (left; cls)
    | (right; and_intros
       · cls
       · cls
       · intro h
         have : i = W64 0 := by word
         contradiction)))

set_option hygiene false in
/-- A return of `"", rawURL, nil`. -/
local macro "gs_ret" : tactic => `(tactic| (
  wp_for_post
  iapply HΦ
  ipureintro
  try simp only [eq_comm (a := true), decide_eq_true_eq] at *
  try rw [show sint.nat (W64 0) = 0 from rfl] at Haux
  rw [Haux]
  first
    | (rw [aux_rest0 raw _ _ ?_ ?_]
       · first | exact ⟨rfl, rfl, rfl⟩ | simp
       · cls
       · cls)
    | (rw [aux_other raw _ _ _ ?_ ?_ ?_]
       · first | exact ⟨rfl, rfl, rfl⟩ | simp
       · cls
       · cls
       · cls)))

set_option maxHeartbeats 1000000 in
theorem getScheme.wp_proof (wp_New : errors.New.spec (GF := GF) (hG := hG)) :
    getScheme.spec (GF := GF) (hG := hG) := by
  intro raw
  wp_start
  wp_auto
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ raw.length ∧
        getSchemeF raw = getSchemeAux raw (sint.nat i) (raw.drop (sint.nat i))⌝ :
      IProp GF) $$ [i]
  · iexists W64 0
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; rfl
  wp_for HI
  wp_apply wp_string_len as %Hl
  by_cases hlt : sint.Z i < sint.Z (W64 (raw.length : Int))
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    have hi : sint.nat i < raw.length := by word
    obtain ⟨x, hx⟩ : ∃ x, raw[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hi.1), hx]
    have hdrop : raw.drop (sint.nat i) = x :: raw.drop (sint.nat i + 1) :=
      List.drop_eq_getElem_cons (by omega) |>.trans (by rw [(List.getElem?_eq_some_iff.1 hx).2])
    have hn : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have Haux := Hi.2.2
    rw [hdrop] at Haux
    repeat' (first | wp_if_destruct | wp_auto)
    all_goals (try (exfalso; (try simp only [eq_comm (a := true), decide_eq_true_eq] at *); word; done))
    all_goals (try (gs_cont; done))
    all_goals (try (gs_ret; done))
    all_goals (try simp only [eq_comm (a := true), decide_eq_true_eq] at Hif)
    all_goals (try (exfalso; word; done))
    -- `:` at index 0: the error
    all_goals (try (
      rw [show sint.nat (W64 0) = 0 from rfl] at Haux
      wp_apply wp_New as %e ⟨%_, _⟩
      try wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [Haux, aux_colon0 raw _ _ ?_ ?_ Hif]
      · simp
      · cls
      · cls
      done))
    -- `:` at index `i > 0`: the scheme and the rest
    all_goals (
      rw [if_pos (by word)]
      wp_auto
      wp_apply wp_string_len as %_
      try wp_auto
      rw [if_pos (by word)]
      try wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [Haux, aux_colon raw _ _ _ ?_ ?_ ?_ ?_]
      · have hL : sint.nat (W64 (raw.length : Int)) = raw.length := by word
        simp only [Nat.sub_zero, List.drop_zero, hL, hn, and_true, true_and]
        apply List.take_of_length_le; simp
      · cls
      · cls
      · cls
      · intro h
        have : i = W64 0 := by word
        contradiction)
  · have hi : sint.nat i = raw.length := by
      have h1 := Hi.2.1
      have h2 : ¬ sint.Z i < (raw.length : Int) := by
        have : sint.Z (W64 (raw.length : Int)) = (raw.length : Int) := by word
        rw [← this]; exact hlt
      have h3 : ((sint.nat i : Nat) : Int) = sint.Z i := Int.toNat_of_nonneg Hi.1
      omega
    simp only [hlt, decide_false, false_neq_true, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have := Hi.2.2
    rw [hi, List.drop_length] at this
    iapply HΦ
    ipureintro
    rw [this]
    simp [getSchemeAux]

end proof

end net.url
end Perennial
