/-
The proof of `splitHostPort.spec` (`Spec/net/url/splitHostPort.lean`). Lean-first.
-/
module

public import Spec.net.url.splitHostPort
public import Spec.strings.LastIndexByte
public import Spec.net.url.validOptionalPort
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Spec.strings.HasSuffix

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

theorem splitHostPort.wp_proof
    (hLast : EtcdGrove.strings.LastIndexByte.spec (GF := GF) (hG := hG))
    (hValid : validOptionalPort.spec (GF := GF) (hG := hG))
    (hPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (hSuffix : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG)) :
    splitHostPort.spec (GF := GF) (hG := hG) := by
  intro hp
  wp_start
  wp_auto
  wp_apply hLast as %hlen
  have hbd := internal.bytealg.lastIndexByte_bounds hp (W8 58)
  -- the host and port before the brackets are cut
  wp_join iprop("host" ∷ host_ptr ↦ (splitPortF hp).1 ∗ "port" ∷ port_ptr ↦ (splitPortF hp).2)
    with [host port colon] as ⟨host, port⟩
  · have h1 : internal.bytealg.lastIndexByte hp (W8 58) = -1 := by word
    rw [show splitPortF hp = (hp, []) by unfold splitPortF; rw [h1, if_neg (by simp)]]
    iframe
  · have h1 : internal.bytealg.lastIndexByte hp (W8 58) ≠ -1 := by intro h; exact Hif (by rw [h])
    obtain ⟨n, hn⟩ : ∃ n : Nat, internal.bytealg.lastIndexByte hp (W8 58) = (n : Int) := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hF : splitPortF hp = if validOptionalPortF (hp.drop n) = true then (hp.take n, hp.drop (n + 1)) else (hp, []) := by
      have hne : ((n : Int) ≠ -1) := by omega
      unfold splitPortF
      rw [hn]
      simp only [hne, _root_.ne_eq, _root_.not_false_eq_true, _root_.true_and, Int.toNat_natCast]
    rw [hF]
    rw [hn] at hbd ⊢
    clear hF h1 Hif
    have e1 : sint.nat (W64 (hp.length : Int)) = hp.length := by word
    have e2 : sint.nat (W64 (n : Int)) = n := by word
    have e3 : sint.nat (W64 (n : Int) + W64 1) = n + 1 := by word
    cases hv : validOptionalPortF (hp.drop n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_apply wp_string_len as %_
      rw [ite_eq_left (by word), e1, e2, List.take_of_length_le (by simp)]
      wp_apply hValid
      rw [hv]
      wp_auto
      wp_join_done
    · simp only [↓reduceIte]
      wp_apply wp_string_len as %_
      rw [ite_eq_left (by word), e1, e2, List.take_of_length_le (by simp)]
      wp_apply hValid
      rw [hv]
      wp_auto
      rw [ite_eq_left (by word), e2]
      wp_auto
      wp_apply wp_string_len as %_
      rw [ite_eq_left (by word), e1, e3, List.take_of_length_le (l := hp.drop (n + 1)) (by simp)]
      wp_auto
      wp_join_done
  unfold splitHostPortF unbracketF
  generalize (splitPortF hp).1 = h
  generalize (splitPortF hp).2 = pt
  wp_apply hPrefix $$ [$Hpkg]
  by_cases h1 : go!"[" <+: h
  · rw [decide_eq_true h1]
    wp_auto
    wp_apply hSuffix
    by_cases h2 : go!"]" <:+ h
    · rw [decide_eq_true h2]
      wp_auto
      wp_apply wp_string_len as %hl
      have hlen2 : 2 ≤ h.length := by
        obtain ⟨t, rfl⟩ := h1
        cases t with
        | nil => exact absurd h2 (by decide)
        | cons x t => simp only [List.cons_append, List.nil_append, List.length_cons]; omega
      rw [if_pos ⟨h1, h2⟩]
      rw [ite_eq_left (by word), show sint.nat (W64 (h.length : Int) - W64 1) - 1 = h.length - 2 by word]
      wp_auto
      iapply HΦ; itrivial
    · rw [decide_eq_false h2]
      wp_auto
      rw [if_neg (fun hh => h2 hh.2)]
      iapply HΦ; itrivial
  · rw [decide_eq_false h1]
    wp_auto
    rw [if_neg (fun hh => h1 hh.1)]
    iapply HΦ; itrivial

end proof

end net.url
end Perennial
