/- Lean-first (no Rocq counterpart).

`epaxosnet.host`'s proof (the kit's, until 2026-12-01 in `ServeHelpers.lean`): the loop from the last byte down to the first `:`, `hostAux` of the bytes left to search.
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.host
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open epaxos_dist

theorem host.wp_proof : host.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜-1 ≤ sint.Z i ∧ sint.Z i < s.length ∧
        hostB s = hostAux s (sint.Z i + 1).toNat⌝ : IProp GF) $$ [i]
  · iexists _
    iframe
    ipureintro
    have h : sint.Z (W64 (s.length : Int) - W64 1) = s.length - 1 := by word
    rw [h]
    refine ⟨by omega, by omega, ?_⟩
    rw [show ((s.length : Int) - 1 + 1).toNat = s.length by omega]
    rfl
  wp_for HI
  by_cases hge : sint.Z (W64 0) ≤ sint.Z i
  · rw [decide_eq_true hge]; simp only [↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z i := by simpa using hge
    have hn : sint.nat i < s.length := by
      have : sint.nat i = (sint.Z i).toNat := rfl
      omega
    obtain ⟨b, hb⟩ : ∃ b, s[sint.nat i]? = some b := ⟨_, List.getElem?_eq_getElem hn⟩
    simp only [h0, ↓reduceIte, hb]
    wp_auto
    by_cases hc : b = W8 58
    · subst hc
      simp only [decide_true]
      wp_auto
      have hsl : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z i ∧ sint.Z i ≤ s.length :=
        ⟨by decide, by simpa using h0, by omega⟩
      simp only [hsl, _root_.and_self, ↓reduceIte]
      wp_auto
      wp_for_post
      have hh : hostB s = (s.drop 0).take (sint.nat i - 0) := by
        rw [Hi.2.2, show (sint.Z i + 1).toNat = sint.nat i + 1 by
          have : sint.nat i = (sint.Z i).toNat := rfl
          omega]
        simp only [hostAux, hb, ↓reduceIte, List.drop_zero, Nat.sub_zero]
      rw [← hh]
      iapply HΦ; itrivial
    · simp only [decide_eq_false hc]
      wp_auto
      wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      have hd : sint.Z (i - W64 1) = sint.Z i - 1 := by word
      rw [hd]
      refine ⟨by omega, by omega, ?_⟩
      rw [Hi.2.2, show (sint.Z i + 1).toNat = sint.nat i + 1 by
          have : sint.nat i = (sint.Z i).toNat := rfl
          omega, show (sint.Z i - 1 + 1).toNat = sint.nat i by
          have : sint.nat i = (sint.Z i).toNat := rfl
          omega]
      simp only [hostAux, hb, Option.some.injEq, hc, ↓reduceIte]
  · rw [decide_eq_false hge]; simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hi : (sint.Z i + 1).toNat = 0 := by
      have : ¬ (0 ≤ sint.Z i) := by simpa using hge
      omega
    rw [Hi.2.2, hi, show hostAux s 0 = s from rfl]
    iapply HΦ; itrivial

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
