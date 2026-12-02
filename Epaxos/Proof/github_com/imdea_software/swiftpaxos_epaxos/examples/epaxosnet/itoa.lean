/- Lean-first (no Rocq counterpart).

`epaxosnet.itoa`'s proof (the kit's, until 2026-12-01 in `ServeHelpers.lean`): `"0"` for zero, else the loop prepending the last digit while `n > 0` (`itoaDigits`).
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.itoa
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

theorem itoa.wp_proof : itoa.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start
  wp_auto
  wp_if_destruct
  · (try wp_auto)
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.byte))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := w8) (t := go.byte) [W8 48]
    wp_auto
    rw [show go.arrayLiteralSize [KeyedElement none (ElementExpression go.byte #(W8 48))] = 1
      from rfl]
    isplitl []
    · ipureintro; rfl
    iintro %sp ⟨Hs, -⟩
    wp_auto
    iapply HΦ
    rw [show itoaB (uint.nat (W64 0)) = [W8 48] from rfl]
    iexact Hs
  · (try wp_auto)
    have hn0 : uint.nat n ≠ 0 := by intro h; apply Hif; word
    ihave HI : (∃ (m : w64) (b : GoSlice) (bs : List w8),
        "n" ∷ n_ptr ↦ m ∗ "b" ∷ b_ptr ↦ b ∗ "Hb" ∷ b ↦* bs ∗
        "%Hm" ∷ ⌜itoaDigits (uint.nat n) = itoaDigits (uint.nat m) ++ bs⌝ :
        IProp GF) $$ [n b]
    · iexists n, slice.nil, []
      iframe
      isplitl
      · iapply ownSlice_nil
      ipureintro; simp
    wp_for HI
    by_cases Hlt : uint.Z (W64 0) < uint.Z m
    · rw [decide_eq_true Hlt]; simp only [↓reduceIte]
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %osl ⟨Hosl, Hcap⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hosl $Hcap $Hb] as %b' ⟨Hb', -, -⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, b', _
      iframe
      ipureintro
      rw [Hm, itoaDigits_pos (uint.nat m) (by word), List.append_assoc]
      have hq : uint.nat (m / W64 10) = uint.nat m / 10 := by word
      have hr : uint.Z (W64 48 + m % W64 10) = ((48 + uint.nat m % 10 : Nat) : Int) := by word
      rw [hq, hr]
    · rw [decide_eq_false Hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hm0 : uint.nat m = 0 := by word
      rw [hm0, itoaDigits_zero, List.nil_append] at Hm
      (try wp_auto)
      iapply HΦ
      unfold itoaB
      rw [ite_eq_right_iff.2 (fun h => absurd h hn0), Hm]
      iexact Hb

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
