/-
The proof of `jsoncodec.unqEsc` (`Net/Spec/models_lab/jsoncodec/unqEsc.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.unqEsc
public import Net.Spec.models_lab.jsoncodec.byteAt
public import Net.Spec.models_lab.jsoncodec.hex4
public import Net.Spec.models_lab.jsoncodec.appendRune
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

set_option hygiene false in
/-- Append the slice literal the Go code builds to `out` (`Ho`, `Hocap`), giving `o'`. -/
local macro "app_lit" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := w8)
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Ho $Hocap $Hlsl] as %o' ⟨Ho, Hocap, -⟩
  try wp_auto))

set_option hygiene false in
/-- Return `(o', j')` where `stepF`/`escF` is `(piece, n)` by `h`. -/
local macro "fin_step " h:term : tactic => `(tactic| (
  rw [$h:term]
  iapply HΦ
  iframe))

theorem escF_short (bs : List w8) (j : Nat) (h : bs.length ≤ j + 1) : escF bs j = ([W8 92], j + 1) := by
  unfold escF; rw [if_pos h]

theorem escF_simple (bs : List w8) (j : Nat) (h : ¬ bs.length ≤ j + 1) (c : w8)
    (hc : escSimple (bs.getD (j + 1) (W8 0)) = some c) : escF bs j = ([c], j + 2) := by
  unfold escF; rw [if_neg h, hc]

theorem escF_notu (bs : List w8) (j : Nat) (h : ¬ bs.length ≤ j + 1)
    (hc : escSimple (bs.getD (j + 1) (W8 0)) = none) (hu : bs.getD (j + 1) (W8 0) ≠ W8 117) :
    escF bs j = ([W8 92], j + 1) := by
  unfold escF; rw [if_neg h, hc]; dsimp only; rw [if_neg hu]

theorem escF_u (bs : List w8) (j : Nat) (h : ¬ bs.length ≤ j + 1)
    (hu : bs.getD (j + 1) (W8 0) = W8 117) : escF bs j = escU bs j := by
  have hc : escSimple (bs.getD (j + 1) (W8 0)) = none := by rw [hu]; rfl
  unfold escF; rw [if_neg h, hc]; dsimp only; rw [if_pos hu]

theorem unqEsc.wp_proof (wp_byteAt : byteAt.spec (GF := GF) (hG := hG))
    (wp_hex4 : hex4.spec (GF := GF) (hG := hG))
    (wp_appendRune : appendRune.spec (GF := GF) (hG := hG)) :
    unqEsc.spec (GF := GF) (hG := hG) := by
  intro out os b dq bs j hj
  wp_start as ⟨Ho, Hocap, Hs⟩
  ihave %Hlen := ownSlice_len $$ Hs
  have hl63 := len_lt b bs Hlen
  have e1 : uint.nat (j + W64 1) = uint.nat j + 1 := by word
  have e2 : uint.nat (j + W64 2) = uint.nat j + 2 := by word
  have e6 : uint.nat (j + W64 6) = uint.nat j + 6 := by word
  have e7 : uint.nat (j + W64 7) = uint.nat j + 7 := by word
  have e8 : uint.nat (j + W64 8) = uint.nat j + 8 := by word
  wp_auto
  wp_if_destruct
  · rw [escF_short bs _ (by word)]
    app_lit
    rw [show j + W64 1 = W64 ((uint.nat j + 1 : Nat) : Int) by word]
    iapply HΦ
    iframe
  have hn : ¬ bs.length ≤ uint.nat j + 1 := by word
  wp_apply wp_byteAt $$ Hs as Hs
  rw [e1]
  sorry

end proof

end models_lab.jsoncodec
end Perennial
