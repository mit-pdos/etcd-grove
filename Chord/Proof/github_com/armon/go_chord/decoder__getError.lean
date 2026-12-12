/- Lean-first (no Rocq counterpart).

The proof of `decoder.getError.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getError

public import Chord.Spec.errors.NewOk
public import Chord.Spec.github_com.armon.go_chord.decoder__getBool
public import Chord.Spec.github_com.armon.go_chord.decoder__getString

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem decoder.getError.wp_proof (wp_NewOk : errors.NewOk.spec (GF := GF) (hG := hG))
    (wp_getBool : decoder.getBool.spec (GF := GF) (hG := hG))
    (wp_getString : decoder.getString.spec (GF := GF) (hG := hG)) :
    decoder.getError.spec (GF := GF) (hG := hG) := by
  intro d e rest he
  wp_start as Hd
  cases e with
  | none =>
    rw [show encErr none = u64Le (if false = true then W64 1 else W64 0) from rfl]
    wp_auto
    wp_apply wp_getBool d false rest $$ [Hd] as Hd
    · iframe Hd
    iapply HΦ
    iframe Hd
    iunfold errIs; ipureintro; rfl
  | some m =>
    simp only [encErr, lp, List.length_append, u64Le_length] at he
    simp only [encErr, List.append_assoc]
    rw [show u64Le (W64 1) = u64Le (if true = true then W64 1 else W64 0) from rfl]
    wp_auto
    wp_apply wp_getBool d true _ $$ [Hd] as Hd
    · iframe Hd
    wp_apply wp_getString d m rest (by omega) $$ [Hd] as Hd
    · iframe Hd
    iunfold decAt at Hd
    icases Hd with ⟨%sl, Hb, #Hsl, Hok⟩
    wp_auto
    wp_apply wp_NewOk m as %err #Herr
    iapply HΦ
    isplitl [Hb Hok]
    · iunfold decAt; iexists sl; iframe Hb Hsl Hok
    iunfold errIs
    isplitr
    · ipureintro; intro h; cases h
    iapply errOk_of_newOk $$ Herr


end proof

end github_com.armon.go_chord

end Perennial
