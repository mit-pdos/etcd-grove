/- Lean-first (no Rocq counterpart).

The proof of `putError.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putError
public import Chord.Spec.github_com.armon.go_chord.putString
public import Chord.Spec.github_com.armon.go_chord.putInt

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

theorem putError.wp_proof (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putString : putString.spec (GF := GF) (hG := hG)) :
    putError.spec (GF := GF) (hG := hG) := by
  intro b bs err hb
  wp_start as ⟨Hb, Hc, #Hm⟩
  cases err with
  | nil =>
    wp_auto
    wp_apply wp_putInt b bs (W64 0) (by omega) $$ [Hb Hc] as %b' ⟨Hb, Hc⟩
    · iframe Hb Hc
    iapply HΦ
    iexists none
    iframe Hc
    isplitl
    · unfold encErr; iexact Hb
    · ipureintro; intro _; rfl
  | ok ii =>
    iunfold errOk at Hm
    icases Hm with ⟨#HE, %Hms⟩
    wp_auto
    wp_apply wp_putInt b bs (W64 1) (by omega) $$ [Hb Hc] as %b1 ⟨Hb, Hc⟩
    · iframe Hb Hc
    iunfold fmt.stringMethodSpec at HE
    wp_bind (App (Val #(methods ii.ty go!"Error" ii.v)) (Val #()))
    iapply HE
    inext
    iintro %s
    wp_auto
    wp_apply wp_putString b1 (bs ++ u64Le (W64 1)) s (by simp [u64Le_length]; omega)
      $$ [Hb Hc] as %b2 ⟨Hb, Hc⟩
    · iframe Hb Hc
    iapply HΦ
    iexists (some s)
    iframe Hc
    isplitl
    · unfold encErr lp; simp only [List.append_assoc]; iexact Hb
    · ipureintro; intro h; cases h

end proof

end github_com.armon.go_chord

end Perennial
