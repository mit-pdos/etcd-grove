/- Lean-first (no Rocq counterpart).

The proof of `mergeErrors.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.mergeErrors
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.fmt.Errorf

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

theorem mergeErrors.wp_proof (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    mergeErrors.spec (GF := GF) (hG := hG) := by
  intro e1 e2
  wp_start as ⟨#He1, #He2⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  cases e1 with
  | nil =>
    wp_auto
    iapply HΦ; iexact He2
  | ok i1 =>
  wp_auto
  cases e2 with
  | nil =>
    wp_auto
    iapply HΦ; iexact He1
  | ok i2 =>
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok i1, GoInterface.ok i2]
  isplitr
  · ipureintro; rfl
  iintro %esl ⟨Hesl, -⟩
  wp_apply (wp_Errorf _ _ [GoInterface.ok i1, GoInterface.ok i2] (DFrac.own 1)) $$ [Hesl]
    as %e ⟨-, %s, -, He⟩
  · iframe Hesl
    iapply (errOk_argsOk_ss _ (by decide) _ _) $$ [He1 He2]
    iframe He1 He2
  (try wp_auto)
  iapply HΦ
  iapply errorfErr_errOk _ _ _ _ $$ He

end proof

end github_com.armon.go_chord

end Perennial
