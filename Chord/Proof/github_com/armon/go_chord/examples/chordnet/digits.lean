/- Lean-first (no Rocq counterpart).

The proof of `chordnet.digits.spec`: by induction on `n` (the recursion on `n / 10`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.digits
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.digit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

theorem digits.wp_proof
    (wp_digit : digit.spec (GF := GF) (hG := hG)) :
    digits.spec (GF := GF) (hG := hG) := by
  have key : ∀ (k : Nat) (n : w64), uint.nat n < k →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord.examples.chordnet }}
        (App (Val (@! github_com.armon.go_chord.examples.chordnet.digits)) (Val #n))
      {{ (s : GoString), RET #s; True }} := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      wp_start
      wp_auto
      wp_if_destruct
      · wp_apply wp_digit as %s -
        iapply HΦ
        itrivial
      · wp_apply (ih (n / W64 10) (by word)) as %s1 -
        wp_apply wp_digit as %s2 -
        iapply HΦ
        itrivial
  intro n
  exact key (uint.nat n + 1) n (by omega)

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
