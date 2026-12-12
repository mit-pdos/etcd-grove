/- Lean-first (no Rocq counterpart).

The proof of `putVnode.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putVnode

public import Chord.Spec.github_com.armon.go_chord.putInt
public import Chord.Spec.github_com.armon.go_chord.putBytes
public import Chord.Spec.github_com.armon.go_chord.putString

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

theorem putVnode.wp_proof (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putBytes : putBytes.spec (GF := GF) (hG := hG))
    (wp_putString : putString.spec (GF := GF) (hG := hG)) :
    putVnode.spec (GF := GF) (hG := hG) := by
  intro b bs o p hb
  wp_start as ⟨Hb, Hc, #Hp⟩
  cases o with
  | none =>
    iunfold vnodeIs at Hp
    icases Hp with %Hp
    subst Hp
    wp_auto
    wp_apply wp_putInt b bs (W64 0) (by simp [encVnode] at hb; omega) $$ [Hb Hc] as %b' ⟨Hb, Hc⟩
    · iframe Hb Hc
    iapply HΦ; iframe Hc; unfold encVnode; iexact Hb
  | some v =>
    iunfold vnodeIs at Hp
    icases Hp with ⟨%vv, %Hvv, #Hpv, #Hid⟩
    obtain ⟨Hnn, Hh⟩ := Hvv
    iStructNamed Hpv
    simp only [encVnode, lp, List.length_append, u64Le_length] at hb
    wp_auto
    rw [decide_eq_false Hnn]
    wp_auto
    wp_apply wp_putInt b bs (W64 1) (by omega) $$ [Hb Hc] as %b1 ⟨Hb, Hc⟩
    · iframe Hb Hc
    wp_apply wp_putBytes b1 (bs ++ u64Le (W64 1)) vv.Id' v.id DFrac.discard
      (by simp [u64Le_length]; omega)
      $$ [Hb Hc] as %b2 ⟨Hb, Hc, -⟩
    · iframe Hb Hc Hid
    rw [Hh]
    wp_apply wp_putString b2 (bs ++ u64Le (W64 1) ++ lp v.id) v.host
      (by simp [lp, u64Le_length]; omega)
      $$ [Hb Hc] as %b3 ⟨Hb, Hc⟩
    · iframe Hb Hc
    iapply HΦ; iframe Hc
    unfold encVnode; simp only [List.append_assoc]; iexact Hb

end proof

end github_com.armon.go_chord

end Perennial
