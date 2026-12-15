/- Lean-first (no Rocq counterpart).

The proof of `chordnet.Before.spec`: `bytes.Equal` and `bytes.Compare` of the ids, read as
`ringBefore` (`RingOrderB`'s `cmp_*`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Before
public import Chord.Proof.github_com.armon.go_chord.RingOrderB
public import Perennial.Spec.bytes.Compare
public import Perennial.Spec.bytes.Equal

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

theorem Before.wp_proof
    (wp_Equal : bytes.Equal.spec (GF := GF) (hG := hG))
    (wp_Compare : bytes.Compare.spec (GF := GF) (hG := hG)) :
    Before.spec (GF := GF) (hG := hG) := by
  intro h a b dh da db H A B
  wp_start as ⟨Hh, Ha, Hb⟩
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_Equal a b da db A B $$ [Ha Hb] as ⟨Ha, Hb⟩
  · iframe Ha Hb
  wp_if_destruct
  · (try wp_auto)
    rw [show (false : Bool) = decide (ringBefore H A B) by simp_all [ringBefore]]
    iapply HΦ
    iframe Hh Ha Hb
  wp_apply wp_Equal a h da dh A H $$ [Ha Hh] as ⟨Ha, Hh⟩
  · iframe Ha Hh
  wp_if_destruct
  · (try wp_auto)
    rw [show (true : Bool) = decide (ringBefore H A B) by simp_all [ringBefore]]
    iapply HΦ
    iframe Hh Ha Hb
  wp_apply wp_Compare h b dh db H B $$ [Hh Hb] as ⟨Hh, Hb⟩
  · iframe Hh Hb
  wp_if_destruct
  · wp_apply wp_Compare h a dh da H A $$ [Hh Ha] as ⟨Hh, Ha⟩
    · iframe Hh Ha
    wp_if_destruct
    · (try wp_auto)
      rw [show (true : Bool) = decide (ringBefore H A B) by
        unfold ringBefore ringBetween; simp_all [cmp_eq_one, cmp_eq_one', cmp_eq_neg]]
      iapply HΦ
      iframe Hh Ha Hb
    · wp_apply wp_Compare b a db da B A $$ [Hb Ha] as ⟨Hb, Ha⟩
      · iframe Hb Ha
      (try wp_auto)
      rw [show decide (bytes.compareResult B A = W64 1) = decide (ringBefore H A B) by
        unfold ringBefore ringBetween; simp_all [cmp_eq_one, cmp_eq_one', cmp_eq_neg]]
      iapply HΦ
      iframe Hh Ha Hb
  · wp_apply wp_Compare h a dh da H A $$ [Hh Ha] as ⟨Hh, Ha⟩
    · iframe Hh Ha
    wp_if_destruct
    · wp_apply wp_Compare b a db da B A $$ [Hb Ha] as ⟨Hb, Ha⟩
      · iframe Hb Ha
      (try wp_auto)
      rw [show decide (bytes.compareResult B A = W64 1) = decide (ringBefore H A B) by
        unfold ringBefore ringBetween; simp_all [cmp_eq_one, cmp_eq_one', cmp_eq_neg]]
      iapply HΦ
      iframe Hh Ha Hb
    · (try wp_auto)
      rw [show (false : Bool) = decide (ringBefore H A B) by
        unfold ringBefore ringBetween; simp_all [cmp_eq_one, cmp_eq_one', cmp_eq_neg]]
      iapply HΦ
      iframe Hh Ha Hb

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
