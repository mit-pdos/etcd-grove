/- Lean-first (no Rocq counterpart).

The proof of `betweenRightIncl.spec`: `bytes.Compare` of the ids and the key.
-/
module

public import Chord.Spec.github_com.armon.go_chord.betweenRightIncl
public import Perennial.Spec.bytes.Compare

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem betweenRightIncl.wp_proof (wp_Compare : bytes.Compare.spec (GF := GF) (hG := hG)) :
    betweenRightIncl.spec (GF := GF) (hG := hG) := by
  intro a b k da db dk A B K
  wp_start as ⟨Ha, Hb, Hk⟩
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_Compare a b da db A B $$ [Ha Hb] as ⟨Ha, Hb⟩
  · iframe Ha Hb
  wp_if_destruct
  · wp_apply wp_Compare a k da dk A K $$ [Ha Hk] as ⟨Ha, Hk⟩
    · iframe Ha Hk
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      iframe Ha Hb Hk
    · wp_apply wp_Compare b k db dk B K $$ [Hb Hk] as ⟨Hb, Hk⟩
      · iframe Hb Hk
      (try wp_auto)
      iapply HΦ
      iframe Ha Hb Hk
  · wp_apply wp_Compare a k da dk A K $$ [Ha Hk] as ⟨Ha, Hk⟩
    · iframe Ha Hk
    wp_if_destruct
    · wp_apply wp_Compare b k db dk B K $$ [Hb Hk] as ⟨Hb, Hk⟩
      · iframe Hb Hk
      (try wp_auto)
      iapply HΦ
      iframe Ha Hb Hk
    · (try wp_auto)
      iapply HΦ
      iframe Ha Hb Hk

end proof

end github_com.armon.go_chord

end Perennial
