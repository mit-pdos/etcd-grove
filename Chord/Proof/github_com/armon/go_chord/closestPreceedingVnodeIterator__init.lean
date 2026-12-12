/- Lean-first (no Rocq counterpart).

The proof of `closestPreceedingVnodeIterator.init.spec`: the fields stored, the indices at the ends, an empty map.
-/
module

public import Chord.Spec.github_com.armon.go_chord.closestPreceedingVnodeIterator__init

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

theorem closestPreceedingVnodeIterator.init.wp_proof :
    closestPreceedingVnodeIterator.init.spec (GF := GF) (hG := hG) := by
  intro cp v lv succS fingS key
  wp_start as ⟨Hcp, %Hl⟩
  iStructNamed Hcp
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.GoType.StructType [])) as %ym Hym
  (try wp_auto)
  iapply HΦ
  unfold cpOwn
  iexists _, _, ym, ∅
  iframe
  ipureintro
  refine ⟨?_, ?_, ?_, ?_⟩ <;> word

end proof

end github_com.armon.go_chord

end Perennial
