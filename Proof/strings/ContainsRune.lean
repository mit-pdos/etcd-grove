/-
Proof of `Spec/strings/ContainsRune.lean` over Go's body (`strings.go`: `return IndexRune(s, r) >= 0`), over
Perennial's spec of `strings.IndexRune`.
-/
module

public import Spec.strings.ContainsRune
public import Perennial.Proof.strings.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

theorem strings.ContainsRune.wp_proof
    (wp_IndexRune : _root_.Perennial.strings.IndexRune.spec (GF := GF) (hG := hG)) :
    strings.ContainsRune.spec (GF := GF) (hG := hG) := by
  intro s r hl
  wp_start as #Hinit
  wp_auto
  wp_apply wp_IndexRune
  have hb := strings.indexRune_bounds s r
  have e : decide (sint.Z (W64 0) ≤ sint.Z (W64 (strings.indexRune s r))) =
      decide (0 ≤ strings.indexRune s r) := by
    refine decide_eq_decide.2 ?_
    constructor <;> intro h <;> revert h <;> word
  rw [e]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
