/-
`time.Duration.String` and what it calls, linked: every proof over its callees'. Linking tier. Lean-first.
-/
module

public import Proof.time.fmtInt
public import Proof.time.fmtFrac
public import Proof.time.Duration__format
public import Proof.time.Duration__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.time.Assumptions]

/-- `fmtInt` writes the decimal form. -/
theorem time.fmtInt.linked : time.fmtInt.spec (GF := GF) (hG := hG) := time.fmtInt.wp_proof

/-- `fmtFrac` writes the fraction. -/
theorem time.fmtFrac.linked : time.fmtFrac.spec (GF := GF) (hG := hG) := time.fmtFrac.wp_proof

/-- `Duration.format` writes the duration's text. -/
theorem time.Duration.format.linked : time.Duration.format.spec (GF := GF) (hG := hG) :=
  time.Duration.format.wp_proof time.fmtFrac.linked time.fmtInt.linked

/-- **`Duration.String` returns the duration's text.** -/
theorem time.Duration.String.linked : time.Duration.String.spec (GF := GF) (hG := hG) :=
  time.Duration.String.wp_proof time.Duration.format.linked

end linked

end EtcdGrove
end Perennial
