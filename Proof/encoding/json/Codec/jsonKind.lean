/-
The proof of `jsonKind` (`Spec/encoding/json/Codec/jsonKind.lean`): a switch on the byte, each case
a string literal.
-/
module

public import Spec.encoding.json.Codec.jsonKind

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

theorem jsonKind.wp_proof : jsonKind.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  wp_auto
  all_goals (repeat (first | (iapply HΦ; itrivial) | wp_if_destruct | wp_auto))

end proof

end encoding.json
end Perennial
