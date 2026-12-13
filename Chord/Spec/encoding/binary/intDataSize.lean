/- Lean-first (no Rocq counterpart).

`encoding/binary.intDataSize`'s spec, for a `uint16` only (the case `binary.Write` of a
`uint16` takes, `localVnode.genId`): its size, 2, and no buffer (`nil`).
-/
module

public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.binary.Assumptions]

/-- See the file header. -/
abbrev encoding.binary.intDataSize.spec : Prop :=
  ∀ (v : w16),
  {{ (True : IProp GF) }}
    (App (Val (@! encoding.binary.intDataSize)) (Val #(interface.mkOk go.uint16 #v)))
  {{ RET (PairV #(W64 2) #slice.nil); True }}

end spec

end Perennial
