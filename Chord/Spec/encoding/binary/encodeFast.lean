/- Lean-first (no Rocq counterpart).

`encoding/binary.encodeFast`'s spec, for a `uint16` in big-endian order only (the case
`binary.Write(w, binary.BigEndian, uint16(x))` takes, `localVnode.genId`): `bs`'s two bytes
become `be16 v`.
-/
module

public import Chord.Spec.encoding.binary.bigEndian__PutUint16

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
abbrev encoding.binary.encodeFast.spec : Prop :=
  ∀ (be : encoding.binary.bigEndian) (b : GoSlice) (space : List w8) (v : w16),
  space.length = 2 →
  {{ (b ↦* space : IProp GF) }}
    (App (App (App (Val (@! encoding.binary.encodeFast)) (Val #b))
      (Val #(interface.mkOk encoding.binary.bigEndian.ty #be))) (Val #(interface.mkOk go.uint16 #v)))
  {{ RET #(); b ↦* encoding.binary.be16 v }}

end spec

end Perennial
