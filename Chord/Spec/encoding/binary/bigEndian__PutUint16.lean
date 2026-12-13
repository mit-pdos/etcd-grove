/- Lean-first (no Rocq counterpart).

`encoding/binary.bigEndian.PutUint16`'s spec, which Perennial lacks (it has `PutUint32` and
`PutUint64`): the two bytes of `v`, high byte first (`be16`), over the first two of `b`.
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

/-- The big-endian encoding of `v`: its high byte, then its low byte. -/
def encoding.binary.be16 (v : w16) : List w8 :=
  [W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]

/-- See the file header. -/
abbrev encoding.binary.bigEndian.PutUint16.spec : Prop :=
  ∀ (be : encoding.binary.bigEndian) (b : GoSlice) (space rem : List w8) (v : w16),
  space.length = 2 →
  {{ (b ↦* (space ++ rem) : IProp GF) }}
    (App (App (Val (be @!! encoding.binary.bigEndian.ty @!! go!"PutUint16")) (Val #b)) (Val #v))
  {{ RET #(); b ↦* (encoding.binary.be16 v ++ rem) }}

end spec

end Perennial
