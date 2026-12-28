/-
The ownership of a `pbtext.Encoder` (`ownEncoder`): the struct and its output buffer with the buffer's
capacity. Not what it wrote: the callers of a generated `String()` only log the string.
-/
module

public import Net.Proof.models_lab.pbtext.Base
public import Net.Proof.models_lab.pbcodec.ReadDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbtext

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An `*Encoder` in use**: the struct, and its output owned with its capacity. -/
def ownEncoder (e : Loc) : IProp GF :=
  iprop(∃ (enc : models_lab.pbtext.Encoder) (bs : List w8),
    e ↦ enc ∗ enc.out' ↦* bs ∗ ownSliceCap w8 enc.out' (DFrac.own 1))

end def_

end models_lab.pbtext
end Perennial
