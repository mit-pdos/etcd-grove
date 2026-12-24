/-
`(*bytes.Buffer).Cap()`: the capacity of its slice, the buffer unchanged. Perennial does not translate it yet
(`notes/perennial-changes.md`): this spec is a hypothesis of what calls it (cmux's `bufferedReader.Read`), linked once it is.
-/
module

public import Perennial.Proof.bytes.BufferBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev bytes.Buffer.Cap.spec : Prop :=
  ∀ (l : Loc) (bs : List w8),
    {{ bytes.ownBuffer (GF := GF) l bs }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"Cap")) (Val #()))
    {{ (n : w64), RET #n; bytes.ownBuffer l bs }}

end spec

end Perennial
