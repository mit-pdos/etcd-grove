/-
`bytes.IndexByte(b, c)`: the first index of `c` in `b`, or `-1`; `b` is only read. Perennial does not translate it yet
(`notes/perennial-changes.md`; it translates what it calls, `bytealg.IndexByte`, from its Go model): this spec is a
hypothesis of what calls it (`bufio.(*Reader).ReadSlice`), linked once it is.
-/
module

public import Perennial.Proof.bytes.Base
public import Perennial.Proof.internal.bytealg.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev bytes.IndexByte.spec : Prop :=
  ∀ (s : GoSlice) (dq : DFrac) (bs : List w8) (c : w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ s ↦*{dq} bs }}
      (App (App (Val (@! bytes.IndexByte)) (Val #s)) (Val #c))
    {{ RET #(W64 (internal.bytealg.indexByte bs c)); s ↦*{dq} bs }}

end spec

end Perennial
