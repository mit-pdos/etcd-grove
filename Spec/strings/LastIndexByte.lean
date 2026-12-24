/-
`strings.LastIndexByte(s, c)` (`strings/strings.go:268`, go1.27.3): the last index of `c` in `s`, or `-1`
(Perennial's `internal.bytealg.lastIndexByte`). Lean-first.

**Not proved, and linked nowhere**: Perennial's `Code/strings.toml` does not translate `LastIndexByte`, one call of
`bytealg.LastIndexByteString`, whose spec Perennial has. The proofs that need it take this spec as a hypothesis.
-/
module

public import Perennial.Code.strings
public import Perennial.Proof.ProofPrelude
public import Perennial.Spec.internal.bytealg.LastIndexByteString

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

/-- **`strings.LastIndexByte(s, c)`**: the last index of `c` in `s`, or `-1`. -/
abbrev strings.LastIndexByte.spec : Prop :=
  ∀ (s : GoString) (c : w8),
  {{ (True : IProp GF) }}
    (App (App (Val (@! strings.LastIndexByte)) (Val #s)) (Val #c))
  {{ RET #(W64 (internal.bytealg.lastIndexByte s c)); ⌜s.length < 2 ^ 63⌝ }}

end spec

end EtcdGrove
end Perennial
