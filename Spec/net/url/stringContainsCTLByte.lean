/-
`url.stringContainsCTLByte(s)` (Go 1.27.3, `url.go`): whether `s` has a byte below `' '` or `0x7f`
(`containsCTL`); and `s` is shorter than `2^63` (the loop's `len(s)`: a longer string exits
angelically). Proved in `Proof/net/url/stringContainsCTLByte.lean`.
-/
module

public import Proof.net.url.ParseDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net.url

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

/-- See the file header. -/
abbrev stringContainsCTLByte.spec : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! net.url.stringContainsCTLByte)) (Val #s))
  {{ RET #(containsCTL s); ⌜s.length < 2 ^ 63⌝ }}

end spec

end net.url

end Perennial
