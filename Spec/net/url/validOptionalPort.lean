/-
`url.validOptionalPort(port)` (Go 1.27.3, `url.go`): `port` is empty, or a `:` followed by runes
`'0'` to `'9'` (`validOptionalPortF`). Proved in `Proof/net/url/validOptionalPort.lean`.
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
abbrev validOptionalPort.spec : Prop :=
  ∀ (port : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! net.url.validOptionalPort)) (Val #port))
  {{ RET #(validOptionalPortF port); True }}

end spec

end net.url

end Perennial
