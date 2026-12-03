/-
`url.validUserinfo(s)` (Go 1.27.3, `url.go`): every rune of `s` is an ASCII letter or digit or
one of `-._:~!$&'()*+,;=%@` (`validUserinfoF`). Proved in `Proof/net/url/validUserinfo.lean`.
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
abbrev validUserinfo.spec : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! net.url.validUserinfo)) (Val #s))
  {{ RET #(validUserinfoF s); True }}

end spec

end net.url

end Perennial
