/-
`url.User(username)` (Go 1.27.3, `url.go`): a new `*Userinfo` holding `username`, no password. Proved in `Proof/net/url/User.lean`.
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
abbrev User.spec : Prop :=
  ∀ (username : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! net.url.User)) (Val #username))
  {{ (l : Loc), RET #l; l ↦ (Userinfo.mk username [] false) }}

end spec

end net.url

end Perennial
