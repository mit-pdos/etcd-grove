/-
`url.UserPassword(username, password)` (Go 1.27.3, `url.go`): a new `*Userinfo` holding both, the
password set. Proved in `Proof/net/url/UserPassword.lean`.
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
abbrev UserPassword.spec : Prop :=
  ∀ (username password : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val (@! net.url.UserPassword)) (Val #username)) (Val #password))
  {{ (l : Loc), RET #l; l ↦ (Userinfo.mk username password true) }}

end spec

end net.url

end Perennial
