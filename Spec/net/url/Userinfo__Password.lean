/-
`u.Password()` (Go 1.27.3, `url.go:346-351`; pointer receiver): `("", false)` for a nil `u`, else
its `password` and `passwordSet`; `*u` is only read. Proved in `Proof/net/url/Userinfo__Password.lean`.
-/
module

public import Proof.net.url.Defs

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
abbrev Userinfo.Password.spec : Prop :=
  ∀ (u : Loc) (dq : DFrac) (v : net.url.Userinfo),
  {{ (if u = null then True else u ↦{dq} v : IProp GF) }}
    (App (Val (u @!! go.GoType.PointerType net.url.Userinfo.ty @!! go!"Password")) (Val #()))
  {{ RET (PairV #(if u = null then ([] : GoString) else v.password')
        #(if u = null then false else v.passwordSet'));
      if u = null then True else u ↦{dq} v }}

end spec

end net.url
end Perennial
