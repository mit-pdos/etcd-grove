/-
`u.Port()` (`net/url/url.go:1201`, go1.27.3; pointer receiver): the port of `splitHostPortF u.Host`; `*u` is only read. Proved in `Proof/net/url/URL__Port.lean`. Lean-first.
-/
module

public import Proof.net.url.Defs
public import Spec.net.url.splitHostPort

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
abbrev URL.Port.spec : Prop :=
  ∀ (u : Loc) (dq : DFrac) (v : net.url.URL),
  {{ (isPkgInit pkg_id.strings ∗ u ↦{dq} v : IProp GF) }}
    (App (Val (u @!! go.GoType.PointerType net.url.URL.ty @!! go!"Port")) (Val #()))
  {{ RET #(splitHostPortF v.Host').2; u ↦{dq} v }}

end spec

end net.url
end Perennial
