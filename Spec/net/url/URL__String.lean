/-
`u.String()` (Go 1.27.3, `url.go:798-872`; pointer receiver), of a URL with a non-empty scheme, no
opaque part, a nil `User`, `OmitHost` false and an empty `Fragment` (host, path, raw path, raw query
and `ForceQuery` arbitrary): `urlStringF u` (`Proof/net/url/Defs.lean`); the URL is only read. (The
other forms, user info, fragments and URLs without a scheme, are not specified yet.) Proved in `Proof/net/url/URL__String.lean`.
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
abbrev URL.String.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (u : net.url.URL),
  u.Scheme' ≠ [] → u.Opaque' = [] → u.User' = null → u.OmitHost' = false → u.Fragment' = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} u }}
    (App (Val (p @!! go.GoType.PointerType net.url.URL.ty @!! go!"String")) (Val #()))
  {{ RET #(urlStringF u); p ↦{dq} u }}

end spec

end net.url
end Perennial
