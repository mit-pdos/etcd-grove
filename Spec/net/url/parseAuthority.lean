/-
`url.parseAuthority(scheme, authority)` (Go 1.27.3, `url.go`): the user (`nil` without an `@`) and the
host, or an error (`parseAuthorityF`), for an authority whose host the model does not exclude
(`parseHost.spec`'s premise) and shorter than `2^63`. Proved in `Proof/net/url/parseAuthority.lean`.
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
abbrev parseAuthority.spec : Prop :=
  ∀ (scheme authority : GoString), (parseAuthorityF scheme authority).isExcluded = false →
  authority.length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
    (App (App (Val (@! net.url.parseAuthority)) (Val #scheme)) (Val #authority))
  {{ (ul : Loc) (h : GoString) (err : GoInterface), RET (PairV (PairV #ul #h) #err);
      match parseAuthorityF scheme authority with
      | .ok uh => ⌜h = uh.2 ∧ err = interface.nil⌝ ∗ userAt ul uh.1
      | _ => ⌜err ≠ interface.nil⌝ }}

end spec

end net.url

end Perennial
