/-
`url.parse(rawURL, false)` (Go 1.27.3, `url.go`; `Parse`'s call, `viaRequest` false): a new `*URL`
holding `parseF rawURL`'s fields (its `User` the `*Userinfo` of `userAt`), or an error, for a string
whose parse the model does not exclude (no IP-literal host, no `http`/`https` host of two colons or
more: `parseHost.spec`'s premise). Proved in `Proof/net/url/parse.lean`.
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
abbrev parse.spec : Prop :=
  ∀ (raw : GoString), (parseF raw).isExcluded = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
    (App (App (Val (@! net.url.parse)) (Val #raw)) (Val #false))
  {{ (u : Loc) (err : GoInterface), RET (PairV #u #err);
      match parseF raw with
      | .ok r => ⌜err = interface.nil⌝ ∗ ∃ ul : Loc, u ↦ r.val ul ∗ userAt ul r.user
      | _ => ⌜err ≠ interface.nil⌝ }}

end spec

end net.url

end Perennial
