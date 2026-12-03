/-
`url.Parse(rawURL)` (Go 1.27.3, `url.go`), proved over the translated code: a new `*URL` holding
`parseURL rawURL`'s fields (`Scheme`, `Opaque`, `Host`, `Path`, `RawPath`, ..., its `User` the
`*Userinfo` of `userAt`), or an error, for a URL the model does not exclude (`parseOk`: no IP-literal
host, no `http`/`https` host of two colons or more, the branches that call `net/netip` and read the
`GODEBUG` setting `urlstrictcolons`, names only here; mit-pdos/etcd-grove#81 D5). Proved in
`Proof/net/url/Parse.lean`.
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
abbrev Parse.spec : Prop :=
  ∀ (raw : GoString), parseOk raw →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
    (App (Val (@! net.url.Parse)) (Val #raw))
  {{ (u : Loc) (err : GoInterface), RET (PairV #u #err);
      match parseURL raw with
      | .ok r => ⌜err = interface.nil⌝ ∗ ∃ ul : Loc, u ↦ r.val ul ∗ userAt ul r.user
      | _ => ⌜err ≠ interface.nil⌝ }}

end spec

end net.url

end Perennial
