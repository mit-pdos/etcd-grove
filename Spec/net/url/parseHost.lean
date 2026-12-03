/-
`url.parseHost(scheme, host)` (Go 1.27.3, `url.go`): the unescaped host, or an error
(`parseHostF`), for a host the model does not exclude (no IP literal, no `http`/`https` host of two
colons or more: those branches call `net/netip` and read the `GODEBUG` setting `urlstrictcolons`,
names only here) and shorter than `2^63` (as every string `parse` has measured). Proved in
`Proof/net/url/parseHost.lean`.
-/
module

public import Proof.net.url.ParseDefs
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
abbrev parseHost.spec : Prop :=
  ∀ (scheme host : GoString), (parseHostF scheme host).isExcluded = false →
  host.length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url }}
    (App (App (Val (@! net.url.parseHost)) (Val #scheme)) (Val #host))
  {{ (h : GoString) (err : GoInterface), RET (PairV #h #err);
      ⌜match parseHostF scheme host with
        | .ok t => h = t ∧ err = interface.nil
        | _ => err ≠ interface.nil⌝ }}

end spec

end net.url

end Perennial
