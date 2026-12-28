/-
**The law of `net.LookupSRV`, for the network `tcp`** (`client/pkg/srv`, 2026-12-28; stated only: a hypothesis of the
callers' proofs, no axiom). The DNS answer is arbitrary: any number of records, or an error; nothing relates two calls,
in one program or in two.

* No error: the slice and its records are the caller's (`goLookupSRV` makes each by `&SRV{...}`, `net/lookup.go:770`, and
  `LookupSRV` a new slice of them by `make`, `:530`), none is nil (`:532-534`), and each `Target` is a name
  `isDomainName` accepts (`:535-537`; documented: "The returned service names are validated to be properly formatted
  presentation-format domain names"). `domainName` keeps two consequences of its rules: at most 254 bytes, and their
  alphabet (`net/dnsclient.go:89-146`). The slice may be empty: Go does not document otherwise.
* An error: not nil, and readable (a `*DNSError`, `net/lookup.go:523-542`, `:743-769`: `Error()` and
  `Unwrap() error`, whose own error is nil, a context's or a system call's). Nothing is said of the records then:
  documented, "an error will be returned alongside the remaining results, if any".
* Nothing is said of the canonical name.

The files are go1.27.3's.
-/
module

public import Net.Proof.net.HostPort
public import Spec.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [net_sem : _root_.Perennial.net.Assumptions]

/-- **`net.LookupSRV(service, "tcp", name)`**. See the file header. -/
abbrev net.LookupSRV.spec : Prop :=
  ∀ (service name : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net }}
    (App (App (App (Val (@! _root_.Perennial.net.LookupSRV)) (Val #service)) (Val #(go!"tcp"))) (Val #name))
  {{ (cname : GoString) (sl : GoSlice) (err : GoInterface), RET (PairV (PairV #cname #sl) #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (ls : List Loc) (recs : List _root_.Perennial.net.SRV), sl ↦* ls ∗
          ([∗list] l;r ∈ ls;recs, l ↦ r) ∗ ⌜∀ r ∈ recs, _root_.Perennial.net.domainName r.Target'⌝) ∨
        errReadable err }}

end spec

end EtcdGrove
end Perennial
