/-
`netutil.urlsEqual(ctx, lg, a, b)` (`pkg/netutil/netutil.go:147-179`) on two equal lists of at most one URL. Lean-first
(m1-adv, 2026-12-11).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`urlsEqual(ctx, lg, a, b)` of two slices holding the same list of at most one URL**, each URL's host a canonical
dotted-IPv4 `host:port` (`netutil.ipv4HostPort`): `(true, nil)`, without resolving anything (`ctx` and `lg` unused). Go: the lengths
agree; `sort.Sort` of a list of at most one element returns after `Len()`; every pair is
`urlsHostNormalizedEqual`, so `needResolve` stays false. (At most one: for a longer list the sorted copies are equal
only by `sort.Sort`'s determinism, which its spec does not state; every member here has one peer URL.) -/
abbrev netutil.urlsEqual.spec : Prop :=
  ∀ (ctx : GoInterface) (lg : Loc) (sa sb : GoSlice) (uvs : List _root_.Perennial.net.url.URL),
  uvs.length ≤ 1 → (∀ u ∈ uvs, netutil.ipv4HostPort u.Host') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil ∗ sa ↦* uvs ∗ sb ↦* uvs }}
    (App (App (App (App (Val (@! netutil.urlsEqual)) (Val #ctx)) (Val #lg)) (Val #sa)) (Val #sb))
  {{ RET (PairV #true #GoInterface.nil); True }}

end spec

end EtcdGrove
end Perennial
