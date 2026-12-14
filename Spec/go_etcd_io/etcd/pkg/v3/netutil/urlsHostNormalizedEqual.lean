/-
`netutil.urlsHostNormalizedEqual(a, b)` (`pkg/netutil/host_normalize.go:24-28`) on two equal URLs. Lean-first (m1-adv,
2026-12-11).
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

/-- **`urlsHostNormalizedEqual(u, u)`** for a URL whose host is a canonical dotted-IPv4
`host:port` (`netutil.ipv4HostPort`): `true` (same
scheme, `normalizeHost` of the same host, same path). -/
abbrev netutil.urlsHostNormalizedEqual.spec : Prop :=
  ∀ (u : _root_.Perennial.net.url.URL), netutil.ipv4HostPort u.Host' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil }}
    (App (App (Val (@! netutil.urlsHostNormalizedEqual)) (Val #u)) (Val #u))
  {{ RET #true; True }}

end spec

end EtcdGrove
end Perennial
