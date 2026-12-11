/-
`netutil.normalizeHost(host)` (`pkg/netutil/host_normalize.go:31-50`; names only: its body calls `net.SplitHostPort`,
`net.ParseIP`, `IP.To4` and `IP.String`, which no project here translates with bodies). The trust boundary: an axiom,
`Proof/go_etcd_io/etcd/pkg/v3/netutil/normalizeHost.lean`. Lean-first (m1-adv, 2026-12-11).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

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

/-- **`normalizeHost(h)` of a plain `host:port`** (`http.urlHostOk`: a non-empty host of letters, digits, `.` and `-`,
one `:`, a non-empty port of digits): `h` itself. Go: `SplitHostPort` splits it at its one colon; `ParseIP` of the
host is `nil` (not an IP literal) and `normalizeHost` returns `h`, or the host is a canonical dotted IPv4 address
(`netip.ParseAddr` rejects leading zeros and fields above 255), whose `IP.String()` is the host again, and it returns
`host + ":" + port`, `h`. -/
abbrev netutil.normalizeHost.spec : Prop :=
  ∀ (h : GoString), http.urlHostOk h →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.netutil }}
    (App (Val (@! netutil.normalizeHost)) (Val #h))
  {{ RET #h; True }}

end spec

end EtcdGrove
end Perennial
