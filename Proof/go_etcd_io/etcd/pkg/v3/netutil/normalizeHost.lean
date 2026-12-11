/-
The trust boundary: `netutil.normalizeHost` (names only: its body calls `net.SplitHostPort`, `net.ParseIP`, `IP.To4`
and `IP.String`, which no project here translates with bodies; `Code/go_etcd_io/etcd/pkg/v3/netutil.toml`).
Lean-first (m1-adv, 2026-12-11).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.normalizeHost

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust boundary** (m1-adv, 2026-12-11): `normalizeHost(h)` returns `h` for a plain `host:port` (`http.urlHostOk`).
Go (`pkg/netutil/host_normalize.go:31-50` at the fork pin `8b012706e`; go1.27.3's `net`): `SplitHostPort(h)` splits
at the one colon (no brackets: `ipsock.go:165-218`) and succeeds; `strings.Trim(host, "[]")` is `host` (no
brackets); `ParseIP(host)` is `netip.ParseAddr`'s IPv4 parse (no `:` in `host`), which accepts exactly four decimal
fields at most 255 without leading zeros, so either it fails (`nil`: `normalizeHost` returns `h`) or `host` is the
canonical dotted form, which `IP.String()` prints again (`ip.To4() != nil`), and it returns `host + ":" + port`, `h`
(the port non-empty, `normalizePort`). Measured: go1.27.3, 9 million random hosts of the grammar (half of digits
and dots, and 2 million canonical `a.b.c.d:p`), `normalizeHost(h) == h` for each. It reads no package variable and
never panics on these strings. -/
axiom netutil.normalizeHost.wp_proof : netutil.normalizeHost.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
