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

/-- **Trust boundary** (m1-adv, 2026-12-11; narrowed 2026-12-12, ledger "adv: `netutil.normalizeHost`'s axiom narrowed
to canonical dotted-IPv4 hosts", coordinator-E #92): `normalizeHost(h)` returns `h` for a canonical dotted-IPv4
`host:port` (`netutil.ipv4HostPort`: four decimal octets at most 255 without leading zeros, joined by `.`, one `:`, a
non-empty port of digits). Only that branch is claimed: no host name, no IPv6 literal, no non-canonical IPv4 spelling.
Go (`pkg/netutil/host_normalize.go:31-50` at the fork pin `8b012706e`; go1.27.3's `net`): `SplitHostPort(h)` splits
at the one colon (no brackets: `ipsock.go:165-218`) and succeeds; `strings.Trim(host, "[]")` is `host` (no
brackets); `ParseIP(host)` is `netip.ParseAddr`'s IPv4 parse (no `:` in `host`), which accepts exactly four decimal
fields at most 255 without leading zeros, so it accepts `host`; `ip.To4() != nil` and `IP.String()` prints the
canonical dotted form, `host` again; it returns `host + ":" + port`, `h` (the port non-empty, `normalizePort`). No
DNS. Measured: go1.27.3, 3,000,023 hosts (edge cases, random hosts of `http.urlHostOk`'s grammar, of digits and dots,
and dotted quads with leading zeros and fields above 255), `normalizeHost(h) == h` for each, no counterexample
(`/shared/tmp/zeldovich-proving-3/m1/goev/nh/`); and over the real `host_normalize.go` at the pin, 5,001,033 canonical
dotted-IPv4 `host:port` strings (random quads, every octet at every position, ports with leading zeros and up to 30
digits), `normalizeHost(h) == h` and `urlsHostNormalizedEqual(u, u)`, go1.27.3 (`/shared/tmp/zeldovich-proving-3/m1/goev/nh4/`). It reads no package variable and never panics on these strings.
Retirement: translate `net` (`SplitHostPort`, `ParseIP`, `IP.To4`, `IP.String`) and `netip` (`ParseAddr`'s IPv4 path,
`Addr.String`) with their bodies in Perennial and prove `normalizeHost` over them (`notes/perennial-changes.md`). -/
axiom netutil.normalizeHost.wp_proof : netutil.normalizeHost.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
