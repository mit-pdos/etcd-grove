# `netutil.normalizeHost.implOk`: what retiring it would take (2026-12-23, #102 item 12, p2-assumed14)

**Superseded (2026-12-28, branch `zp3-ax-netutil/2026-12-28`, for review): proved over the body, the axiom is gone.** The new reason:
`unique` has a Go model since 2026-12-24 (`models/unique`), so `z4` and `ParseAddr` are translated with no trusted initializer and `net`
imports `netip` already. What it added to the trust base: the Go model of `netip.AddrFromSlice` (`models/net/netip`), as Perennial has no rule for a
slice-to-array conversion. It also needs `strings.Trim` in Perennial (`notes/perennial-changes.md`), which this note missed.

**Decision (2026-12-23): it stays an axiom.** One narrow axiom (canonical dotted-IPv4 `host:port` only) with a witness, tested on
5 million inputs, is not worth new trusted initializers and opaques plus a change to nearly every kit. Do not redo this
without a new reason.

**What stands in the way.** The body calls `net.SplitHostPort` (translated since `types.NewURLs`, same date), `net.ParseIP` (over
`netip.ParseAddr`) and `IP.String` (over `netip.AddrFromSlice` and `Addr.AppendTo`). All of the IPv4 path is in goose's fragment.
It reads two `netip` variables skipped today, `z4 = unique.Make(addrDetail{})` and `z6noz = unique.Make(addrDetail{isV6: true})`,
and Perennial has no `unique`.

**The configuration tried** (goose accepts it with the pin `1d74e75ce`; not built in Lean, nothing proved over it):

- `Net/Code/net.toml`: `translate` += `"ParseIP", "parseIP", "IP.String", "IP.appendTo", "hexString"`; `imports` += `"net/netip"`.
- `Code/net/netip.toml`:

      translate = ["!*", "ParseAddr", "parseIPv4", "parseIPv4Fields", "AddrFrom4", "AddrFrom16", "AddrFromSlice",
        "Addr.Is4", "Addr.Is6", "Addr.Is4In6", "Addr.Zone", "Addr.As16", "Addr.AppendTo", "Addr.appendTo4", "Addr.v4",
        "appendDecimal", "digits", "z0", "parseAddrError", "parseAddrError.Error"]
      translate_types = true
      imports = ["!*", "internal/byteorder", "strconv", "unique"]
      trusted = ["parseIPv6", "Addr.appendTo4In6", "Addr.appendTo6", "z4", "z6noz"]

  and no `[[skip]]` of `z4`, `z6noz` (they must not be in `translate`, which takes precedence over `trusted`).
- `Code/unique.toml` (new): `translate = ["!*", "Handle", "Handle.Value"]`, `imports = ["!*"]`, `[[skip]]` of `zero`, `uniqueMaps`,
  `singleStringClone`; `unique.Make` names only.
- `Code/go_etcd_io/etcd/pkg/v3/netutil.toml`: `translate` += `"normalizeHost"`; `imports` += `"net", "strings"`;
  `trusted = ["resolveURL"]`.
- `etc/goose.py`: `unique` in project etcd's packages, `owned` and Lean roots; a root `net/netip=` in every project translating
  against `net=Net`.

**New trusted text it needs.** `z4.init` and `z6noz.init` (each allocates its constant `addrDetail` and stores a `Handle` to it: what
`unique.Make` returns for two different values); `parseIPv6`, `Addr.appendTo4In6`, `Addr.appendTo6` as opaques with no claim. Out would
go the axiom and the opaques `normalizeHost.impl`, `netip.ParseAddr.impl`, `netip.Addr.Is4.impl`.

**Soundness condition.** No other translated code may make an `addrDetail` handle (the model's handles are equal only to themselves,
`unique.Make`'s to those of every equal value). In `netip` that is `WithZone` alone, reached from `parseIPv6`, which must stay opaque.
No existing axiom speaks of the functions that become translated (`url.Parse.spec`'s premise excludes `parseHost`'s call of `ParseAddr`).

**Cost.** `net` would import `netip`: `etc/goose.py` has 56 roots of `net`, and of the 54 `PkgTable.lean` files with `net` only 26 have
`netip`; nearly every kit gets a root, a new translation and a new table.
