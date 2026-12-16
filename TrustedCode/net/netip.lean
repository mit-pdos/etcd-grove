/-
Trusted code of `net/netip` (namespace of the generated package; project etcd of `etc/goose.py`,
`Code/net/netip.toml`): the `opaque` bodies of `ParseAddr` and `Addr.Is4`, which `net/url`'s translated `parseHost`
calls (etcd-grove#94 pinC boot, 2026-12-16).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace net.netip
section code

/-- `ParseAddr(s string) (Addr, error)` (go1.27.3 `net/netip/netip.go:114`): an IPv4 (`parseIPv4`) or IPv6
(`parseIPv6`, with a zone) address, by the first `.` or `:` of `s`. `net/url`'s `parseHost` calls it on a bracketed
IP literal's text. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant
of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which
the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function
to another body (pin gate, etcd-grove#94). Nothing is claimed about it: `url.Parse.spec`'s premise excludes the branch
of `parseHost` that calls it (`Proof/net/url/Defs.lean`, `parseOk`). Until 2026-12-16 names-only (the entry free). -/
opaque ParseAddr.impl [GooseExts] [GoGlobalContext] : val

/-- `(Addr).Is4() bool` (go1.27.3 `net/netip/netip.go:460`): `ip.z == z4`, a comparison with the package variable
`z4` (`unique.Make(addrDetail{})`, `[[skip]]`ped in `Code/net/netip.toml`, hence not translated). `net/url`'s
`parseHost` calls it on `ParseAddr`'s result. **An `opaque` body, not a model**, as `ParseAddr`'s: nothing here says
what it does, and nothing is claimed about it. Until 2026-12-16 names-only (the entry free). -/
opaque Addr.Is4.impl [GooseExts] [GoGlobalContext] : val

end code
end net.netip

end Perennial
