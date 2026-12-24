/-
`net.ParseIP(s)` (`net/ip.go:531`, go1.27.3) of a canonical dotted IPv4 address: an address, not nil. (real start-up,
2026-12-24)

**Not proved, and linked nowhere**: `ParseIP` is not translated (`Net/Code/net.toml` leaves it out), and what it calls,
`netip.ParseAddr`, is an opaque trusted body (`TrustedCode/net/netip.lean`), of which nothing follows. The proofs that
need it (`embed.checkBindURLs`, `Config.Validate`) take this spec as a hypothesis.
-/
module

public import Net.Proof.net.Base
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev ParseIP.spec : Prop :=
  ∀ (s : GoString), EtcdGrove.netutil.ipv4Host s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net }}
    (App (Val (@! net.ParseIP)) (Val #s))
  {{ (ip : GoSlice), RET #ip; ⌜ip ≠ slice.nil⌝ }}

end spec

end net
end Perennial
