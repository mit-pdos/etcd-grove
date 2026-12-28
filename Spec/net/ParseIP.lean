/-
`net.ParseIP(s)` (`net/ip.go:531`, go1.27.3) of a canonical dotted IPv4 address: the 16-byte form
(`::ffff:b`, `V4.in6`) of the four bytes `b` it is the text of, in a new slice, not nil. (real start-up,
2026-12-24)

Proved in `Net/Proof/net/ParseIP.lean` over the bodies of `parseIP` and `net/netip`'s `ParseAddr` (translated since
2026-12-24, over the model of `unique` in `models/unique`).
-/
module

public import Net.Proof.net.Base
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs
public import Proof.net.netip.V4Text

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
  {{ (ip : GoSlice) (b : net.netip.V4), RET #ip; ip ↦* b.in6 ∗ ⌜ip ≠ slice.nil ∧ b.text = s⌝ }}

end spec

end net
end Perennial
