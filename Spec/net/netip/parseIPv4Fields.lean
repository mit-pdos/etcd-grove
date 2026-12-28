/-
`parseIPv4Fields(in, off, end, fields)` (`net/netip/netip.go`, go1.27.3) of a whole canonical dotted IPv4 address:
the four fields (`b`, of which `s` is the text) are stored, no error.
(real start-up, 2026-12-24)
-/
module
public import Proof.net.netip.V4Defs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

/-- See the file header. -/
abbrev parseIPv4Fields.spec : Prop :=
  ∀ (s : GoString),
  EtcdGrove.netutil.ipv4Host s →
  s.length < 2 ^ 63 →
  ∀ (f : GoSlice),
  ∀ (bs : List w8),
  bs.length = 4 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip ∗ f ↦* bs }}
    (App (App (App (App (Val (@! net.netip.parseIPv4Fields)) (Val #s)) (Val #(W64 0))) (Val #(W64 s.length))) (Val #f))
  {{ (b : V4), RET #(interface.nil : GoInterface); f ↦* b.bytes ∗ ⌜b.text = s⌝ }}

end net.netip
end Perennial
