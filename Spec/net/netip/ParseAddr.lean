/-
`ParseAddr(s)` (`net/netip/netip.go:114`, go1.27.3) of a canonical dotted IPv4 address: the address of the four bytes `b` it is
the text of, no error.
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
abbrev ParseAddr.spec : Prop :=
  ∀ (s : GoString),
  EtcdGrove.netutil.ipv4Host s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip }}
    (App (Val (@! net.netip.ParseAddr)) (Val #s))
  {{ (a : Addr) (b : V4), RET (PairV #a #(interface.nil : GoInterface)); isAddr4 b a ∗ ⌜b.text = s⌝ }}

end net.netip
end Perennial
