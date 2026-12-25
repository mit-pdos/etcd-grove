/- `net.ParseIP` over `net/netip`'s functions' proofs. -/
module

public import Net.Proof.net.ParseIP
public import Net.Proof.net.parseIP
public import Proof.net.netip.ParseAddr
public import Proof.net.netip.parseIPv4
public import Proof.net.netip.parseIPv4Fields
public import Proof.net.netip.AddrFrom4
public import Proof.net.netip.Addr__Zone
public import Proof.net.netip.Addr__As16

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem ParseIP.wp_linked : ParseIP.spec (GF := GF) (hG := hG) :=
  ParseIP.wp_proof (parseIP.wp_proof
    (net.netip.ParseAddr.wp_proof (net.netip.parseIPv4.wp_proof net.netip.parseIPv4Fields.wp_proof net.netip.AddrFrom4.wp_proof))
    net.netip.Addr.Zone.wp_proof net.netip.Addr.As16.wp_proof)

end linked

end net
end Perennial
