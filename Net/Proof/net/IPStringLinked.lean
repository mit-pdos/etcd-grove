/- `IP.To4` and `IP.String` over `net/netip`'s functions' proofs. -/
module

public import Net.Proof.net.IP__String
public import Net.Proof.net.IP__appendTo
public import Net.Proof.net.IP__To4
public import Net.Proof.net.isZeros
public import Proof.net.netip.AddrFrom4
public import Proof.net.netip.AddrFromSlice
public import Proof.net.netip.Addr__AppendTo
public import Proof.net.netip.Addr__appendTo4
public import Proof.net.netip.Addr__v4
public import Proof.net.netip.appendDecimal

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

theorem IP.To4.wp_linked : IP.To4.spec (GF := GF) (hG := hG) := IP.To4.wp_proof isZeros.wp_proof

theorem IP.String.wp_linked : IP.String.spec (GF := GF) (hG := hG) :=
  IP.String.wp_proof (IP.appendTo.wp_proof IP.To4.wp_linked
    (net.netip.AddrFromSlice.wp_proof net.netip.AddrFrom4.wp_proof)
    (net.netip.Addr.AppendTo.wp_proof
      (net.netip.Addr.appendTo4.wp_proof net.netip.Addr.v4.wp_proof net.netip.appendDecimal.wp_proof)))

end linked

end net
end Perennial
