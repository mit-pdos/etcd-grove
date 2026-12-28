/-
`AddrFromSlice(slice)` (`net/netip/netip.go`, go1.27.3; the body translated is `models/net/netip`'s) of four bytes:
their IPv4 address.
-/
module
public import Proof.net.netip.V4Defs

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

/-- See the file header. -/
abbrev AddrFromSlice.spec : Prop :=
  ∀ (b : V4) (sl : GoSlice) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip ∗ sl ↦*{dq} b.bytes }}
    (App (Val (@! net.netip.AddrFromSlice)) (Val #sl))
  {{ (a : Addr), RET (PairV #a #true); isAddr4 b a ∗ sl ↦*{dq} b.bytes }}

end net.netip
end Perennial
