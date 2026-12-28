/-
`(Addr).appendTo4(ret)` (`net/netip/netip.go`, go1.27.3) of an IPv4 address: its text (`V4.text`) appended to `ret`.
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
abbrev Addr.appendTo4.spec : Prop :=
  ∀ (b : V4) (a : Addr) (sl : GoSlice) (bs : List w8), a.addr'.lo' = b.lo →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1) }}
    (App (Val (a @!! Addr.ty @!! go!"appendTo4")) (Val #sl))
  {{ (sl' : GoSlice), RET #sl'; sl' ↦* (bs ++ b.text) ∗ ownSliceCap w8 sl' (DFrac.own 1) }}

end net.netip
end Perennial
