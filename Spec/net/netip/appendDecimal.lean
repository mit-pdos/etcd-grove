/-
`appendDecimal(b, x)` (`net/netip/netip.go`, go1.27.3): `x`'s canonical decimal text (`dec`) appended to `b`.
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
abbrev appendDecimal.spec : Prop :=
  ∀ (sl : GoSlice) (bs : List w8) (x : w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1) }}
    (App (App (Val (@! net.netip.appendDecimal)) (Val #sl)) (Val #x))
  {{ (sl' : GoSlice), RET #sl'; sl' ↦* (bs ++ dec x) ∗ ownSliceCap w8 sl' (DFrac.own 1) }}

end net.netip
end Perennial
