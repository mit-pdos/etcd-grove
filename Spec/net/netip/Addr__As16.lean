/-
`(Addr).As16()` (`net/netip/netip.go`): of an IPv4 address, its 16-byte form `::ffff:b` (`V4.in6`).
(real start-up, 2026-12-24)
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
abbrev Addr.As16.spec : Prop :=
  ∀ (b : V4) (a : Addr),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip ∗ isAddr4 b a }}
    (App (Val (a @!! Addr.ty @!! go!"As16")) (Val #()))
  {{ RET #(array.mk 16 b.in6 : GoArray w8 16); True }}

end net.netip
end Perennial
