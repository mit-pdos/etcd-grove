/-
`(Addr).Zone()` (`net/netip/netip.go`) of an IPv4 address: none.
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
abbrev Addr.Zone.spec : Prop :=
  ∀ (a : Addr),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip ∗ isV4 a }}
    (App (Val (a @!! Addr.ty @!! go!"Zone")) (Val #()))
  {{ RET #(go!""); True }}

end net.netip
end Perennial
