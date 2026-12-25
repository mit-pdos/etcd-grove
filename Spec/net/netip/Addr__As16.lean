/-
`(Addr).As16()` (`net/netip/netip.go`): some 16 bytes (nothing reads which).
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
  ∀ (a : Addr),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip }}
    (App (Val (a @!! Addr.ty @!! go!"As16")) (Val #()))
  {{ (x : GoArray w8 16), RET #x; True }}

end net.netip
end Perennial
