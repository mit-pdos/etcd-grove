/-
`AddrFrom4(addr)` (`net/netip/netip.go`): the IPv4 address of the four bytes (`isAddr4`).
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
abbrev AddrFrom4.spec : Prop :=
  ∀ (b : V4),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip }}
    (App (Val (@! net.netip.AddrFrom4)) (Val #(array.mk 4 b.bytes : GoArray w8 4)))
  {{ (a : Addr), RET #a; isAddr4 b a }}

end net.netip
end Perennial
