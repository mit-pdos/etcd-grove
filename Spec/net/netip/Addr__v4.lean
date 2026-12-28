/-
`(Addr).v4(i)` (`net/netip/netip.go`, go1.27.3): byte `i` of an IPv4 address.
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
abbrev Addr.v4.spec : Prop :=
  ∀ (b : V4) (a : Addr) (i x : w8), a.addr'.lo' = b.lo → b.bytes[i.toNat]? = some x →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.netip }}
    (App (Val (a @!! Addr.ty @!! go!"v4")) (Val #i))
  {{ RET #x; True }}

end net.netip
end Perennial
