/-
`(IP).To4()` (`net/ip.go`, go1.27.3) of an IPv4 address's 16-byte form: its last four bytes, in place.
-/
module

public import Net.Proof.net.Base
public import Proof.net.netip.V4Text

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev IP.To4.spec : Prop :=
  ∀ (ip : GoSlice) (dq : DFrac) (b : net.netip.V4),
  {{ (ip ↦*{dq} b.in6 : IProp GF) }}
    (App (Val (ip @!! net.IP.ty @!! go!"To4")) (Val #()))
  {{ RET #(slice.slice ip w8 (W64 12) (W64 16)); ip ↦*{dq} b.in6 }}

end spec

end net
end Perennial
