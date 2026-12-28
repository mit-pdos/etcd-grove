/-
`(IP).appendTo(b)` (`net/ip.go`, go1.27.3) of an IPv4 address's 16-byte form: its text (`V4.text`) appended.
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
abbrev IP.appendTo.spec : Prop :=
  ∀ (ip : GoSlice) (dq : DFrac) (b : net.netip.V4) (sl : GoSlice) (bs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ ip ↦*{dq} b.in6 ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1) }}
    (App (Val (ip @!! net.IP.ty @!! go!"appendTo")) (Val #sl))
  {{ (sl' : GoSlice), RET #sl'; sl' ↦* (bs ++ b.text) ∗ ownSliceCap w8 sl' (DFrac.own 1) }}

end spec

end net
end Perennial
