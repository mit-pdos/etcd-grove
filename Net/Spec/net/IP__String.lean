/-
`(IP).String()` (`net/ip.go`, go1.27.3) of an IPv4 address's 16-byte form (as `ParseIP` returns): the dotted text.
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
abbrev IP.String.spec : Prop :=
  ∀ (ip : GoSlice) (dq : DFrac) (b : net.netip.V4),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ ip ↦*{dq} b.in6 }}
    (App (Val (ip @!! net.IP.ty @!! go!"String")) (Val #()))
  {{ RET #(b.text); True }}

end spec

end net
end Perennial
