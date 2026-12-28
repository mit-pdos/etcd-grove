/-
`isZeros(p)` (`net/ip.go`, go1.27.3) of a slice of zero bytes: true.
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
abbrev isZeros.spec : Prop :=
  ∀ (p : GoSlice) (dq : DFrac) (n : Nat),
  {{ (p ↦*{dq} List.replicate n (W8 0) : IProp GF) }}
    (App (Val (@! net.isZeros)) (Val #p))
  {{ RET #true; p ↦*{dq} List.replicate n (W8 0) }}

end spec

end net
end Perennial
