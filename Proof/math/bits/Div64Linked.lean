/-
`math/bits.Div64` and `LeadingZeros64` linked (lease timing S5 stage B, #90, 2026-12-07): their proofs
(`Proof/math/bits/Div64.lean`, `LeadingZeros64.lean`) applied to Perennial's proved `Len64`. The server's Link
passes `math.bits.wp_Div64` to `ServerConfig.LeaseLocalAckWindow` (an `=` callee). Lean-first.
-/
module

public import Proof.math.bits.Div64
public import Proof.math.bits.LeadingZeros64
public import Perennial.Proof.math.bits.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

theorem math.bits.wp_LeadingZeros64 : math.bits.LeadingZeros64.spec (GF := GF) (hG := hG) :=
  math.bits.LeadingZeros64.wp_proof _root_.Perennial.math.bits.wp_Len64

theorem math.bits.wp_Div64 : math.bits.Div64.spec (GF := GF) (hG := hG) :=
  math.bits.Div64.wp_proof math.bits.wp_LeadingZeros64

end linked

end EtcdGrove
end Perennial
