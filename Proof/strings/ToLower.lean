/-
`strings.ToLower`'s spec, from Perennial's (`strings.wp_ToLower`, over Go's code and case table) and
`strings.mapRunes_lowersTo` (until 2026-12-28 the axiom `strings.ToLower.implOk`, of an `opaque` body).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.strings.ToLower
public import Proof.strings.LowerRunes
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

theorem strings.ToLower.wp_proof : strings.ToLower.spec (GF := GF) (hG := hG) := by
  intro s
  iintro %Φ #Hpkg HΦ
  wp_apply (_root_.Perennial.strings.wp_ToLower s) $$ [$Hpkg]
  iapply HΦ
  ipureintro
  exact fun w hw => eq_comm.trans (eq_comm.trans (strings.mapRunes_lowersTo s w hw))

end proof

end EtcdGrove
end Perennial
