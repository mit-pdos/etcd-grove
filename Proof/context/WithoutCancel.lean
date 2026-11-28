/-
Proof of `Spec/context/WithoutCancel.lean`, over Perennial's translation of Go's `WithoutCancel`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.context.WithoutCancel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

theorem context.WithoutCancel.wp_proof : context.WithoutCancel.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start
  try wp_auto
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
