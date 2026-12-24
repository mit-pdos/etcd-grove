/-
The proof of `New.spec` over the real code.
Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.google_golang_org.protobuf.internal.errors.New
public import Spec.google_golang_org.protobuf.internal.errors.format

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.pberrors

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section x
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.internal.errors.Assumptions]

theorem New.wp_proof (wp_format : format.spec (GF := GF) (hG := hG)) : New.spec (GF := GF) (hG := hG) := by
  intro f ps hf hfit hq
  wp_start as -
  wp_auto
  wp_apply (wp_format f ps hf hfit hq)
  wp_alloc_anon
  wp_auto
  iapply HΦ
  iframe

end x

end EtcdGrove.pberrors
end Perennial
