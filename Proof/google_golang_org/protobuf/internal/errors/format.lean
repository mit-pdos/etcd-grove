/-
The proof of `format.spec` over the real code: the loop over the arguments runs zero times.
Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.google_golang_org.protobuf.internal.errors.format
public import Perennial.Proof.fmt.Link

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

theorem format.wp_proof [HasExt reflectExt] : format.spec (GF := GF) (hG := hG) := by
  intro f ps hf hfit hq
  wp_start as -
  wp_auto
  wp_for
  wp_apply (fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf f ps slice.nil [] [] (DFrac.own 1) hf hfit .nil hq) $$ [] as %s ⟨-, %hs⟩
  · iapply ownSlice_nil
  subst hs
  iapply HΦ
  itrivial

end x

end EtcdGrove.pberrors
end Perennial
