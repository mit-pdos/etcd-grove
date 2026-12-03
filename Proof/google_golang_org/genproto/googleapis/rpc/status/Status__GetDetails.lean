/-
The proof of `Spec/google_golang_org/genproto/googleapis/rpc/status/Status__GetDetails.lean`, over
genproto's translated `Status.GetDetails`.
-/
module

public import Spec.google_golang_org.genproto.googleapis.rpc.status.Status__GetDetails

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.genproto.googleapis.rpc.status.Assumptions]

theorem spb.Status.GetDetails.wp_proof : spb.Status.GetDetails.spec (GF := GF) (hG := hG) := by
  intro p c m
  wp_start as #Hp
  unfold status.pbStatusRO status.pbStatusRestRO
  icases Hp with ⟨%hp, -, -, %u, %d, %ub, %ds, -, -, -, #Hd, #Hds, #Hany⟩
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  iapply HΦ
  iexists ds
  iframe Hd Hds Hany

end proof

end EtcdGrove
end Perennial
