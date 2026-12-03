/-
The proof of `Spec/google_golang_org/grpc/internal/grpcsync/Event__HasFired.lean`, over grpc's
translated `Event.HasFired` and Perennial's `atomic.Bool.Load`.
-/
module

public import Spec.google_golang_org.grpc.internal.grpcsync.Event__HasFired
public import Perennial.Spec.sync.atomic.Bool__Load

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
variable [package_sem : google_golang_org.grpc.internal.grpcsync.Assumptions]
variable [atomic_sem : sync.atomic.Assumptions]

theorem grpcsync.Event.HasFired.wp_proof
    (wp_Load : sync.atomic.Bool.Load.spec (GF := GF) (hG := hG)) :
    grpcsync.Event.HasFired.spec (GF := GF) (hG := hG) := by
  intro e dq
  iintro %Φ #Hpkg HΦ
  wp_method_call
  wp_auto
  wp_apply_core (wp_Load _ dq) $$ [] [-]
  · iPkgInit
  imod HΦ
  imodintro
  inext
  icases HΦ with ⟨%b, Hb, Hcl⟩
  iexists b
  iframe Hb
  iintro Hb
  imod Hcl $$ Hb with HΦ
  imodintro
  wp_auto
  iexact HΦ

end proof

end EtcdGrove
end Perennial
