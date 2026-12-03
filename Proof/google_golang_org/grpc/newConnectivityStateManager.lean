/-
The proof of `grpc.newConnectivityStateManager` (`Spec/google_golang_org/grpc/newConnectivityStateManager.lean`).
-/
module

public import Spec.google_golang_org.grpc.newConnectivityStateManager

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.newConnectivityStateManager.wp_proof :
    grpc.newConnectivityStateManager.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  irename «$r0» => Hr
  generalize «$r0_ptr» = csm at *
  iStructNamedPrefix Hr "f"
  imod sync.init_Mutex
      iprop(∃ (st : google_golang_org.grpc.connectivity.State) (ch : GoChan),
        structFieldRef google_golang_org.grpc.connectivityStateManager go!"state" csm ↦ st ∗
        structFieldRef google_golang_org.grpc.connectivityStateManager go!"notifyChan" csm ↦ ch ∗
        (⌜ch = zero_val GoChan⌝ ∨ ∃ γc : ChanNames, ownBroadcastChan ch γc iprop(True) Broadcast.Pending))
      ⊤ _ $$ fmu [fstate fnotifyChan] with #Hm
  · inext
    iexists _, _
    iframe
    ileft
    ipureintro; rfl
  imodintro
  iapply HΦ
  iunfold csMgrOk
  iexact Hm

end proof

end EtcdGrove
end Perennial
