/-
The proof of `grpc.connectivityStateManager.updateState`
(`Spec/google_golang_org/grpc/connectivityStateManager__updateState.lean`).
-/
module

public import Spec.google_golang_org.grpc.connectivityStateManager__updateState
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

theorem grpc.connectivityStateManager.updateState.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.connectivityStateManager.updateState.spec (GF := GF) (hG := hG) := by
  intro csm st
  wp_start as #Hcsm
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold csMgrOk at Hcsm
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases Hcsm with ⟨%γHcsm, #Hcsm⟩
  wp_apply wp_Lock $$ [$Hcsm] as ⟨Hlk, HR⟩
  icases HR with ⟨%s, %ch, Hst, Hch, Hbc⟩
  try wp_auto
  wp_if_destruct
  · wp_apply wp_Unlock $$ [$Hcsm $Hlk Hst Hch Hbc]
    · inext; iexists _, ch; iframe
    try wp_auto
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_Unlock $$ [$Hcsm $Hlk Hst Hch Hbc]
    · inext; iexists _, ch; iframe
    try wp_auto
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_Unlock $$ [$Hcsm $Hlk Hst Hch Hbc]
    · inext; iexists st, _; iframe
    try wp_auto
    iapply HΦ; itrivial
  · icases Hbc with (%Hz | ⟨%γc, Hbc⟩)
    · exact absurd Hz Hif
    wp_apply wp_broadcast_chan_close ch γc _ $$ [$Hbc] as -
    · imodintro; itrivial
    try wp_auto
    wp_apply wp_Unlock $$ [$Hcsm $Hlk Hst Hch]
    · inext; iexists st, _; iframe; ileft; ipureintro; rfl
    try wp_auto
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
