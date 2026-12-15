/-
The proof of `grpc.clientTransportStream.BytesReceived`
(`Spec/google_golang_org/grpc/clientTransportStream__BytesReceived.lean`): the field read under `s.mu`, the
caller's update run on the meaning.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__BytesReceived
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.clientTransportStream.BytesReceived.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.BytesReceived.spec (GF := GF) (hG := hG) := by
  intro s E Q
  wp_start as ⟨#Hmu, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold cliStateMu at Hmu
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold cliStateLk at HR
  icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, HE⟩
  imod HU $$ HE with ⟨HE, HQ⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 HE]
  · inext
    iunfold cliStateLk
    iexists σ
    iframe
  (try wp_auto)
  iapply HΦ
  iexists σ
  iframe HQ
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
