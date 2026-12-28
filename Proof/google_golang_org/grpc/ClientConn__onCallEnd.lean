/-
The proof of `grpc.ClientConn.onCallEnd` (`Spec/google_golang_org/grpc/ClientConn__onCallEnd.lean`):
the counter under `cc.mu`'s write side (`connMuW`, either arm), then `modelChoose` and
`enterIdleMode`'s spec.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__onCallEnd
public import Spec.google_golang_org.grpc.ClientConn__enterIdleMode
public import Spec.google_golang_org.grpc.modelChoose
public import Proof.google_golang_org.grpc.InvGrpcCliConn
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

open google_golang_org.grpc (ClientConn)

theorem grpc.ClientConn.onCallEnd.wp_proof
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_modelChoose : grpc.modelChoose.spec (GF := GF) (hG := hG))
    (wp_enterIdleMode : grpc.ClientConn.enterIdleMode.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.onCallEnd.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok
  wp_start as #Hcore
  ihave #Hcore0 := Hcore
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod cliConnMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  (try wp_auto)
  imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hstr] with Hsc
  · inext
    iunfold connMuW
    iexists rw, idle, _
    iframe
    ipureintro; exact Hidle_rw
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
  (try wp_auto)
  wp_if_destruct
  · wp_apply wp_modelChoose as %b -
    (try wp_auto)
    cases b
    · (try wp_auto)
      iapply HΦ; itrivial
    · (try wp_auto)
      wp_apply wp_enterIdleMode $$ [$Hcore0]
      (try wp_auto)
      iapply HΦ; itrivial
  · (try wp_auto)
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
