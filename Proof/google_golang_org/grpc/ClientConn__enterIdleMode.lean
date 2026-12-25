/-
The proof of `grpc.ClientConn.enterIdleMode`
(`Spec/google_golang_org/grpc/ClientConn__enterIdleMode.lean`): `cc.idleMu`'s invariant (`connIdleInv`)
and `cc.mu`'s write side (`connMuW`) hold the two halves of `γ.wrap`; going idle sets both to `nil`, and
the wrapper's arm of `connIdleInv` is what `ccResolverWrapper.close` takes, which gives the builder's
state `S` back for `connIdleInv`'s `nil` arm.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__enterIdleMode
public import Spec.google_golang_org.grpc.ccResolverWrapper__close
public import Spec.google_golang_org.grpc.connectivityStateManager__updateState
public import Proof.google_golang_org.grpc.InvGrpcCliConn
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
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

theorem grpc.ClientConn.enterIdleMode.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_updateState : grpc.connectivityStateManager.updateState.spec (GF := GF) (hG := hG))
    (wp_close : grpc.ccResolverWrapper.close.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.enterIdleMode.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok
  wp_start as #Hcore
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases HidleMu with ⟨%γHidleMu, #HidleMu⟩
  wp_apply wp_Lock $$ [$HidleMu] as ⟨HidleLk, HI⟩
  iunfold connIdleInv at HI
  icases HI with ⟨%rw0, Hw0, HIarm⟩
  (try wp_auto)
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod cliConnMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  icases Hstr with (⟨%sm, %M, >Hsm, >%Hsnn, >HM, Hcl⟩ | ⟨Hclosed, >%Hrwn, Hfd⟩)
  rotate_left
  · -- closed: `cc.streams` is `nil`
    iunfold grpcConnClosedRaw at Hclosed
    imod Hclosed
    icases Hclosed with #Hclosed
    (try wp_auto)
    imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hfd] with Hsc
    · inext
      iunfold connMuW
      iexists rw, idle, n
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      iright
      iframe Hfd
      isplitr
      · iunfold grpcConnClosedRaw; iexact Hclosed
      ipureintro; exact Hrwn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    (try wp_auto)
    iapply HΦ; itrivial
  (try wp_auto)
  wp_if_destruct
  · exfalso; exact Hsnn rfl
  cases idle
  rotate_left
  · -- idle already
    (try wp_auto)
    imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hsm HM Hcl] with Hsc
    · inext
      iunfold connMuW
      iexists rw, _, _
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      ileft
      iexists sm, M
      iframe
      ipureintro; exact Hsnn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    (try wp_auto)
    iapply HΦ; itrivial
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · -- active calls
    (try wp_auto)
    imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hsm HM Hcl] with Hsc
    · inext
      iunfold connMuW
      iexists rw, _, _
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      ileft
      iexists sm, M
      iframe
      ipureintro; exact Hsnn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    (try wp_auto)
    iapply HΦ; itrivial
  -- going idle: both halves of `γ.wrap` to `nil`
  (try wp_auto)
  icombine Hw0 Hwrap gives %Hag
  obtain ⟨-, hrw0⟩ := Hag
  subst hrw0
  imod dghostVar_update_halves null γ.wrap _ _ $$ Hw0 Hwrap with ⟨Hw0, Hwrap⟩
  imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hsm HM Hcl] with Hsc
  · inext
    iunfold connMuW
    iexists null, true, _
    iframe
    isplitr
    · ipureintro; intro _; rfl
    isplitr
    · ileft; ipureintro; rfl
    ileft
    iexists sm, M
    iframe
    ipureintro; exact Hsnn
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
  (try wp_auto)
  wp_apply wp_updateState $$ [$HcsmOk]
  (try wp_auto)
  wp_apply wp_close _ conn addrs S $$ [$HIarm] as ⟨HS, -⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HS]
  · inext
    iunfold connIdleInv
    iexists null
    iframe
    ileft
    iframe
    ipureintro; rfl
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
