/-
The proof of `cc.onCallBegin()` (`Spec/google_golang_org/grpc/ClientConn__onCallBegin.lean`) over the
translated model (`models/grpc/model_clientconn.go:276-288`): `cc.mu`'s writer (`cliConnMu_take`/`_give`,
as `onCallEnd`), grpc's package fact for the two errors, and `exitIdleMode`'s general spec (`specCore`):
its error is `errConnClosing`'s value exactly when it is not `nil` and not the fresh `*errorString` of a
failed `Build` (whose message field differs from `errConnClosing`'s).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__onCallBegin
public import Spec.google_golang_org.grpc.ClientConn__exitIdleMode
public import Perennial.Proof.sync.RWMutexGuard
public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

open google_golang_org.grpc (ClientConn)

theorem grpc.ClientConn.onCallBegin.wp_proof
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_exitIdleMode : grpc.ClientConn.exitIdleMode.specCore (GF := GF) (hG := hG)) :
    grpc.ClientConn.onCallBegin.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok
  wp_start as ⟨#Hcore, #Hall⟩
  ihave #Hcore0 := Hcore
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%x0, #Hecc, #Hecf⟩,
    ⟨%e0, #Hcce, -⟩, -⟩
  (try wp_auto)
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod cliConnMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  icases Hstr with (⟨%s, %M, >Hs, >%Hsnn, HM, Hcl⟩ | ⟨Hclosed, >%Hrwn, >#Hfd⟩)
  rotate_left
  · -- closed: `ErrClientConnClosing`
    iunfold grpcConnClosedRaw at Hclosed
    icases Hclosed with >#Hclosed
    (try wp_auto)
    imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok] with Hsc
    · inext
      iunfold connMuW
      iexists rw, idle, n
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      iright
      iunfold grpcConnClosedRaw
      iframe #
      ipureintro; exact Hrwn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    (try wp_auto)
    iapply HΦ
    iright
    iexact Hcce
  (try wp_auto)
  wp_if_destruct
  · exfalso
    exact Hsnn rfl
  (try wp_auto)
  imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hs HM Hcl] with Hsc
  · inext
    iunfold connMuW
    iexists rw, idle, _
    iframe
    isplitr
    · ipureintro; exact Hidle_rw
    ileft
    iexists s, M
    iframe
    ipureintro; exact Hsnn
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
  (try wp_auto)
  wp_apply wp_exitIdleMode conn γ addrs ics dopts Ok $$ [$Hcore0 $Hall] as %err Herr
  icases Herr with (%Hnil | #Hg | ⟨%x2, %msg, %Hx2, #Hx2s⟩)
  · subst Hnil
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro; rfl
  · icombine Hg Hecc gives %He
    subst He
    (try wp_auto)
    iapply HΦ
    iright
    iexact Hcce
  · obtain ⟨rfl, hmsg⟩ := Hx2
    by_cases hx : x2 = x0
    · subst hx
      icombine Hx2s Hecf gives %Hm
      exact absurd Hm hmsg
    (try wp_auto)
    rw [decide_eq_false hx]
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
