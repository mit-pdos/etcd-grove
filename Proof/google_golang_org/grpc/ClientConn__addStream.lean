/-
The proof of `grpc.ClientConn.addStream`: under `cc.mu`'s write side (`connMuW`), the map insert
and its `streamCloseOk`, or `false` on the closed connection.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__addStream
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

theorem grpc.ClientConn.addStream.wp_proof
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.addStream.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok s
  wp_start as ⟨#Hcore, Hs⟩
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod cliConnMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  icases Hstr with (⟨%sm, %M, >Hsm, >%Hsnn, >HM, Hcl⟩ | ⟨Hclosed, >%Hrwn, Hfd⟩)
  · (try wp_auto)
    wp_if_destruct
    · exfalso
      exact Hsnn rfl
    (try wp_auto)
    wp_apply (wp_mapInsert (K := Loc) (V := Unit)
      (go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty)) $$ HM as HM
    (try wp_auto)
    imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hsm HM Hcl Hs] with Hsc
    · inext
      iunfold connMuW
      iexists rw, idle, n
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      ileft
      iexists sm, _
      iframe
      isplitr
      · ipureintro; exact Hsnn
      iapply (BigSepM.bigSepM_insert_elim (Φ := fun k (_ : Unit) => streamCloseOk (GF := GF) k)
        (m := M) (i := s) (x := ())) $$ Hs Hcl
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    (try wp_auto)
    iapply HΦ
    ileft; ipureintro; rfl
  · iunfold grpcConnClosedRaw at Hclosed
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
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iunfold grpcConnClosedRaw; iexact Hclosed

end proof

end EtcdGrove
end Perennial
