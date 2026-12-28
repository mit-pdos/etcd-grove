/-
The proof of `grpc.ClientConn.removeStream`: under `cc.mu`'s write side (`connMuW`), the map
delete (the streams' facts of a smaller map), or nothing on the closed connection.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__removeStream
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

theorem grpc.ClientConn.removeStream.wp_proof
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.removeStream.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok s
  wp_start as #Hcore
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
  icases Hstr with (⟨%sm, %M, >Hsm, >%Hsnn, >HM, Hcl⟩ | ⟨Hclosed, >%Hrwn, Hfd⟩)
  · (try wp_auto)
    wp_if_destruct
    · exfalso
      exact Hsnn rfl
    · (try wp_auto)
      wp_apply (wp_mapDelete_underlying (K := Loc) (V := Unit)
        (t := go.GoType.MapType (go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty)
          (go.GoType.StructType [])) sm M s) $$ HM as HM
      imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hsm HM Hcl] with Hsc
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
        iapply (BigSepM.bigSepM_subseteq (Φ := fun k (_ : Unit) => streamCloseOk (GF := GF) k)
          (m₁ := M) (m₂ := GMap.delete s M)
          (Iris.Std.LawfulPartialMap.delete_subset_self (m := M) (i := s))) $$ Hcl
      wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
      (try wp_auto)
      iapply HΦ
      itrivial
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
    itrivial

end proof

end EtcdGrove
end Perennial
