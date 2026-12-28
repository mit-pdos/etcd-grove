/-
The proof of `grpc.ClientConn.connectionError`: a load under `cc.lceMu`.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__connectionError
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
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

open google_golang_org.grpc (ClientConn)

theorem grpc.ClientConn.connectionError.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.connectionError.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok
  wp_start as #Hcore
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hlce with ⟨%γHlce, #Hlce⟩
  wp_apply wp_Lock $$ [$Hlce] as ⟨Hlk, HR⟩
  icases HR with ⟨%e, He⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hlce $Hlk He]
  · inext
    iexists e
    iframe
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
