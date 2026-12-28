/-
The proof of `grpc.ClientConn.getServerName`: loads of the read-only fields.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__getServerName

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

theorem grpc.ClientConn.getServerName.wp_proof :
    grpc.ClientConn.getServerName.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok addr
  wp_start as #Hcore
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hd2 := Hd
  iStructNamedPrefix Hd2 "d"
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      iexists au, d
      iframe Hau Hd
      ipureintro; simp_all
    · (try wp_auto)
      iapply HΦ
      iexists au, d
      iframe Hau Hd
      ipureintro; simp_all
  · (try wp_auto)
    iapply HΦ
    iexists au, d
    iframe Hau Hd
    ipureintro; simp_all

end proof

end EtcdGrove
end Perennial
