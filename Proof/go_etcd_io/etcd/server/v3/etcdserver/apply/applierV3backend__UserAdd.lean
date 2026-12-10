/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__UserAdd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__newHeader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]


theorem apply.applierV3backend.UserAdd.wp_proof
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.UserAdd.spec (GF := GF) (hG := hG) := by
  intro E Ch p r log Pre Q Post info
  wp_start as ⟨#Hb, ⟨⟨⟨%um, #Hr, %Hn⟩, HRW⟩, %Hadm⟩, Htt, Hpre⟩
  ihave #Hr := apply.authUserAddIs_req _ _ $$ Hr
  icases apply.mPreW_split $$ Hpre with ⟨%cr, %B, Hsw, Hcs, Hwt, Hrt, Htie, Hres, Hkv⟩
  ihave #Hb' := Hb
  iunfold apply.backendIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, -, #Has, -⟩
  iunfold apply.isAuthStore at Has
  icases Has with ⟨%ai, %Hai, -, -, -, -, -, -, -, -, -, #HM, -⟩
  iunfold apply.authReqContractN at HM
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %r %um.name %B %Pre %Q %Post [$Hcs $HRW $Hwt $Hrt $Htie] as %resp %err ⟨HPP, Hrt, Htie, Hhdr, #HeI, HRW⟩
  · isplitr
    · ipureintro; exact Hadm
    isplitr
    · iexists um.noPassword; iexact Hr
    ipureintro; exact Hn
  wp_if_destruct
  · -- no response
    iapply HΦ
    isplitl [Htt]
    · iexact Htt
    isplitl; rotate_left
    · first | iexact HeI | iapply applyErrIs_nil
    iapply (apply.mPostW_backend _ _ _ _ _ B cr)
    iframe
  · -- a response: its header
    iunfold apply.respHdrOk at Hhdr
    icases Hhdr with (%Hn | ⟨%h0, Hh⟩)
    · exact absurd Hn Hif
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, -⟩
    iapply HΦ
    isplitl [Htt]
    · iexact Htt
    isplitl; rotate_left
    · first | iexact HeI | iapply applyErrIs_nil
    iapply (apply.mPostW_backend _ _ _ _ _ B cr)
    iframe

end proof

end EtcdGrove
end Perennial
