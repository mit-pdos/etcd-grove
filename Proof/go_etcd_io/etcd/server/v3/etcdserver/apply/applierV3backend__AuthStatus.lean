/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__AuthStatus
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__newHeader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReplyRo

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

theorem apply.applierV3backend.AuthStatus.wp_proof
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.AuthStatus.spec (GF := GF) (hG := hG) := by
  intro E Ch p log
  wp_start as ⟨#Hb, Htt, Hkv⟩
  ihave #Hb' := Hb
  iunfold apply.backendIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, -, #Has, -⟩
  iunfold apply.isAuthStore at Has
  icases Has with ⟨%ai, %Hai, -, -, -, -, #HEn, #HRev, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  iunfold apply.kvOwn at Hkv
  icases Hkv with ⟨⟨%cr, Hsw⟩, Hbk, Hll, Hard⟩
  wp_apply HEn $$ [$Hard] as %en ⟨Hard, -⟩
  wp_apply HRev as %rev -
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  irename «$r0» => Hl
  generalize «$r0_ptr» = l at *
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  -- the reply frozen (#81 R-W D9 extended to `AuthStatus`)
  iStructNamedPrefix Hl "R"
  imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod apply.adminResp_pbMsg etcdserverpb.AuthStatusResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ipersist REnabled
  ipersist RAuthRevision
  ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthStatusRespC (GF := GF)) l GoInterface.nil $$ []
  · iunfold apply.adminRespRo; iright
    iapply apply.authStatusResp_roC l h hc
    iframe RHeader Hhc REnabled RAuthRevision Hrpb; ipureintro; exact Hlnn
  imodintro
  iapply HΦ
  isplitl [Htt]
  · iexact Htt
  isplitl
  · iunfold apply.kvOwn
    iframe Hbk Hll Hard
    iexists cr; iexact Hsw
  isplitr
  · iapply applyErrIs_nil
  isplitr
  · ipureintro; intro _; exact Hlnn
  iexact Hro

end proof

end EtcdGrove
end Perennial
