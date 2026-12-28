/-
Proof of `Spec/go_etcd_io/etcd/client/v3/lessor__keepAliveOnce.lean` (#90 E3, design `/shared/tmp/lease-keepalive.md`
§2 (b)). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__keepAliveOnce
public import Spec.go_etcd_io.etcd.client.v3.retryLeaseClient__LeaseKeepAlive
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__GetHeader
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.LeaseIface
public import Proof.go_etcd_io.etcd.client.v3.LeaseIfaceU

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 0 in
theorem lessor.keepAliveOnce.wp_proof
    (wp_retry : retryLeaseClient.LeaseKeepAlive.spec (GF := GF) (hG := hG))
    (wp_GetHeader : LeaseKeepAliveResponse.GetHeader.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    lessor.keepAliveOnce.spec (GF := GF) (hG := hG) := by
  intro l conn addr Up Spec Φr ctx cd id
  wp_start as ⟨Hlt, #Hrem, #Hreg, #Hup, #HΦr, #Hctxok, #Hce, #Hctx, #Heof⟩
  iunfold lessorRemoteAtC at Hrem
  icases Hrem with ⟨%rlc, %sl, #Hremote, #Hrlc, #Hconn, #Hcopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply context.wp_WithCancel_any ctx cd $$ [] as %sctx %γs %cancel ⟨#Hcancel, #Hsctx, #HsFrom⟩
  · iframe #
  (try wp_auto)
  iunfold context.cancelSpec at Hcancel
  ihave #Hctxok' := Hctxok
  iunfold ctxOk at Hctxok'
  icases Hctxok' with ⟨-, #HcO⟩
  ihave #HsctxO := metadata.outgoingCtxOkC_from ctx sctx $$ [$HsFrom $HcO]
  ihave #Hsok := ctxOk_of_isContext sctx _ $$ [$Hsctx $HsctxO]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave Hocap := ownSliceCap_empty (GF := GF) (V := GoInterface) sl Hcap Hlen.2
  ihave #Hok' := streamCallOptsOk_of vs $$ Hok
  wp_apply wp_retry rlc conn addr Up Spec sctx _ sl vs $$ [Hlt Hocap] as %st %err ⟨Hlt, Hres⟩
  · iframe #
    iframe
  (try wp_auto)
  icases Hres with (⟨%Herr, %γ, %Md, %Dn, %cd', #Hcs, HSt, HRt, #HMd⟩ | ⟨%Hst, #Herr⟩)
  · -- the stream is open
    subst Herr
    iunfold cliBidiStreamIs at Hcs
    icases Hcs with ⟨%ci, %Hci, #HSend, #HRecv, #HClose, -⟩
    subst Hci
    (try wp_auto)
    ihave #HS := HSend $$ %([] : List KaReqM) %«$a0_ptr» %(⟨id, 0, 0⟩ : KaReqM) %(levelTok 0)
    imod pbLeaseKeepAliveRequestU_send_intro (GF := GF) «$a0_ptr»
      { state' := zeroValDef, ID' := id, unknownFields' := slice.nil, sizeCache' := 0 }
      (⟨id, 0, 0⟩ : KaReqM) rfl rfl $$ «$a0» with Hsend
    wp_apply HS $$ [Hlt HSt Hsend] as %serr ⟨Hlt, -, Hsr⟩
    · isplitr
      · ipureintro; rfl
      isplitl [Hlt]
      · iexact Hlt
      iframe HSt
      isplitl [Hsend]
      · iexact Hsend
      isplitl []
      · iexact Hup
      ipureintro
      simp
      exact (by decide : wireSlack < grpcMsgMax)
    icases Hsr with (⟨%Hserr, HSt⟩ | ⟨#Hse, %L3, %HL3, HSt⟩)
    · -- sent: receive the reply
      subst Hserr
      (try wp_auto)
      ihave #HR := HRecv $$ %([] : List (w64 × w64)) %(levelTok 0)
      wp_apply HR $$ [HRt Hlt] as %resp %rerr ⟨Hlt, Hrr⟩
      · isplitr
        · ipureintro; rfl
        isplitl [Hlt]
        · iexact Hlt
        iframe
      icases Hrr with (⟨%Hrerr, %a, %md, %m, HMd0, -, Hm, HDn, -⟩ | Hbad)
      · subst Hrerr
        -- the reply names the request sent (`upAt` against the send token)
        ihave HSp := HMd $$ HMd0
        ihave #HΦ1 := HΦr $$ %a %md %γ %(Dn a md) HSp
        ihave ⟨%q, #Hq, HΦq⟩ := HΦ1 $$ %m HDn
        ihave ⟨HSt, %Hq0⟩ := cliSendTok_upAt (GF := GF) (Req := pbLeaseKeepAliveRequestU) γ _ 0 q $$ [$HSt $Hq]
        simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at Hq0
        subst Hq0
        imod pbLeaseKeepAliveResponse_recv_view (GF := GF) resp m $$ Hm with #Hm
        iunfold keepAliveRespMsg at Hm
        icases Hm with ⟨%Hnn, %h, #Hh, #Hid, #Httl⟩
        (try wp_auto)
        wp_apply wp_GetHeader resp h DFrac.discard $$ [] as -
        · iframe #; ipureintro; exact Hnn
        (try wp_auto)
        ihave %Hkn := typedPointsto_not_null _ _ _ $$ «$r0»
        iStructNamed «$r0»
        ipersist ResponseHeader
        ipersist ID
        ipersist TTL
        (try wp_auto)
        ihave #HC := HClose $$ %([] ++ [(⟨id, 0, 0⟩ : KaReqM)]) %(levelTok 0)
        wp_apply HC $$ [Hlt HSt] as %cerr ⟨Hlt, -, Hcr⟩
        · isplitr
          · ipureintro; rfl
          iframe
        icases Hcr with (%Hc0 | #Hce0)
        · subst Hc0
          (try wp_auto)
          wp_apply Hcancel $$ [] as -
          · itrivial
          (try wp_auto)
          iapply HΦ
          iframe Hlt
          ileft
          isplitr
          · ipureintro; exact ⟨rfl, Hkn⟩
          iexists m
          iframe HΦq
          unfold keepAliveRespAt
          iframe #
        · iunfold cliStreamErr at Hce0
          icases Hce0 with ⟨%Hcne, #Hcs, -⟩
          cases cerr with
          | nil => exact absurd rfl Hcne.1
          | ok ce =>
            (try wp_auto)
            ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hcs
            wp_apply wp_ContextError ctx cd (GoInterface.ok ce) mC $$ [] as %err' ⟨%Herr', #Hse', -⟩
            · iframe #; ipureintro; exact fun _ => Hcne.2
            (try wp_auto)
            wp_apply Hcancel $$ [] as -
            · itrivial
            (try wp_auto)
            iapply HΦ
            iframe Hlt
            iright
            iframe #
            ipureintro; exact Herr'.2 Hcne.1
      · -- `Recv` failed (`io.EOF` or a stream error)
        ihave ⟨%Hne, #Hse⟩ : iprop(⌜rerr ≠ GoInterface.nil ∧ clientErr rerr⌝ ∗
            go_etcd_io.etcd.cache.v3.statusErrOk rerr) $$ [Hbad]
        · icases Hbad with (⟨%Hresp, #Heofe, %Hne0, -, -⟩ | ⟨%Hresp, #Hse0⟩)
          · ihave #Heof' := Heof
            iunfold client.eofOk at Heof'
            ihave ⟨%Hce1, #Hse1⟩ := Heof' $$ %rerr Heofe
            iframe #
            ipureintro; exact Hce1
          · iunfold cliStreamErr at Hse0
            icases Hse0 with ⟨%Hne1, #Hss, -⟩
            iframe #
            ipureintro; exact Hne1
        cases rerr with
        | nil => exact absurd rfl Hne.1
        | ok rei =>
          (try wp_auto)
          ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
          wp_apply wp_ContextError ctx cd (GoInterface.ok rei) mC $$ [] as %err' ⟨%Herr', #Hse', -⟩
          · iframe #; ipureintro; exact fun _ => Hne.2
          have Hne' := Herr'.2 Hne.1
          cases err' with
          | nil => exact absurd rfl Hne'.1
          | ok e' =>
            (try wp_auto)
            ihave #HC := HClose $$ %([] ++ [(⟨id, 0, 0⟩ : KaReqM)]) %(levelTok 0)
            wp_apply HC $$ [Hlt HSt] as %cerr ⟨Hlt, -, Hcr⟩
            · isplitr
              · ipureintro; rfl
              iframe
            icases Hcr with (%Hc0 | #Hce0)
            · subst Hc0
              (try wp_auto)
              wp_apply Hcancel $$ [] as -
              · itrivial
              (try wp_auto)
              iapply HΦ
              iframe Hlt
              iright
              iframe #
              ipureintro; exact Hne'
            · iunfold cliStreamErr at Hce0
              icases Hce0 with ⟨%Hcne, -⟩
              cases cerr with
              | nil => exact absurd rfl Hcne.1
              | ok ce =>
                (try wp_auto)
                wp_apply Hcancel $$ [] as -
                · itrivial
                (try wp_auto)
                iapply HΦ
                iframe Hlt
                iright
                iframe #
                ipureintro; exact Hne'
    · -- `Send` failed
      iunfold cliStreamErr at Hse
      icases Hse with ⟨%Hne, #Hss, -⟩
      cases serr with
      | nil => exact absurd rfl Hne.1
      | ok sei =>
        (try wp_auto)
        ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hss
        wp_apply wp_ContextError ctx cd (GoInterface.ok sei) mC $$ [] as %err' ⟨%Herr', #Hse', -⟩
        · iframe #; ipureintro; exact fun _ => Hne.2
        have Hne' := Herr'.2 Hne.1
        cases err' with
        | nil => exact absurd rfl Hne'.1
        | ok e' =>
          (try wp_auto)
          ihave #HC := HClose $$ %L3 %(levelTok 0)
          wp_apply HC $$ [Hlt HSt] as %cerr ⟨Hlt, -, Hcr⟩
          · isplitr
            · ipureintro; rfl
            iframe
          icases Hcr with (%Hc0 | #Hce0)
          · subst Hc0
            (try wp_auto)
            wp_apply Hcancel $$ [] as -
            · itrivial
            (try wp_auto)
            iapply HΦ
            iframe Hlt
            iright
            iframe #
            ipureintro; exact Hne'
          · iunfold cliStreamErr at Hce0
            icases Hce0 with ⟨%Hcne, -⟩
            cases cerr with
            | nil => exact absurd rfl Hcne.1
            | ok ce =>
              (try wp_auto)
              wp_apply Hcancel $$ [] as -
              · itrivial
              (try wp_auto)
              iapply HΦ
              iframe Hlt
              iright
              iframe #
              ipureintro; exact Hne'
  · -- the stream did not open
    ihave #Herr' := Herr
    iunfold cliOpenErr at Herr'
    icases Herr' with ⟨%Hne, #Hse, -⟩
    subst Hst
    cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
      (try wp_auto)
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [] as %err' ⟨%Herr', #Hse', -⟩
      · iframe #; ipureintro; exact fun _ => Hne.2
      (try wp_auto)
      wp_apply Hcancel $$ [] as -
      · itrivial
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      iframe #
      ipureintro; exact Herr'.2 Hne.1

end proof

end EtcdGrove
end Perennial
