/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/kVClient__RangeStream.lean` (#101 item 7).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__RangeStream
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__NewStream
public import Proof.go_etcd_io.etcd.client.v3.EtcdNewStream

@[expose] public section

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

theorem kVClient.RangeStream.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_NewStream : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericClientStream.Send.spec (GF := GF) (hG := hG))
    (wp_Recv : grpc.GenericClientStream.Recv.spec (GF := GF) (hG := hG))
    (wp_CloseSend : grpc.GenericClientStream.CloseSend.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericClientStream.Context.spec (GF := GF) (hG := hG))
    (hReq : streamReqOk (v3rpc.pbRangeRequestST (GF := GF))) (hRep : streamRepOk (v3rpc.pbRangeStreamResponseT (GF := GF))) :
    kVClient.RangeStream.spec (GF := GF) (hG := hG) := by
  intro kc conn addrs ics Up Spec ctx cd om inp m opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hstr, #Hdesc, #Hctx, #Hom, #Hopts, #Hok, %Hsc, Hinp, HUp, %Hwl⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, %Hsms⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, Hcocap, -⟩
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hok2 := callOptsOk_app [sm] vs $$ [Hs1 Hok]
  · iframe #
  have Hsc2 : scalarOpts ([sm] ++ vs) := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact Hsms v hv
    · exact Hsc v hv
  iunfold v3rpc.kvRangeStreamDescOk at Hdesc
  icases Hdesc with ⟨%dsl, %sds, #Hdsl, #Hsds, %Hlen⟩
  iunfold kvStubAt at Hstub
  wp_auto
  ihave %Hdl := ownSlice_len dsl _ sds $$ Hsds
  obtain ⟨sd0, hsd0⟩ : ∃ sd0, sds[(0 : Int).toNat]? = some sd0 := by
    cases sds with
    | nil => simp at Hlen
    | cons x _ => exact ⟨x, rfl⟩
  have hss : sd0.ServerStreams' = true := Hlen.2 sd0 hsd0
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z dsl.len := by
    constructor
    · word
    · have := Hdl.1; word
  simp only [hb, and_self, ↓reduceIte]
  ihave ⟨#Hd0, -⟩ := ownSlice_elem_acc (0 : Int) sd0 dsl _ sds (by omega) hsd0 $$ Hsds
  wp_auto
  ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  wp_bind (App (App (App (App (Val _) _) _) _) _)
  ihave #Hok3 := streamCallOptsOk_of ([sm] ++ vs) $$ Hok2
  have hNS := etcdNewStream_of wp_NewStream conn addrs ics go!"/etcdserverpb.KV/RangeStream"
    v3rpc.pbRangeRequestST v3rpc.pbRangeStreamResponseT hReq
    hRep Up Spec ctx cd om
  simp only [v3rpc.pbRangeRequestST, v3rpc.pbRangeStreamResponseT] at hNS
  iapply (hNS _ copts ([sm] ++ vs) (levelTok 0)) $$ [Hlt]
  · isplitr
    · iframe #
    isplitr
    · iframe #
    isplitr
    · ipureintro; rfl
    isplitl [Hlt]
    · iexact Hlt
    iframe #
    iexists _
    simp only [show sint.Z (W64 0) = 0 from rfl]
    iframe Hd0
    ipureintro; exact Or.inr ⟨hss, Hsc2⟩
  inext
  iintro %cs %err ⟨Hlt, Hres⟩
  wp_auto
  icases Hres with (⟨%Herr, %γ, %Dn, %cd', #Hcs, HSt, HRt, #HSpec⟩ | ⟨%Hcs, #Herr⟩)
  · subst Herr
    wp_auto
    iStructNamed «$r0»
    ipersist ClientStream
    have hRepT : (v3rpc.pbRangeStreamResponse (GF := GF)).ty = etcdserverpb.RangeStreamResponse.ty := rfl
    have hReqT : (v3rpc.pbRangeRequestS (GF := GF)).ty = etcdserverpb.RangeRequest.ty := rfl
    haveI : IntoValTyped (GF := GF) etcdserverpb.RangeStreamResponse
        (v3rpc.pbRangeStreamResponse (GF := GF)).ty := hRepT ▸ inferInstance
    haveI : TypeRepr (v3rpc.pbRangeStreamResponse (GF := GF)).ty etcdserverpb.RangeStreamResponse :=
      hRepT ▸ inferInstance
    haveI : TypeRepr (v3rpc.pbRangeRequestS (GF := GF)).ty etcdserverpb.RangeRequest :=
      hReqT ▸ inferInstance
    have hw := cliBidiStreamIs_of_raw (GF := GF) (Req := v3rpc.pbRangeRequestS)
      (Rep := v3rpc.pbRangeStreamResponse) etcdserverpb.RangeRequest etcdserverpb.RangeStreamResponse
      wp_Send wp_Recv wp_CloseSend wp_Context «$r0_ptr» cs γ Up
      (fun a md => iprop(⌜a ∈ addrs⌝ ∗ clientAttemptMd conn om md)) Dn cd' clientRes
    rw [hReqT, hRepT] at hw
    ihave #Hw := hw $$ [ClientStream]
    · iframe #
      iintro !> %l Hl
      unfold v3rpc.pbRangeStreamResponse
      iexists _
      iexact Hl
    -- the request, then the end of the up queue
    iunfold cliStreamIs at Hcs
    icases Hcs with ⟨%ci, %Hci, #HSend, -, #HClose, -⟩
    subst Hci
    try wp_auto
    have hty : msgAny (v3rpc.pbRangeRequestS (GF := GF)).ty inp =
        interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #inp := rfl
    rw [← hty]
    wp_bind (App (Val #(methods ci.ty go!"SendMsg" ci.v)) _)
    iapply HSend $$ %([] : List (v3rpc.pbRangeRequestS (GF := GF)).M) %inp %m %(levelTok 0) [HSt Hinp HUp Hlt]
    · isplitr
      · ipureintro; rfl
      iframe
      ipureintro; exact Hwl
    iintro !> %err1 ⟨Hlt, Hinp, Hres1⟩
    icases Hres1 with (⟨%He1, HSt⟩ | ⟨#Hce1, -⟩)
    · subst He1
      isimp only [List.nil_append] at HSt
      wp_auto
      icases cliSendTok_lb (Req := v3rpc.pbRangeRequestS) γ _ $$ HSt with ⟨HSt, #Hlb⟩
      wp_bind (App (Val #(methods ci.ty go!"CloseSend" ci.v)) _)
      iapply HClose $$ %([m] : List (v3rpc.pbRangeRequestS (GF := GF)).M) %(levelTok 0) [HSt Hlt]
      · isplitr
        · ipureintro; rfl
        iframe
      iintro !> %err2 ⟨Hlt, #Hcl, Hres2⟩
      icases Hres2 with (%He2 | #Hce2)
      · subst He2
        wp_auto
        iapply HΦ
        iframe Hlt Hinp
        ileft
        isplitr
        · ipureintro; rfl
        iexists γ, Dn, cd'
        iframe Hw HRt HSpec Hcl Hlb
      · ihave #Hce2' := Hce2
        iunfold cliStreamErr at Hce2'
        icases Hce2' with ⟨%Hne, -⟩
        cases err2 with
        | nil => exact absurd rfl Hne.1
        | ok ei =>
          wp_auto
          iapply HΦ
          iframe Hlt Hinp
          iright
          isplitr
          · ipureintro; rfl
          iapply cliOpenErr_of_cliStreamErr $$ Hce2
    · ihave #Hce1' := Hce1
      iunfold cliStreamErr at Hce1'
      icases Hce1' with ⟨%Hne, -⟩
      cases err1 with
      | nil => exact absurd rfl Hne.1
      | ok ei =>
        wp_auto
        iapply HΦ
        iframe Hlt Hinp
        iright
        isplitr
        · ipureintro; rfl
        iapply cliOpenErr_of_cliStreamErr $$ Hce1
  · ihave #Herr' := Herr
    iunfold cliOpenErr at Herr'
    icases Herr' with ⟨%Hne, -, -⟩
    subst Hcs
    cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt Hinp
      iright
      iframe #
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
