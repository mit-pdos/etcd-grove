/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/watchClient__Watch.lean` (unit W-W).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.watchClient__Watch
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__NewStream
public import Proof.go_etcd_io.etcd.client.v3.EtcdNewStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec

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

theorem watchClient.Watch.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_NewStream : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericClientStream.Send.spec (GF := GF) (hG := hG))
    (wp_Recv : grpc.GenericClientStream.Recv.spec (GF := GF) (hG := hG))
    (wp_CloseSend : grpc.GenericClientStream.CloseSend.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericClientStream.Context.spec (GF := GF) (hG := hG))
    (hReq : streamReqOk (v3rpc.pbWatchRequestT (GF := GF))) (hRep : streamRepOk (v3rpc.pbWatchResponseT (GF := GF))) :
    watchClient.Watch.spec (GF := GF) (hG := hG) := by
  intro wc conn addrs ics Up Spec ctx cd om opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hstr, #Hdesc, #Hctx, #Hom, #Hopts, #Hok⟩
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
  iunfold v3rpc.watchDescOk at Hdesc
  icases Hdesc with ⟨%dsl, %sds, #Hdsl, #Hsds, %Hlen⟩
  iunfold v3rpc.watchStubAt at Hstub
  wp_auto
  ihave %Hdl := ownSlice_len dsl _ sds $$ Hsds
  obtain ⟨sd0, hsd0⟩ : ∃ sd0, sds[(0 : Int).toNat]? = some sd0 := by
    cases sds with
    | nil => simp at Hlen
    | cons x _ => exact ⟨x, rfl⟩
  have hcs : sd0.ClientStreams' = true := Hlen.2 sd0 hsd0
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
  have hNS := etcdNewStream_of wp_NewStream conn addrs ics go!"/etcdserverpb.Watch/Watch"
    v3rpc.pbWatchRequestT v3rpc.pbWatchResponseT hReq hRep
    Up Spec ctx cd om
  simp only [v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT] at hNS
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
    ipureintro; exact Or.inl hcs
  inext
  iintro %cs %err ⟨Hlt, Hres⟩
  wp_auto
  icases Hres with (⟨%Herr, %γ, %Dn, %cd', #Hcs, HSt, HRt, #HSpec⟩ | ⟨%Hcs, #Herr⟩)
  · subst Herr
    iapply wp_fupd
    wp_auto
    iStructNamed «$r0»
    ipersist ClientStream
    ihave #Hw := cliBidiStreamIs_of_raw (GF := GF) (Req := v3rpc.pbWatchRequestU)
      (Rep := v3rpc.pbWatchResponseU) etcdserverpb.WatchRequest etcdserverpb.WatchResponse
      wp_Send wp_Recv wp_CloseSend wp_Context «$r0_ptr» cs γ Up
      (fun a md => iprop(⌜a ∈ addrs⌝ ∗ clientAttemptMd conn om md)) Dn cd' clientRes $$ [ClientStream]
    · iframe #
      iintro !> %l Hl
      iexists _
      iexact Hl
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists γ, Dn, cd'
    iframe HSt HRt Hw HSpec
  · ihave #Herr' := Herr
    iunfold cliOpenErr at Herr'
    icases Herr' with ⟨%Hne, -, -⟩
    subst Hcs
    cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      iright
      iframe #
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
