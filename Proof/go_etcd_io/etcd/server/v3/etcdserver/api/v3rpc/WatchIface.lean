/-
**The interface of the watch service's grpc message models** (#81 switch step S-B for Watch, step A, helper
s9a of grpc lead 9, 2026-12-05; design `grpc/s9w/WATCH-SB.md` §2.2-§2.3; as the client's `KVIface.lean`):
what the server's loops (`serverWatchStream.{recv,send}Loop`) and the client's (`watchRequest.toPB`,
`progressRequest.toPB`, `watchGRPCStream.{run,serveWatchClient}`) use of `pbWatchRequest` and
`pbWatchResponse` (`InvWatchStream.lean`), stated over the views the model module owns (`watchReqLit`,
`watchReqRecv`, `watchRespFz`, `watchRespRd`, `watchEvRd`, `watchKvRd`):

- the reply's producer laws (W1 `pbWatchResponse_send_intro`, W1c `pbWatchResponse_send_ctrl`): a literal,
  owned, its header frozen (`EtcdPb.hdrRoC`), its events mvcc's (`mvcc.evIs`), is the model's message; the
  literal is consumed, so no proof keeps its runtime cells (`state`, `sizeCache`, `unknownFields`) across
  `Send` (WATCH-SB §6, S1);
- W2 (persistence), W3 `pbWatchResponse_send_fz` (self-read), W4 `pbWatchResponse_send_wire` (the ghost `src`
  is not on the wire), W5 `pbWatchResponse_recv_view` (reader: the fields and events read-only, the header owned);
- the request's producer laws (R1 `pbWatchRequest_send_intro`, R1p `pbWatchRequest_send_progress`), its
  reader law (R2 `pbWatchRequest_recv_view`, to the server's view `watchReqRecv`) and the bounds of the
  requests that need no premise.

Proved here for the old texts (each unfolds the model it is about: the one place that does). Proved again for
the restated `pbWatch*U` in `WatchIfaceU.lean` (step D, and W1 since mvcc's events are protobuf's, D-W; #37's
E1-E8); at the switch those proofs replace these and no consumer changes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatchStream
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### Old-text helpers (not part of the interface: the header's through #37's E1 `hdrRoC_fields`; the
events' unfold mvcc's predicates, for the old models' proofs) -/

/-- A frozen header gives its five fields read-only (`hdrFull`). -/
theorem hdrRoC_hdrFull_old (h : Loc) (c : EtcdPb.HdrC) (hm : HdrM) (hh : watchHdrToM c = hm) :
    EtcdPb.hdrRoC (GF := GF) h c ⊢ hdrFull h hm := by
  subst hh
  iintro #H
  ihave ⟨%Hn, #Hf⟩ := EtcdPb.hdrRoC_fields h c $$ H
  iunfold EtcdPb.hdrFields at Hf
  icases Hf with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold hdrFull watchHdrToM
  iframe #
  ipureintro; exact Hn

/-- mvcc's fixed key-value, as a received one's fields. -/
theorem kvPtrFixed_watchKvRd_old (k : Loc) (kv : EtcdKv) :
    mvcc.kvPtrFixed (GF := GF) k kv ⊢ watchKvRd k kv := by
  iintro #H
  icases mvcc.kvPtrFixed_fields k kv $$ H with ⟨-, %ks, %vs, #H1, #Hks, #H2, #H3, #H4, #H5, #Hvs, #H6⟩
  unfold watchKvRd
  iexists ks, vs
  iframe #

/-- mvcc's event, as a received one's fields. -/
theorem evIs_watchEvRd_old (e : Loc) (ev : mvcc.EvM) :
    mvcc.evIs (GF := GF) e ev ⊢ watchEvRd e ev := by
  iintro #H
  icases mvcc.evIs_fields e ev $$ H with ⟨%k, %q, %Hn, #HT, #HK, #HP, #Hk, #Hq⟩
  ihave #Hk' := kvPtrFixed_watchKvRd_old k ev.kv $$ Hk
  unfold watchEvRd
  iexists k, q
  iframe #
  isplitr
  · ipureintro; exact Hn
  unfold watchPkRd
  iunfold mvcc.prevKvIs at Hq
  cases ev.prevKv with
  | none => iexact Hq
  | some pk => iapply kvPtrFixed_watchKvRd_old q pk $$ Hq

/-- **A fresh watch message's hidden cells into protobuf's invariant** (`pbMsg_alloc`, unknown fields
nil): what `send` holds of each level. -/
theorem watchMsg_pbMsg (T : Type) [PbGoType T] [PbLevelCells GF T] (r : Loc)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (us : GoSlice)
    (hu : us = slice.nil) :
    (r.[T, go!"state"] ↦ st ∗ r.[T, go!"sizeCache"] ↦ sc ∗ r.[T, go!"unknownFields"] ↦ us :
      IProp GF) ⊢ |={⊤}=> pbMsg T r [] := by
  subst hu
  iintro ⟨H1, H2, H3⟩
  ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
  · iapply ownSlice_nil
  iapply pbMsg_alloc T r st sc slice.nil [] ⊤ (ufWire_nil _)
  iframe H1 H2 H3 Hu

/-! ### The responses -/

/-- **(W1) Producer**: a reply literal, owned, its header frozen, its events mvcc's, is the model's
message (the literal consumed). -/
theorem pbWatchResponse_send_intro (l : Loc) (v : etcdserverpb.WatchResponse) (hc : EtcdPb.HdrC)
    (ps : List Loc) (ds : DFrac) (m : WatchRespM)
    (hu : v.unknownFields' = slice.nil) (hh : watchHdrToM hc = m.hdr) (hhu : hc.uf = [])
    (h1 : v.WatchId' = m.watchId) (h2 : v.Created' = m.created) (h3 : v.Canceled' = m.canceled)
    (h4 : v.CompactRevision' = m.compactRev) (h5 : v.CancelReason' = m.cancelReason)
    (h6 : v.Fragment' = m.fragment) (hlen : ps.length = m.evs.length) :
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ∗ v.Events' ↦*{ds} ps ∗
      ([∗list] x ∈ ps.zip m.evs, mvcc.evIs x.1 x.2) ⊢
      |={⊤}=> (pbWatchResponse (GF := GF)).send l m := by
  iintro ⟨Hl, #Hh, Hs, #Hevs⟩
  ihave %Hln := typedPointsto_not_null _ _ _ $$ Hl
  ipersist Hs
  iStructNamed Hl
  ipersist Header; ipersist WatchId; ipersist Created; ipersist Canceled; ipersist CompactRevision
  ipersist CancelReason; ipersist Fragment; ipersist Events
  imod watchMsg_pbMsg etcdserverpb.WatchResponse l _ _ _ hu $$ [state sizeCache unknownFields] with #Hpb
  · iframe
  imodintro
  unfold watchRespMsg
  isplitr
  · ipureintro; exact Hln
  iexists v.Header', v.Events', ps, hc
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  iframe #
  ipureintro; exact ⟨⟨hhu, hh⟩, hlen⟩

/-- **(W1c) A control reply** (no events): W1 with `Events = nil`. -/
theorem pbWatchResponse_send_ctrl (l : Loc) (v : etcdserverpb.WatchResponse) (hc : EtcdPb.HdrC)
    (m : WatchRespM) (hu : v.unknownFields' = slice.nil) (he : v.Events' = slice.nil) (hev : m.evs = [])
    (hh : watchHdrToM hc = m.hdr) (hhu : hc.uf = [])
    (h1 : v.WatchId' = m.watchId) (h2 : v.Created' = m.created) (h3 : v.Canceled' = m.canceled)
    (h4 : v.CompactRevision' = m.compactRev) (h5 : v.CancelReason' = m.cancelReason)
    (h6 : v.Fragment' = m.fragment) :
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ⊢ |={⊤}=> (pbWatchResponse (GF := GF)).send l m := by
  iintro ⟨Hl, #Hh⟩
  iapply (pbWatchResponse_send_intro l v hc [] DFrac.discard m hu hh hhu h1 h2 h3 h4 h5 h6
    (by rw [hev]; rfl))
  iframe Hl Hh
  rw [he, hev]
  isplitl
  · iapply ownSlice_nil
  simp only [List.zip_nil_left]
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- **(W2)** A sent reply is persistent. -/
instance pbWatchResponse_send_persistent (l : Loc) (m : WatchRespM) :
    Persistent ((pbWatchResponse (GF := GF)).send l m) :=
  watchRespMsg_persistent l m

/-- **(W3) Self-read**: what the send loop reads back of a reply it holds. -/
theorem pbWatchResponse_send_fz (l : Loc) (m : WatchRespM) :
    (pbWatchResponse (GF := GF)).send l m ⊢ watchRespFz l m := by
  simp only [pbWatchResponse]
  unfold watchRespMsg watchRespFz
  iintro ⟨%Hn, %h, %sl, %ps, %hc, #H0, -, -, -, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, %Hlen, -⟩
  isplitr
  · ipureintro; exact Hn
  iexists h, sl, ps
  iframe #
  ipureintro; exact Hlen

/-- **(W4) Wire congruence**: a sent reply is the message at any model with the same wire part (the ghost
`src` is not on the wire). -/
theorem pbWatchResponse_send_wire (l : Loc) (m m' : WatchRespM) (h : watchRespWire m = watchRespWire m') :
    (pbWatchResponse (GF := GF)).send l m ⊢ (pbWatchResponse (GF := GF)).send l m' := by
  have hw : ∀ m0 : WatchRespM, watchRespMsg (GF := GF) l m0 = watchRespMsg l (watchRespWire m0) :=
    fun _ => rfl
  simp only [pbWatchResponse]
  rw [hw m, h, ← hw m']

/-- **(W5) Reader**: a received reply, its fields and events read-only, its header owned. -/
theorem pbWatchResponse_recv_view (p : Loc) (m : WatchRespM) :
    (pbWatchResponse (GF := GF)).recv p m ⊢ |={⊤}=> watchRespRd p m := by
  simp only [pbWatchResponse]
  unfold watchRespRecv watchRespRd
  iintro ⟨%Hn, %h, %sl, %ps, H0, Hho, H1, H2, H3, H4, H5, H6, H7, #Hps, -, %Hlen, #Hevs⟩
  ipersist H0; ipersist H1; ipersist H2; ipersist H3; ipersist H4; ipersist H5; ipersist H6
  ipersist H7
  imodintro
  isplitr
  · ipureintro; exact Hn
  iexists h, sl, ps
  iframe Hho
  iframe #
  isplitr
  · ipureintro; exact Hlen
  iapply (BigSepL.bigSepL_mono (fun _ => evIs_watchEvRd_old _ _)) $$ Hevs

/-! ### The requests -/

/-- **(R1) Producer**: the client's owned literal, within the request's bound, is the model's message. -/
theorem pbWatchRequest_send_intro (l : Loc) (m : WatchReqM) (_hb : (pbWatchRequest (GF := GF)).wireLen m < grpcMsgMax) :
    watchReqLit l m ⊢ |={⊤}=> (pbWatchRequest (GF := GF)).send l m := by
  simp only [pbWatchRequest]
  unfold watchReqLit watchReqSend
  iintro ⟨%v, Hl, %Huf, Hm⟩
  ihave %Hln := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamed Hl
  ipersist RequestUnion
  imod watchMsg_pbMsg etcdserverpb.WatchRequest l _ _ _ Huf $$ [state sizeCache unknownFields] with #Huf0
  · iframe
  cases m with
  | create c =>
    icases Hm with ⟨%w, %q, %cv, %dk, %de, %df, %Hc, Hw, Hq, Hk, He, Hf⟩
    obtain ⟨hu, hcu, h1, h2, h3, h4, h5⟩ := Hc
    ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
    iStructNamed Hw
    iStructNamed Hq
    ipersist CreateRequest; ipersist Key; ipersist RangeEnd; ipersist StartRevision
    ipersist ProgressNotify; ipersist Filters; ipersist PrevKv; ipersist WatchId; ipersist Fragment
    imod watchMsg_pbMsg etcdserverpb.WatchCreateRequest q _ _ _ hcu $$ [state sizeCache unknownFields] with #Hpb
    · iframe
    ipersist Hk; ipersist He; ipersist Hf
    imodintro
    isplitr
    · ipureintro; exact Hln
    isplitr
    · iexact Huf0
    iexists v.RequestUnion'
    iframe RequestUnion
    iexists q
    isplitr
    · unfold oneofCreate
      iexists w
      iframe CreateRequest
      ipureintro; exact hu
    unfold createReqSend
    isplitr
    · ipureintro; exact Hqn
    isplitr
    · iexact Hpb
    iexists cv.Key', cv.RangeEnd', cv.Filters'
    rw [← h1, ← h2, ← h3, ← h4, ← h5]
    iframe #
  | cancel id =>
    icases Hm with ⟨%w, %q, %xv, %Hc, Hw, Hq⟩
    obtain ⟨hu, hcu, h1⟩ := Hc
    ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
    iStructNamed Hw
    iStructNamed Hq
    ipersist CancelRequest; ipersist WatchId
    imod watchMsg_pbMsg etcdserverpb.WatchCancelRequest q _ _ _ hcu $$ [state sizeCache unknownFields] with #Hpb
    · iframe
    imodintro
    isplitr
    · ipureintro; exact Hln
    isplitr
    · iexact Huf0
    iexists v.RequestUnion'
    iframe RequestUnion
    iexists q
    isplitr
    · ipureintro; exact Hqn
    isplitr
    · unfold oneofCancel
      iexists w
      iframe CancelRequest
      ipureintro; exact hu
    isplitr
    · iexact Hpb
    rw [← h1]
    iexact WatchId
  | progress =>
    icases Hm with ⟨%w, %q, %pv, %Hc, Hw, Hq⟩
    obtain ⟨hu, hcu⟩ := Hc
    ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
    iStructNamed Hw
    iStructNamed Hq
    ipersist ProgressRequest
    imod watchMsg_pbMsg etcdserverpb.WatchProgressRequest q _ _ _ hcu $$ [state sizeCache unknownFields] with #Hpb
    · iframe
    imodintro
    isplitr
    · ipureintro; exact Hln
    isplitr
    · iexact Huf0
    iexists v.RequestUnion'
    iframe RequestUnion
    iexists q
    isplitr
    · ipureintro; exact Hqn
    isplitr
    · unfold oneofProgress
      iexists w
      iframe ProgressRequest
      ipureintro; exact hu
    iexact Hpb
  | other =>
    icases Hm with %Hu
    imodintro
    isplitr
    · ipureintro; exact Hln
    isplitr
    · iexact Huf0
    iexists v.RequestUnion'
    iframe RequestUnion
    ipureintro; exact Hu

/-- **The bound of a cancel request** (`wireSlack`). -/
theorem pbWatchRequest_wireLen_cancel (id : w64) :
    (pbWatchRequest (GF := GF)).wireLen (.cancel id) = wireSlack := rfl

/-- **The bound of a progress request** (`wireSlack`). -/
theorem pbWatchRequest_wireLen_progress :
    (pbWatchRequest (GF := GF)).wireLen .progress = wireSlack := rfl

/-- **(R1p)** The progress request needs no bound. -/
theorem pbWatchRequest_send_progress (l : Loc) :
    watchReqLit l .progress ⊢ |={⊤}=> (pbWatchRequest (GF := GF)).send l .progress :=
  pbWatchRequest_send_intro l .progress (by rw [pbWatchRequest_wireLen_progress]; decide)

/-- **(R2) Reader**: a received request is the server's view `watchReqRecv`. -/
theorem pbWatchRequest_recv_view (l : Loc) (m : WatchReqM) :
    (pbWatchRequest (GF := GF)).recv l m ⊢ |={⊤}=> watchReqRecv l m := by
  simp only [pbWatchRequest]
  iintro H; imodintro; iexact H

end laws

end v3rpc
end EtcdGrove
end Perennial
