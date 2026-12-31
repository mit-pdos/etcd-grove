/-
**The interface of the watch service's grpc message models** (#81 switch step S-B for Watch, step A, helper
s9a of grpc lead 9, 2026-12-05; design `grpc/s9w/WATCH-SB.md` §2.2-§2.3; as the client's `KVIface.lean`):
the laws of the old request text `pbWatchRequest` (`InvWatchStream.lean`), stated over the views the model module owns (`watchReqLit`,
`watchReqRecv`, `watchRespFz`, `watchRespRd`, `watchEvRd`, `watchKvRd`):

- the request's producer laws (R1 `pbWatchRequest_send_intro`, R1p `pbWatchRequest_send_progress`), its
  reader law (R2 `pbWatchRequest_recv_view`, to the server's view `watchReqRecv`) and the bounds of the
  requests that need no premise.

The replies' laws, and the requests' over protobuf's instances, are `WatchIfaceU.lean`'s, about the models in use
(`pbWatchRequestU`, `pbWatchResponseU`).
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
