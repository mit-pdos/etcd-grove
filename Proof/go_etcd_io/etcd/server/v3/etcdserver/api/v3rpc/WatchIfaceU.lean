/-
**`WatchIface.lean`'s laws, proved for the watch models restated over protobuf's instances** (#81 switch
step S-B for Watch, step D, helper s9d of grpc lead 9, 2026-12-05; design `grpc/s9w/WATCH-SB.md` §2.2-§2.3,
§5 row D): the same statements over `pbWatchRequestU` (`WatchReqCodec.lean`) and `pbWatchResponseU`
(`WatchRespCodec.lean`), stated over the views the model module owns (`InvWatchStream.lean`). At the switch
these proofs replace `WatchIface.lean`'s (the `U` suffixes dropped) and no consumer changes. No proof here
unfolds an instance's frozen predicate (`roC`): it reads them through #37's laws (`hdrRoC_fields`,
`watchRespRoC_fields`, `eventRoC_fields`, `kvRoC_fields`, `watchReqSrv_*_elim`, `watchCreateReqOwnC_elim`,
`watchCancelReqRoC_fields`, `watchProgressReqRoC_nn`) and builds them by #37's intro and freeze laws.

What is here, and what is not yet:
- the requests: R1 `pbWatchRequestU_send_intro`, R1p, R2 `pbWatchRequestU_recv_view` (over the restated
  `watchReqRecvU`, the server's decode view `watchReqSrv`), all proved;
- the replies: W1 `pbWatchResponseU_send_intro` (events `mvcc.evIs`, protobuf's frozen events since stage D-W:
  `mvcc.evIs_roC`, `watchEvToM_evCOf`), through W1 over protobuf's frozen events
  (`pbWatchResponseU_send_introRoC`); W1c `pbWatchResponseU_send_ctrl`, W2, W3 `pbWatchResponseU_send_fz`, W4;
  all proved;
- W5 `pbWatchResponseU_recv_view`; the decoded reply is the client's owned view `watchRespRecv`
  (`watchRespDecC_recv`), its header by #37's E9 law `EtcdPb.hdrDecSt_fields` (`PbRespHeaderIntro.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseFields
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequestIntro
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEventIntro
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueIntro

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

theorem watchReqWire_cancel (id : w64) : watchReqWire (.cancel id) = .cancel id := rfl
theorem watchReqWire_progress : watchReqWire .progress = .progress := rfl
theorem watchReqWire_other : watchReqWire .other = .other := rfl

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### Readers of protobuf's frozen key-values and events (through #37's E3, E4) -/

/-- A frozen key-value, as a received one's fields. -/
theorem kvRoC_watchKvRd (k : Loc) (c : EtcdPb.KvC) :
    EtcdPb.kvRoC (GF := GF) k c ⊢ ⌜k ≠ null⌝ ∗ watchKvRd k (watchKvToM c) := by
  iintro #H
  ihave ⟨%Hn, %ks, %vs, #Hf, #Hk, #Hv⟩ := EtcdPb.kvRoC_fields k c $$ H
  iunfold EtcdPb.kvFields at Hf
  icases Hf with ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩
  isplitr
  · ipureintro; exact Hn
  unfold watchKvRd
  simp only [watchKvToM]
  iexists ks, vs
  iframe #

/-- A present frozen key-value (`optKv` at `some`), as a received one's fields. -/
theorem optKv_some_watchKvRd (k : Loc) (o : Option EtcdPb.KvC) (kc : EtcdPb.KvC) (h : o = some kc) :
    EtcdPb.optKv (GF := GF) k o ⊢ ⌜k ≠ null⌝ ∗ watchKvRd k (watchKvToM kc) := by
  subst h
  exact kvRoC_watchKvRd k kc

/-- A frozen key-value or nil, as a received previous key-value. -/
theorem optKv_watchPkRd (q : Loc) (o : Option EtcdPb.KvC) :
    EtcdPb.optKv (GF := GF) q o ⊢ watchPkRd q (o.map watchKvToM) := by
  cases o with
  | none => exact .rfl
  | some kc =>
    show EtcdPb.kvRoC (GF := GF) q kc ⊢ watchKvRd q (watchKvToM kc)
    iintro H
    ihave ⟨-, #H'⟩ := kvRoC_watchKvRd q kc $$ H
    iexact H'

/-- **A frozen event of the reply's shape** (a key-value, a put or a delete), as a received one's fields. -/
theorem eventRoC_watchEvRd (e : Loc) (c : EtcdPb.EventC) (hk : c.kv.isSome)
    (ht : c.type = W32 0 ∨ c.type = W32 1) :
    EtcdPb.eventRoC (GF := GF) e c ⊢ watchEvRd e (watchEvToM c) := by
  obtain ⟨kc, hkc⟩ := Option.isSome_iff_exists.1 hk
  have hty : mvcc.evType (watchEvToM c) = c.type := by
    unfold mvcc.evType watchEvToM
    rcases ht with h | h <;> simp [h]
  have hkv : (watchEvToM c).kv = watchKvToM kc := by simp [watchEvToM, hkc]
  have hpk : (watchEvToM c).prevKv = c.prevKv.map watchKvToM := rfl
  iintro #H
  ihave ⟨%Hn, %pk, %pp, #Ht, #Hk, #Hp, #Hok, #Hop⟩ := EtcdPb.eventRoC_fields e c $$ H
  ihave ⟨%Hkn, #Hkr⟩ := optKv_some_watchKvRd pk c.kv kc hkc $$ Hok
  ihave #Hpr := optKv_watchPkRd pp c.prevKv $$ Hop
  unfold watchEvRd
  iexists pk, pp
  rw [hty, hkv, hpk]
  iframe #
  ipureintro; exact ⟨Hn, Hkn⟩

/-- **The reply's frozen events, as received ones** (`watchEvRd`, zipped with their models). -/
theorem eventsRoC_watchEvRd : ∀ (ps : List Loc) (es : List EtcdPb.EventC),
    (∀ e ∈ es, e.kv.isSome ∧ (e.type = W32 0 ∨ e.type = W32 1)) →
    ([∗list] p;e ∈ ps;es, EtcdPb.eventRoC (GF := GF) p e) ⊢
      [∗list] x ∈ ps.zip (es.map watchEvToM), watchEvRd x.1 x.2
  | [], _, _ => by
    iintro -
    simp only [List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | _ :: _, [], _ => by
    iintro -
    simp only [List.map_nil, List.zip_nil_right]
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | p :: ps, e :: es, h => by
    have he := h e (by simp)
    have ht : ∀ e' ∈ es, e'.kv.isSome ∧ (e'.type = W32 0 ∨ e'.type = W32 1) :=
      fun e' hm => h e' (by simp [hm])
    refine (BigSepL2.bigSepL2_cons (PROP := IProp GF)).1.trans ?_
    refine (sep_mono (eventRoC_watchEvRd p e he.1 he.2) (eventsRoC_watchEvRd ps es ht)).trans ?_
    exact (BigSepL.bigSepL_cons (PROP := IProp GF)
      (Φ := fun _ (x : Loc × mvcc.EvM) => watchEvRd x.1 x.2) (x := (p, watchEvToM e))
      (xs := ps.zip (es.map watchEvToM))).2

/-! ### The responses -/

/-- **(W1, over protobuf's events) Producer**: a reply literal, owned, its header frozen, its events
protobuf's frozen ones of the reply's shape, is the model's message (the literal consumed: owned by the
instance's intro law, frozen by its freeze law, `watchRespSendU_of_lit`). W1 proper (`mvcc.evIs` events) is
`pbWatchResponseU_send_intro`, below. -/
theorem pbWatchResponseU_send_introRoC (l : Loc) (v : etcdserverpb.WatchResponse) (hc : EtcdPb.HdrC)
    (ps : List Loc) (es : List EtcdPb.EventC) (ds : DFrac) (m : WatchRespM)
    (hu : v.unknownFields' = slice.nil) (hh : watchHdrToM hc = m.hdr)
    (h1 : v.WatchId' = m.watchId) (h2 : v.Created' = m.created) (h3 : v.Canceled' = m.canceled)
    (h4 : v.CompactRevision' = m.compactRev) (h5 : v.CancelReason' = m.cancelReason)
    (h6 : v.Fragment' = m.fragment) (hev : es.map watchEvToM = m.evs)
    (hes : ∀ e ∈ es, e.kv.isSome ∧ (e.type = W32 0 ∨ e.type = W32 1)) (hhu : hc.uf = [])
    (hesu : ∀ e ∈ es, evNoUf e) (hu8 : models_lab.pbcodec.utf8Valid m.cancelReason = true) :
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ∗ v.Events' ↦*{ds} ps ∗
      ([∗list] p;e ∈ ps;es, EtcdPb.eventRoC p e) ⊢
      |={⊤}=> (pbWatchResponseU (GF := GF)).send l m := by
  have hm : watchRespToW ⟨some hc, v.WatchId', v.Created', v.Canceled', v.CompactRevision',
      v.CancelReason', v.Fragment', es, []⟩ = watchRespWire m := by
    rcases m with ⟨hdr, wi, cr, ca, cv, cn, fr, evs, src⟩
    simp only at hh h1 h2 h3 h4 h5 h6 hev
    subst hh h1 h2 h3 h4 h5 h6 hev
    rfl
  rw [pbWatchResponseU_send]
  iintro ⟨Hl, Hh, Hs, Hes⟩
  ihave Hu : v.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
  · rw [hu]; iapply ownSlice_nil
  iapply (watchRespSendU_of_lit l v (some hc) ps es ds (DFrac.own 1) [] (ufWire_nil _) m hm
    ⟨rfl, hes⟩ ⟨rfl, fun h e => by simp only [Option.some.injEq] at e; subst e; exact hhu, hesu⟩
    (by rw [h5]; exact hu8))
  rw [show EtcdPb.optHdr (GF := GF) v.Header' (some hc) = EtcdPb.hdrRoC v.Header' hc from rfl]
  iframe Hl Hs Hes Hu
  iexact Hh

/-- mvcc's events of a reply, as protobuf's frozen events at their contents (`mvcc.evIs_roC`). -/
theorem evIs_zip_eventRoC : ∀ (ps : List Loc) (evs : List mvcc.EvM), ps.length = evs.length →
    ([∗list] x ∈ ps.zip evs, mvcc.evIs (GF := GF) x.1 x.2) ⊢
      [∗list] p;e ∈ ps;(evs.map mvcc.evCOf), EtcdPb.eventRoC p e
  | [], [], _ => by
    simp only [List.map_nil]
    iintro -
    iapply BigSepL2.bigSepL2_nil.2
    iempintro
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, ev :: evs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.map_cons]
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)
      (Φ := fun _ (x : Loc × mvcc.EvM) => mvcc.evIs x.1 x.2) (x := (p, ev)) (xs := ps.zip evs)).1.trans ?_
    refine (sep_mono (mvcc.evIs_roC p ev).1 (evIs_zip_eventRoC ps evs h)).trans ?_
    exact (BigSepL2.bigSepL2_cons (PROP := IProp GF)
      (Φ := fun _ (p : Loc) (e : EtcdPb.EventC) => EtcdPb.eventRoC p e)).2

/-- **(W1) Producer**: a reply literal, owned, its header frozen, its events mvcc's (protobuf's frozen events
since D-W), is the restated model's message: `WatchIface.lean`'s `pbWatchResponse_send_intro`, at
`pbWatchResponseU` (by W1 over protobuf's events, at `m.evs.map mvcc.evCOf`). -/
theorem pbWatchResponseU_send_intro (l : Loc) (v : etcdserverpb.WatchResponse) (hc : EtcdPb.HdrC)
    (ps : List Loc) (ds : DFrac) (m : WatchRespM)
    (hu : v.unknownFields' = slice.nil) (hh : watchHdrToM hc = m.hdr) (hhu : hc.uf = [])
    (h1 : v.WatchId' = m.watchId) (h2 : v.Created' = m.created) (h3 : v.Canceled' = m.canceled)
    (h4 : v.CompactRevision' = m.compactRev) (h5 : v.CancelReason' = m.cancelReason)
    (h6 : v.Fragment' = m.fragment) (hlen : ps.length = m.evs.length)
    (hu8 : models_lab.pbcodec.utf8Valid m.cancelReason = true) :
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ∗ v.Events' ↦*{ds} ps ∗
      ([∗list] x ∈ ps.zip m.evs, mvcc.evIs x.1 x.2) ⊢
      |={⊤}=> (pbWatchResponseU (GF := GF)).send l m := by
  iintro ⟨Hl, Hh, Hs, Hevs⟩
  iapply (pbWatchResponseU_send_introRoC l v hc ps (m.evs.map mvcc.evCOf) ds m hu hh h1 h2 h3 h4 h5 h6
    (by simp only [List.map_map, Function.comp_def, watchEvToM_evCOf, List.map_id'])
    (by
      intro e he
      obtain ⟨ev, -, rfl⟩ := List.mem_map.1 he
      exact evCOf_shape ev) hhu
    (by
      intro e he
      obtain ⟨ev, -, rfl⟩ := List.mem_map.1 he
      exact evCOf_noUf ev) hu8)
  iframe Hl Hh Hs
  iapply (evIs_zip_eventRoC ps m.evs hlen)
  iexact Hevs

/-- **(W1c) A control reply** (no events). -/
theorem pbWatchResponseU_send_ctrl (l : Loc) (v : etcdserverpb.WatchResponse) (hc : EtcdPb.HdrC)
    (m : WatchRespM) (hu : v.unknownFields' = slice.nil) (he : v.Events' = slice.nil) (hev : m.evs = [])
    (hh : watchHdrToM hc = m.hdr) (hhu : hc.uf = [])
    (h1 : v.WatchId' = m.watchId) (h2 : v.Created' = m.created) (h3 : v.Canceled' = m.canceled)
    (h4 : v.CompactRevision' = m.compactRev) (h5 : v.CancelReason' = m.cancelReason)
    (h6 : v.Fragment' = m.fragment) (hu8 : models_lab.pbcodec.utf8Valid m.cancelReason = true) :
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ⊢ |={⊤}=> (pbWatchResponseU (GF := GF)).send l m := by
  iintro ⟨Hl, Hh⟩
  ihave Hs : v.Events' ↦*{DFrac.discard} ([] : List Loc) $$ []
  · rw [he]; iapply ownSlice_nil
  iapply (pbWatchResponseU_send_introRoC l v hc [] [] DFrac.discard m hu hh h1 h2 h3 h4 h5 h6
    (by rw [hev]; rfl) (by simp) hhu (by simp) hu8)
  iframe Hl Hh Hs
  iapply BigSepL2.bigSepL2_nil.2
  iempintro

/-- **(W2)** A sent reply is persistent. -/
instance pbWatchResponseU_send_persistent (l : Loc) (m : WatchRespM) :
    Persistent ((pbWatchResponseU (GF := GF)).send l m) := by
  rw [pbWatchResponseU_send]
  unfold watchRespSendU
  rw [EtcdPb.pbWatchRespC_roC]
  infer_instance

/-- **(W3) Self-read**: what the send loop reads back of a reply it holds (by #37's E2). -/
theorem pbWatchResponseU_send_fz (l : Loc) (m : WatchRespM) :
    (pbWatchResponseU (GF := GF)).send l m ⊢ watchRespFz l m := by
  rw [pbWatchResponseU_send]
  unfold watchRespSendU
  rw [EtcdPb.pbWatchRespC_roC]
  iintro ⟨%c, #Hc, %Hm⟩
  obtain ⟨hw, -⟩ := Hm
  have e := congrArg (fun w : WatchRespM => (w.watchId, w.created, w.canceled, w.compactRev,
    w.cancelReason, w.fragment, w.evs.length)) hw
  simp only [watchRespToW, watchRespWire, List.length_map, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  ihave ⟨%Hn, %ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, %Hlen, -, -⟩ :=
    EtcdPb.watchRespRoC_fields l c $$ Hc
  unfold watchRespFz
  isplitr
  · ipureintro; exact Hn
  iexists ph, ss, ps
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  iframe #
  ipureintro; omega

/-- **(W4) Wire congruence**: a sent reply is the message at any model with the same wire part. -/
theorem pbWatchResponseU_send_wire (l : Loc) (m m' : WatchRespM) (h : watchRespWire m = watchRespWire m') :
    (pbWatchResponseU (GF := GF)).send l m ⊢ (pbWatchResponseU (GF := GF)).send l m' := by
  rw [pbWatchResponseU_send]
  unfold watchRespSendU
  rw [h]

theorem optHdrDec_some (ph : Loc) (o : Option EtcdPb.HdrC) (h : EtcdPb.HdrC) (e : o = some h) :
    EtcdPb.optHdrDec (GF := GF) ph o ⊢ EtcdPb.hdrDecSt ph h := by
  subst e; exact .rfl

/-- **The decoded reply is the client's view of it** (`watchRespRecv`, at every model of its wire part): its
fields, its header and its `Events` slice with the spare capacity owned (the receiver's own allocations; the
client appends a reply's later fragments to the first one's events), its events frozen, read through #37's E3/E4
(`eventsRoC_watchEvRd`). -/
theorem watchRespDecC_recv (l : Loc) (c : EtcdPb.WatchRespC) (m : WatchRespM)
    (hw : watchRespToW c = watchRespWire m) (hs : watchRespShape c) :
    EtcdPb.watchRespDecC (GF := GF) l c ⊢ |={⊤}=> watchRespRecv l m := by
  obtain ⟨hhs, hes⟩ := hs
  obtain ⟨h, hch⟩ := Option.isSome_iff_exists.1 hhs
  have e := congrArg (fun w : WatchRespM => (w.hdr, w.watchId, w.created, w.canceled, w.compactRev,
    w.cancelReason, w.fragment, w.evs)) hw
  simp only [watchRespToW, watchRespWire, hch, Option.map_some, Option.getD_some, Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
  unfold EtcdPb.watchRespDecC watchRespRecv
  iintro ⟨%ph, %ss, %ps, %v, Hl, %Hv, Hd, ⟨Hps, Hcap⟩, #Hes, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', wi, cr, ca, cv, cn, fr, ss', us, sc'⟩
  simp only at Hv
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := Hv
  subst h0 h7
  iStructNamed Hl
  ihave Hd := optHdrDec_some _ c.header h hch $$ Hd
  ihave ⟨%Hhn, Hf⟩ := EtcdPb.hdrDecSt_fields _ h $$ Hd
  iunfold EtcdPb.hdrFields at Hf
  icases Hf with ⟨G1, G2, G3, G4, G5⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hes
  ihave #Hev := eventsRoC_watchEvRd ps c.events hes $$ Hes
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imodintro
  isplitr
  · ipureintro; exact Hl0
  iexists ph', ss', ps
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  iframe Header WatchId Created Canceled CompactRevision CancelReason Fragment Events Hcap
  iframe #
  isplitl [G1 G2 G3 G4 G5]
  · unfold hdrOwn
    simp only [watchHdrToM]
    iframe
    ipureintro; exact Hhn
  ipureintro; rw [List.length_map]; exact Hlen

/-- **(W5) Reader**: a received reply, its fields and events read-only, its header owned. -/
theorem pbWatchResponseU_recv_view (p : Loc) (m : WatchRespM) :
    (pbWatchResponseU (GF := GF)).recv p m ⊢ |={⊤}=> watchRespRd p m := by
  show watchRespRecv p m ⊢ _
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
  ipureintro; exact Hlen

/-! ### The requests -/

/-- **(R1) Producer**: the client's owned literal, within the request's bound, is the model's message
(the instance's owned message: each member owned by its intro law, frozen by its freeze law, wrapped by
`watchReqURo_*_intro`, then `watchReqOwnC_intro`). -/
theorem pbWatchRequestU_send_intro (l : Loc) (m : WatchReqM)
    (hb : (pbWatchRequestU (GF := GF)).wireLen m < grpcMsgMax) :
    watchReqLit l m ⊢ |={⊤}=> (pbWatchRequestU (GF := GF)).send l m := by
  have hb' : watchReqWireLen (watchReqWire m) < grpcMsgMax := by
    rw [watchReqWireLen_wire]; exact hb
  rw [pbWatchRequestU_send]
  unfold watchReqLit watchReqSendU
  iintro ⟨%v, Hl, %hu, Hm⟩
  ihave Hu : v.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
  · rw [hu]; iapply ownSlice_nil
  cases m with
  | create c =>
    icases Hm with ⟨%w, %q, %cv, %dk, %de, %df, %Hc, Hw, Hq, Hk, He, Hf⟩
    obtain ⟨hru, hcu, h1, h2, h3, h4, h5⟩ := Hc
    ihave Hcu : cv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
    · rw [hcu]; iapply ownSlice_nil
    ihave Ho := EtcdPb.watchCreateReqOwnC_intro q cv dk de df (DFrac.own 1) c.key c.rangeEnd c.filters []
      (ufWire_nil _) $$ [Hq Hk He Hf Hcu]
    · iframe
    have e1 : (EtcdPb.pbWatchCreateReqO (GF := GF)).ownC = EtcdPb.watchCreateReqOwnC := rfl
    have e2 : (EtcdPb.pbWatchCreateReqC (GF := GF)).data.roC = EtcdPb.watchCreateReqRoC := rfl
    have hfz := EtcdPb.watchCreateReqOwnC_freeze (GF := GF) q
      ⟨c.key, c.rangeEnd, cv.StartRevision', cv.ProgressNotify', c.filters, cv.PrevKv', cv.WatchId',
        cv.Fragment', []⟩ ⊤
    rw [e1, e2] at hfz
    imod hfz $$ Ho with Hr
    imod EtcdPb.watchReqURo_create_intro w { CreateRequest' := q } _ $$ [Hw Hr] with Hro
    · iframe Hw; iexact Hr
    rw [← hru]
    ihave Hown := EtcdPb.watchReqOwnC_intro l v
      ⟨some (.create ⟨c.key, c.rangeEnd, cv.StartRevision', cv.ProgressNotify', c.filters, cv.PrevKv',
        cv.WatchId', cv.Fragment', []⟩), []⟩ (DFrac.own 1) (ufWire_nil _) $$ [Hl Hro Hu]
    · iframe
    imodintro
    iexists _
    iframe Hown
    ipureintro
    refine ⟨?_, ?_, hb'⟩
    · simp only [watchReqToW, watchReqWire, h1, h2, h3, h4, h5]
    · simp [watchReqNoUf, EtcdPb.watchReqLevels, EtcdPb.watchReqULevels]
  | cancel id =>
    icases Hm with ⟨%w, %q, %xv, %Hc, Hw, Hq⟩
    obtain ⟨hru, hcu, h1⟩ := Hc
    ihave Hcu : xv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
    · rw [hcu]; iapply ownSlice_nil
    ihave Ho := EtcdPb.watchCancelReqOwnC_intro q xv (DFrac.own 1) [] (ufWire_nil _) $$ [Hq Hcu]
    · iframe
    have e1 : (EtcdPb.pbWatchCancelReqO (GF := GF)).ownC = EtcdPb.watchCancelReqOwnC := rfl
    have e2 : (EtcdPb.pbWatchCancelReqC (GF := GF)).data.roC = EtcdPb.watchCancelReqRoC := rfl
    have hfz := EtcdPb.watchCancelReqOwnC_freeze (GF := GF) q ⟨xv.WatchId', []⟩ ⊤
    rw [e1, e2] at hfz
    imod hfz $$ Ho with Hr
    imod EtcdPb.watchReqURo_cancel_intro w { CancelRequest' := q } _ $$ [Hw Hr] with Hro
    · iframe Hw; iexact Hr
    rw [← hru]
    ihave Hown := EtcdPb.watchReqOwnC_intro l v ⟨some (.cancel ⟨xv.WatchId', []⟩), []⟩ (DFrac.own 1)
      (ufWire_nil _) $$ [Hl Hro Hu]
    · iframe
    imodintro
    iexists _
    iframe Hown
    ipureintro
    refine ⟨?_, ?_, hb'⟩
    · simp only [watchReqToW, watchReqWire_cancel, h1]
    · simp [watchReqNoUf, EtcdPb.watchReqLevels, EtcdPb.watchReqULevels]
  | progress =>
    icases Hm with ⟨%w, %q, %pv, %Hc, Hw, Hq⟩
    obtain ⟨hru, hcu⟩ := Hc
    ihave Hcu : pv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
    · rw [hcu]; iapply ownSlice_nil
    ihave Ho := EtcdPb.watchProgressReqOwnC_intro q pv (DFrac.own 1) [] (ufWire_nil _) $$ [Hq Hcu]
    · iframe
    have e1 : (EtcdPb.pbWatchProgressReqO (GF := GF)).ownC = EtcdPb.watchProgressReqOwnC := rfl
    have e2 : (EtcdPb.pbWatchProgressReqC (GF := GF)).data.roC = EtcdPb.watchProgressReqRoC := rfl
    have hfz := EtcdPb.watchProgressReqOwnC_freeze (GF := GF) q ⟨[]⟩ ⊤
    rw [e1, e2] at hfz
    imod hfz $$ Ho with Hr
    imod EtcdPb.watchReqURo_progress_intro w { ProgressRequest' := q } _ $$ [Hw Hr] with Hro
    · iframe Hw; iexact Hr
    rw [← hru]
    ihave Hown := EtcdPb.watchReqOwnC_intro l v ⟨some (.progress ⟨[]⟩), []⟩ (DFrac.own 1)
      (ufWire_nil _) $$ [Hl Hro Hu]
    · iframe
    imodintro
    iexists _
    iframe Hown
    ipureintro
    refine ⟨?_, ?_, hb'⟩
    · rfl
    · simp [watchReqNoUf, EtcdPb.watchReqLevels, EtcdPb.watchReqULevels]
  | other =>
    icases Hm with %hru
    ihave Hro := EtcdPb.watchReqURo_none_intro (GF := GF)
    rw [← hru]
    ihave Hown := EtcdPb.watchReqOwnC_intro l v ⟨none, []⟩ (DFrac.own 1) (ufWire_nil _) $$ [Hl Hro Hu]
    · iframe Hl Hu
      iexact Hro
    imodintro
    iexists _
    iframe Hown
    ipureintro
    refine ⟨rfl, ?_, hb'⟩
    simp [watchReqNoUf, EtcdPb.watchReqLevels, EtcdPb.watchReqULevels]

/-- **The bound of a cancel request** (`wireSlack`). -/
theorem pbWatchRequestU_wireLen_cancel (id : w64) :
    (pbWatchRequestU (GF := GF)).wireLen (.cancel id) = wireSlack := rfl

/-- **The bound of a progress request** (`wireSlack`). -/
theorem pbWatchRequestU_wireLen_progress :
    (pbWatchRequestU (GF := GF)).wireLen .progress = wireSlack := rfl

/-- **(R1p)** The progress request needs no bound. -/
theorem pbWatchRequestU_send_progress (l : Loc) :
    watchReqLit l .progress ⊢ |={⊤}=> (pbWatchRequestU (GF := GF)).send l .progress :=
  pbWatchRequestU_send_intro l .progress (by rw [pbWatchRequestU_wireLen_progress]; decide)

/-- **(R2) Reader**: a decoded request is the server's view `watchReqRecv` (the restated `recv`, the
decoded object as `watchReqSrv`, read by #37's E5/E6: a create member owned). -/
theorem watchReqRecvU_view (l : Loc) (m : WatchReqM) :
    watchReqRecvU (GF := GF) l m ⊢ |={⊤}=> watchReqRecv l m := by
  unfold watchReqRecvU
  iintro ⟨%c, Hs, %Hc⟩
  obtain ⟨hw, hb⟩ := Hc
  rcases hreq : c.req with _ | (r | r | r)
  · -- no member
    have hm : m = .other := by
      cases m <;> simp_all [watchReqToW, watchReqWire, watchReqWire_cancel, watchReqWire_progress]
    subst hm
    ihave ⟨-, %iv, #HR, %hiv⟩ := EtcdPb.watchReqSrv_none_elim l c hreq $$ Hs
    imodintro
    unfold watchReqRecv
    iexists iv
    iframe HR
    ileft
    ipureintro; exact hiv
  · -- a create request: its member owned
    obtain ⟨c0, rfl, hk, he, hs, hp, hf, hv, hi, hg⟩ : ∃ c0 : CreateReqM, m = .create c0 ∧
        c0.key = r.key ∧ c0.rangeEnd = r.rangeEnd ∧ c0.startRev = r.startRevision ∧
        c0.progressNotify = r.progressNotify ∧ c0.filters = r.filters ∧ c0.prevKv = r.prevKv ∧
        c0.watchId = r.watchId ∧ c0.fragment = r.fragment := by
      cases m with
      | create c0 =>
        refine ⟨c0, rfl, ?_⟩
        simp only [watchReqToW, watchReqWire, hreq, WatchReqM.create.injEq, CreateReqM.mk.injEq] at hw
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := hw
        exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm⟩
      | _ => simp_all [watchReqToW, watchReqWire, watchReqWire_cancel, watchReqWire_progress,
          watchReqWire_other]
    have hkey : c0.key.length < 2 ^ 63 - 1 := watchReqWireLen_create_key_lt c0 hb
    ihave ⟨-, %iv, %w, %q, #HR, %Hiv, #HW, Ho⟩ := EtcdPb.watchReqSrv_create_elim l c r hreq $$ Hs
    ihave ⟨%v, %d1, %d2, %d3, %du, Hq, Hk, He, Hf, -, %Hv⟩ := EtcdPb.watchCreateReqOwnC_elim q r $$ Ho
    obtain ⟨v1, v2, v3, v4, v5, -⟩ := Hv
    ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
    imod ownSlice_persist _ _ _ $$ Hk with #Hk
    imod ownSlice_persist _ _ _ $$ He with #He
    imod ownSlice_persist _ _ _ $$ Hf with #Hf
    iStructNamed Hq
    ipersist StartRevision; ipersist ProgressNotify; ipersist Filters; ipersist PrevKv; ipersist WatchId
    ipersist Fragment
    imodintro
    unfold watchReqRecv
    iexists iv
    iframe HR
    iexists q
    isplitr
    · unfold oneofCreate
      iexists w
      iframe HW
      ipureintro; exact Hiv.1
    unfold createReqOwn
    isplitr
    · ipureintro; exact ⟨Hqn, hkey⟩
    iexists v.Key', v.RangeEnd', v.Filters'
    rw [hk, he, hf, hs, hp, hv, hi, hg, ← v1, ← v2, ← v3, ← v4, ← v5]
    iframe Key RangeEnd
    iframe #
  · -- a cancel request: its member frozen
    have hm : m = .cancel r.watchId := by
      cases m <;> simp_all [watchReqToW, watchReqWire, watchReqWire_cancel, watchReqWire_progress,
        watchReqWire_other]
    subst hm
    ihave ⟨-, %iv, %w, %q, #HR, %Hiv, #HW, #Ho⟩ := EtcdPb.watchReqSrv_cancel_elim l c r hreq $$ Hs
    ihave ⟨%Hqn, #Hid⟩ := EtcdPb.watchCancelReqRoC_fields q r $$ Ho
    imodintro
    unfold watchReqRecv
    iexists iv
    iframe HR
    iexists q
    isplitr
    · ipureintro; exact Hqn
    isplitr
    · unfold oneofCancel
      iexists w
      iframe HW
      ipureintro; exact Hiv.1
    iexact Hid
  · -- a progress request: its member frozen
    have hm : m = .progress := by
      cases m <;> simp_all [watchReqToW, watchReqWire, watchReqWire_cancel, watchReqWire_progress,
        watchReqWire_other]
    subst hm
    ihave ⟨-, %iv, %w, %q, #HR, %Hiv, #HW, #Ho⟩ := EtcdPb.watchReqSrv_progress_elim l c r hreq $$ Hs
    ihave %Hqn := EtcdPb.watchProgressReqRoC_nn q r $$ Ho
    imodintro
    unfold watchReqRecv
    iexists iv
    iframe HR
    iexists q
    isplitr
    · ipureintro; exact Hqn
    unfold oneofProgress
    iexists w
    iframe HW
    ipureintro; exact Hiv.1

/-- **(R2) Reader**: a received request is the server's view `watchReqRecv`. -/
theorem pbWatchRequestU_recv_view (l : Loc) (m : WatchReqM) :
    (pbWatchRequestU (GF := GF)).recv l m ⊢ |={⊤}=> watchReqRecv l m := by
  show watchReqRecv l m ⊢ _
  iintro H; imodintro; iexact H

/-- The server's view reads only the wire part. -/
theorem watchReqRecv_wire (l : Loc) (m : WatchReqM) :
    watchReqRecv (GF := GF) l (watchReqWire m) = watchReqRecv l m := by
  cases m <;> rfl

open Iris.ProofMode in
/-- **The restated watch request model is protobuf's codec at `pbWatchReqC` on its wire part** (no
hypothesis: the sender's and the receiver's copies are owned). -/
theorem pbWatchRequestU_codecAtW :
    (pbWatchRequestU (GF := GF)).CodecAtW watchReqWire watchReqEnc EtcdPb.pbWatchReqC
      EtcdPb.pbWatchReqO watchReqToW := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro w bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (EtcdPb.pbWatchReqC_ufValid c).2 (watchReqNoUf_ufOk hu), rfl⟩
  · -- the sender's message: owned, comes back
    intro l m
    rw [pbWatchRequestU_send]
    unfold watchReqSendU
    simp only [pbWatchReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨hw, hu, hb⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_watchReq_own]
    isplitr
    · ipureintro
      refine ⟨hw, fun _ => ⟨c, hw, ⟨hu, by rw [hw]; exact hb⟩, rfl⟩, fun _ => ?_⟩
      have hs := watchReqSize_le_wireLen c hu (by rw [hw]; exact hb)
      show EtcdPb.watchReqSize c ≤ watchReqWireLen m
      rw [← watchReqWireLen_wire m, ← hw]; exact hs
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      iframe H
      ipureintro; exact ⟨hw, hu, hb⟩
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: the server's view of it, at every model of its wire part
    intro l c _ huniq henc m hm
    obtain ⟨c', hc', ⟨hu', hb'⟩, he⟩ := henc
    have hcc : c' = c := huniq c' trivial
      ((EtcdPb.pbWatchReqC_ufValid c').2 (watchReqNoUf_ufOk hu')) he.symm
    subst hcc
    change (EtcdPb.pbWatchReqC (GF := GF)).data.decC l c' ⊢ |={⊤}=> watchReqRecv l m
    iintro H
    imod (EtcdPb.watchReqDecC_elim l c' ⊤) $$ H with H
    iapply (watchReqRecvU_view l m)
    unfold watchReqRecvU
    iexists c'
    iframe H
    ipureintro
    have hw : watchReqToW c' = watchReqWire m := hm.symm
    exact ⟨hw, by rw [← hw]; exact hb'⟩
  · -- the model reads only its wire part
    intro m m' hm
    refine ⟨?_, ?_, fun l => ?_, fun l => ?_⟩
    · show watchReqTree m = watchReqTree m'
      rw [← watchReqTree_wire m, ← watchReqTree_wire m', hm]
    · show watchReqWireLen m = watchReqWireLen m'
      rw [← watchReqWireLen_wire m, ← watchReqWireLen_wire m', hm]
    · show watchReqSendU l m ⊣⊢ watchReqSendU l m'
      unfold watchReqSendU; rw [hm]; exact .rfl
    · show watchReqRecv l m ⊣⊢ watchReqRecv l m'
      rw [← watchReqRecv_wire l m, ← watchReqRecv_wire l m', hm]; exact .rfl

open Iris.ProofMode in
/-- **The restated watch response model is protobuf's codec at `pbWatchRespC` on its wire part** (no
hypothesis: the sender's copy is frozen already, the receiver's is the decoded object). -/
theorem pbWatchResponseU_codecAtW :
    (pbWatchResponseU (GF := GF)).CodecAtW watchRespWire watchRespEnc EtcdPb.pbWatchRespC
      EtcdPb.pbWatchRespO watchRespToW := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro w bs ⟨c, rfl, ⟨hu, hm, -⟩, rfl⟩
    exact ⟨c, rfl, (EtcdPb.pbWatchRespC_marshals c).2 hm, (EtcdPb.pbWatchRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbWatchResponseU_send]
    unfold watchRespSendU
    rw [EtcdPb.pbWatchRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨hw, hs, hnu, hu8⟩ := Hm
    ihave %Hu := EtcdPb.watchRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, EtcdPb.pbWatchRespC_roC]
    isplitr
    · ipureintro
      exact ⟨hw, fun hmar => ⟨c, hw, ⟨Hu, (EtcdPb.pbWatchRespC_marshals c).1 hmar, hs⟩, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨hw, hs, hnu, hu8⟩
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: the client's view of it, at every model of its wire part
    intro l c _ huniq henc m hm
    obtain ⟨c', hc', ⟨hu', hu8, hs'⟩, he⟩ := henc
    have hcc : c' = c := huniq c' ((EtcdPb.pbWatchRespC_marshals c').2 hu8)
      ((EtcdPb.pbWatchRespC_ufValid c').2 hu') he.symm
    subst hcc
    change (EtcdPb.pbWatchRespC (GF := GF)).data.decC l c' ⊢ |={⊤}=> watchRespRecv l m
    exact watchRespDecC_recv l c' m hm.symm hs'
  · -- the model reads only its wire part
    intro m m' hm
    refine ⟨?_, rfl, fun l => ?_, fun l => ?_⟩
    · show watchRespTree m = watchRespTree m'
      rw [← watchRespTree_wire m, ← watchRespTree_wire m', hm]
    · show watchRespSendU l m ⊣⊢ watchRespSendU l m'
      unfold watchRespSendU; rw [hm]; exact .rfl
    · show watchRespRecv l m ⊣⊢ watchRespRecv l m'
      have hr : ∀ m0 : WatchRespM, watchRespRecv (GF := GF) l m0 = watchRespRecv l (watchRespWire m0) :=
        fun _ => rfl
      rw [hr m, hm, ← hr m']; exact .rfl

/-- **The server's watch responses marshal** (`SendMarshalsW`): each one's reason is valid UTF-8, its only string. -/
theorem pbWatchResponseU_sendMarshals :
    (pbWatchResponseU (GF := GF)).SendMarshalsW watchRespWire watchRespEnc EtcdPb.pbWatchRespC
      EtcdPb.pbWatchRespO watchRespToW := by
  intro l m
  rw [pbWatchResponseU_send]
  unfold watchRespSendU
  rw [EtcdPb.pbWatchRespC_roC]
  iintro ⟨%c, #Hc, %Hm⟩
  obtain ⟨hw, hs, hnu, hu8⟩ := Hm
  ihave %Hu := EtcdPb.watchRespRoC_valid l c $$ Hc
  iexists PbHold.frozen, c
  simp only [pbHeld, EtcdPb.pbWatchRespC_roC]
  isplitr
  · ipureintro
    exact ⟨hw, (EtcdPb.pbWatchRespC_marshals c).2 hu8, ⟨c, hw, ⟨Hu, hu8, hs⟩, rfl⟩,
      fun h => absurd h (Nat.lt_irrefl _)⟩
  isplitr
  · iexact Hc
  · iintro -
    iexists c
    isplitr
    · iexact Hc
    · ipureintro; exact ⟨hw, hs, hnu, hu8⟩

end laws

end v3rpc
end EtcdGrove
end Perennial
