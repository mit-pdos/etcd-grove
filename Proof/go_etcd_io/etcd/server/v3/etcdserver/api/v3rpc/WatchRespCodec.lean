/-
**The watch stream's responses as protobuf's codec, on their wire part** (#81 K-a2, step S6 preparation,
decision (A), 2026-12-04; design `grpc/ka1/DESIGN.md` §2.2, §2.5; survey row 38, blockers C/G/H):
`pbWatchResponse` (`InvWatchStream.lean`, a `StreamMsg`, model `WatchRespM`: the wire's fields, the header
`HdrM`, the events `mvcc.EvM`, and the ghost `src`) restated over its instance
(`etcdserverpb/PbWatchResponse.lean`), with the bridge `StreamMsg.CodecAtW` at the wire projection
`watchRespWire` (`src := none`), read through `watchRespToW`. The model keeps `src` (decision (A)): it rides
in the stream's queue.

- `send` (`watchRespSendU`): the instance's **frozen** message (`roC`) at a content reading as the model's
  wire part, with the shape the old model has (`watchRespShape`: a header; every event a put or a delete,
  with a key-value) and no unknown fields at any level (`watchRespNoUf`, C2b). The producer's route: `watchRespSendU_of_lit` (a struct literal with a frozen or nil
  header and frozen events is owned, `watchRespOwnC_intro`, then frozen, `watchRespOwnC_freeze`, #37's).
- `recv`: the old model's view `watchRespRecv` (`InvWatchStream.lean`: the fields, the header and the events'
  slice with its spare capacity owned, the events read through `watchEvRd`), as the requests' `recv` is the
  server's view; the decoded object gives it (`watchRespDecC_recv`, `WatchIfaceU.lean`).
`own`, `tree` and `wireLen` (the default `grpcMsgMax`: no bound) stay the old model's; none reads `src`
(`WireOnly`). The encodings `watchRespEnc` are heap-free (`ok`: valid unknown fields, the UTF-8 reason the
codec's `marshals` asks, the shape).

*Old `send` ⊢ new `send`* is false (frozen; the old `watchRespMsg` holds the reply's own fields `↦□`, with no
protobuf runtime) and not needed: mvcc's events are protobuf's frozen ones (`mvcc.evIs_roC`, `watchEvToM_evCOf`),
so the send loop's producer law holds of the restated model (`pbWatchResponseU_send_intro`). The codec bridge
`pbWatchResponseU_codecAtW` is in `WatchIfaceU.lean`, beside the requests'.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatchStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- A `KeyValue`'s content as etcd's key-value. -/
def watchKvToM (k : EtcdPb.KvC) : EtcdKv :=
  ⟨k.key, k.createRevision, k.modRevision, k.version, k.value, k.lease⟩

/-- An `Event`'s content as mvcc's event (a delete if its type is `DELETE`; no key-value: the empty one). -/
def watchEvToM (e : EtcdPb.EventC) : mvcc.EvM :=
  { del := decide (e.type = W32 1), kv := (e.kv.map watchKvToM).getD ⟨[], 0, 0, 0, [], 0⟩,
    prevKv := e.prevKv.map watchKvToM }

/-- mvcc's key-values read back from their protobuf content. -/
theorem watchKvToM_kvCOf (kv : EtcdKv) : watchKvToM (mvcc.kvCOf kv) = kv := rfl

/-- **mvcc's events read back from their protobuf content** (D-W: a reply's events are `eventRoC` at
`mvcc.evCOf`). -/
theorem watchEvToM_evCOf (ev : mvcc.EvM) : watchEvToM (mvcc.evCOf ev) = ev := by
  rcases ev with ⟨del, kv, pk⟩
  cases del <;> cases pk <;> simp [watchEvToM, mvcc.evCOf, mvcc.evType, watchKvToM_kvCOf] <;> decide

/-- **mvcc's events have the old model's shape** (a key-value, a put or a delete). -/
theorem evCOf_shape (ev : mvcc.EvM) :
    (mvcc.evCOf ev).kv.isSome ∧ ((mvcc.evCOf ev).type = W32 0 ∨ (mvcc.evCOf ev).type = W32 1) := by
  unfold mvcc.evCOf mvcc.evType
  cases ev.del <;> simp

/-- **A `*pb.WatchResponse`'s wire part, read off its content** (no header: the zero one; no source). -/
def watchRespToW (c : EtcdPb.WatchRespC) : WatchRespM :=
  { hdr := (c.header.map watchHdrToM).getD ⟨0, 0, 0, 0, 0⟩, watchId := c.watchId, created := c.created,
    canceled := c.canceled, compactRev := c.compactRevision, cancelReason := c.cancelReason,
    fragment := c.fragment, evs := c.events.map watchEvToM, src := none }

/-- **The shape the old model has**: a header, and every event a put or a delete with a key-value. -/
def watchRespShape (c : EtcdPb.WatchRespC) : Prop :=
  c.header.isSome ∧ ∀ e ∈ c.events, e.kv.isSome ∧ (e.type = W32 0 ∨ e.type = W32 1)

/-- **An event with no unknown fields at its three levels** (itself, its key-value, its previous one). -/
def evNoUf (e : EtcdPb.EventC) : Prop :=
  e.uf = [] ∧ (∀ k, e.kv = some k → k.uf = []) ∧ (∀ k, e.prevKv = some k → k.uf = [])

/-- **A watch response with no unknown fields at any of its five levels** (itself, its header, each event,
each event's key-value and previous key-value; C2b, coordinator-E #81 7445198853): what the sender's message
claims (`watchRespSendU`), so that no unknown bytes of the sender override what the client decodes (F10 class).
`[]`, not merely `ufWire`, only because watch replies are built locally and never relayed; if a relaying path
(e.g. grpcproxy's watch) is ever served, this must become `ufWire`. -/
def watchRespNoUf (c : EtcdPb.WatchRespC) : Prop :=
  c.uf = [] ∧ (∀ h, c.header = some h → h.uf = []) ∧ ∀ e ∈ c.events, evNoUf e

/-- mvcc's events have no unknown fields. -/
theorem evCOf_noUf (ev : mvcc.EvM) : evNoUf (mvcc.evCOf ev) := by
  unfold evNoUf mvcc.evCOf mvcc.kvCOf
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk; simp only [Option.some.injEq] at hk; subst hk; rfl
  · intro k hk
    obtain ⟨k0, -, rfl⟩ := Option.map_eq_some_iff.1 hk
    rfl

/-- **The encodings of a watch response whose wire part is `w`** (heap-free): `watchRespEnc` of a content
reading as `w`, with valid unknown fields, a UTF-8 reason, the old model's shape. -/
def watchRespEnc : WatchRespM → List w8 → Prop :=
  wireEncRel watchRespToW
    (fun c => EtcdPb.watchRespUfValid c ∧ models_lab.pbcodec.utf8Valid c.cancelReason = true ∧
      watchRespShape c)
    EtcdPb.watchRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A sender's watch response holding `m`** (S6's restated `send`): the instance's frozen message, of the
old model's shape, reading as `m`'s wire part, with no unknown fields at any level (`watchRespNoUf`, C2b) and a valid UTF-8 reason, so that it marshals
(the server's reasons are fixed texts, `v3rpc.watchReasons`). -/
def watchRespSendU (l : Loc) (m : WatchRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchRespC, (EtcdPb.pbWatchRespC (GF := GF)).data.roC l c ∗
    ⌜watchRespToW c = watchRespWire m ∧ watchRespShape c ∧ watchRespNoUf c ∧
      models_lab.pbcodec.utf8Valid c.cancelReason = true⌝)

/-- **`pbWatchResponse` restated over the instance**: the sender's message `watchRespSendU`, the encodings of its
wire part. The receiver's stays the client's view `watchRespRecv` (`InvWatchStream.lean`), which the decoded
object gives (`watchRespDecC_recv`, `WatchIfaceU.lean`). -/
@[reducible] def pbWatchResponseU : StreamMsg GF :=
  { pbWatchResponse with enc := some (fun m => watchRespEnc (watchRespWire m)), send := watchRespSendU }

/-- `downLbW` is grpc's `downLb` at the model in use, `pbWatchResponseU` (`downLb` reads only the message type). -/
theorem downLbW_of_downLbU (γ : StreamNames) (L : List WatchRespM) :
    downLb (GF := GF) (Rep := pbWatchResponseU) γ L ⊢ downLbW γ L := .rfl

theorem pbWatchResponseU_send : (pbWatchResponseU (GF := GF)).send = watchRespSendU := rfl

theorem pbWatchRespO_ownC_eq :
    (EtcdPb.pbWatchRespO (GF := GF)).ownC = EtcdPb.watchRespOwnC := rfl

theorem watchRespTree_wire (m : WatchRespM) : watchRespTree (watchRespWire m) = watchRespTree m := rfl

open Iris.ProofMode in
/-- **The producer's route to the restated `send`**: a struct literal with a frozen (or nil) header and
frozen events is an owned message (the instance's intro law), frozen by the instance's freeze law. -/
theorem watchRespSendU_of_lit (l : Loc) (v : etcdserverpb.WatchResponse) (oh : Option EtcdPb.HdrC)
    (ps : List Loc) (es : List EtcdPb.EventC) (ds du : DFrac) (uf : List w8)
    (hu : ufWire EtcdPb.watchRespSchema uf) (m : WatchRespM)
    (hm : watchRespToW ⟨oh, v.WatchId', v.Created', v.Canceled', v.CompactRevision', v.CancelReason',
      v.Fragment', es, uf⟩ = watchRespWire m)
    (hs : watchRespShape ⟨oh, v.WatchId', v.Created', v.Canceled', v.CompactRevision', v.CancelReason',
      v.Fragment', es, uf⟩)
    (hnu : watchRespNoUf ⟨oh, v.WatchId', v.Created', v.Canceled', v.CompactRevision', v.CancelReason',
      v.Fragment', es, uf⟩) (hu8 : models_lab.pbcodec.utf8Valid v.CancelReason' = true) :
    l ↦ v ∗ EtcdPb.optHdr v.Header' oh ∗ v.Events' ↦*{ds} ps ∗
      ([∗list] p;e ∈ ps;es, EtcdPb.eventRoC p e) ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> watchRespSendU (GF := GF) l m := by
  have hfz := EtcdPb.watchRespOwnC_freeze (GF := GF) l ⟨oh, v.WatchId', v.Created', v.Canceled',
    v.CompactRevision', v.CancelReason', v.Fragment', es, uf⟩ ⊤
  rw [pbWatchRespO_ownC_eq, EtcdPb.pbWatchRespC_roC] at hfz
  iintro H
  ihave Ho := EtcdPb.watchRespOwnC_intro l v oh ps es ds du uf hu $$ H
  ihave Hr := hfz $$ Ho
  imod Hr with Hr
  imodintro
  unfold watchRespSendU
  rw [EtcdPb.pbWatchRespC_roC]
  iexists _
  iframe Hr
  ipureintro; exact ⟨hm, hs, hnu, hu8⟩

end defs

end v3rpc
end EtcdGrove
end Perennial
