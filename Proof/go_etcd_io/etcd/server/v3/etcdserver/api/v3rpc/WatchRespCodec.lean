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
  with a key-value). The producer's route: `watchRespSendU_of_lit` (a struct literal with a frozen or nil
  header and frozen events is owned, `watchRespOwnC_intro`, then frozen, `watchRespOwnC_freeze`, #37's).
- `recv` (`watchRespRecvU`): the instance's **owned** message (the decoded object), with the shape.
`own`, `tree` and `wireLen` (the default `grpcMsgMax`: no bound) stay the old model's; none reads `src`
(`WireOnly`). The encodings `watchRespEnc` are heap-free (`ok`: valid unknown fields, the UTF-8 reason the
codec's `marshals` asks, the shape).

**What does not go through** (the compat lemmas; neither is stated):
- *old `send` ⊢ new `send`*: false (frozen; the old `watchRespMsg` has no protobuf runtime). The route
  `watchRespSendU_of_lit` needs each event as protobuf's frozen `Event` (`eventRoC`: its `Kv`/`PrevKv` as
  frozen `KeyValue`s, `pbMsg` holding the size cache), while the server's events are mvcc's (`mvcc.evIs`,
  `evRd`: the whole `Event` and `KeyValue` structs `↦□`, size cache included, shared with the store). So the
  send loop cannot produce `watchRespSendU` until mvcc's events are protobuf's frozen ones (`evIs` restated
  over `eventRoC`; `KeyValue` has no `PbOwned` instance yet): a change upstream of the watch, in mvcc's
  `InvWatchBatch`, not an instance law.
- *new `recv` ⊢ old `recv`* (`watchRespRecv`): false. The old model gives the client the header's fields
  **owned** (`hdrOwn`) and each event as `mvcc.evIs` (the whole struct `↦□`); the instance's decoded object
  holds the header frozen (`optHdr`, `hdrRoC`) and each event as `eventRoC` (fields `↦□`, the size cache and
  unknown fields in `pbMsg`). The top-level fields (owned) and the events' slice (`↦*□` after persisting) would
  follow. The header: Go's decoded header is the receiver's own allocation, so a `decC` with the header owned
  is an ask for #37; the events: the client's consumers would read events through `eventRoC` instead of
  `mvcc.evIs` (a change of the client's watch proofs, `WatchRun`/`dispatchEvent`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatchStream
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

/-- **A watch response's wire part**: the model without its ghost source. -/
def watchRespWire (m : WatchRespM) : WatchRespM := { m with src := none }

/-- A `KeyValue`'s content as etcd's key-value. -/
def watchKvToM (k : EtcdPb.KvC) : EtcdKv :=
  ⟨k.key, k.createRevision, k.modRevision, k.version, k.value, k.lease⟩

/-- An `Event`'s content as mvcc's event (a delete if its type is `DELETE`; no key-value: the empty one). -/
def watchEvToM (e : EtcdPb.EventC) : mvcc.EvM :=
  { del := decide (e.type = W32 1), kv := (e.kv.map watchKvToM).getD ⟨[], 0, 0, 0, [], 0⟩,
    prevKv := e.prevKv.map watchKvToM }

/-- A `ResponseHeader`'s content as the header model. -/
def watchHdrToM (h : EtcdPb.HdrC) : HdrM := ⟨h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId⟩

/-- **A `*pb.WatchResponse`'s wire part, read off its content** (no header: the zero one; no source). -/
def watchRespToW (c : EtcdPb.WatchRespC) : WatchRespM :=
  { hdr := (c.header.map watchHdrToM).getD ⟨0, 0, 0, 0, 0⟩, watchId := c.watchId, created := c.created,
    canceled := c.canceled, compactRev := c.compactRevision, cancelReason := c.cancelReason,
    fragment := c.fragment, evs := c.events.map watchEvToM, src := none }

/-- **The shape the old model has**: a header, and every event a put or a delete with a key-value. -/
def watchRespShape (c : EtcdPb.WatchRespC) : Prop :=
  c.header.isSome ∧ ∀ e ∈ c.events, e.kv.isSome ∧ (e.type = W32 0 ∨ e.type = W32 1)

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
old model's shape, reading as `m`'s wire part. -/
def watchRespSendU (l : Loc) (m : WatchRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchRespC, (EtcdPb.pbWatchRespC (GF := GF)).data.roC l c ∗
    ⌜watchRespToW c = watchRespWire m ∧ watchRespShape c⌝)

/-- **A received watch response holding `m`** (S6's restated `recv`): the instance's owned message (the
decoded object), of the old model's shape, reading as `m`'s wire part. -/
def watchRespRecvU (l : Loc) (m : WatchRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchRespC, (EtcdPb.pbWatchRespO (GF := GF)).ownC l c ∗
    ⌜watchRespToW c = watchRespWire m ∧ watchRespShape c⌝)

/-- **`pbWatchResponse` restated over the instance** (`watchRespSendU`, `watchRespRecvU`; `WatchRespM`
kept). -/
def pbWatchResponseU : StreamMsg GF :=
  { pbWatchResponse with send := watchRespSendU, recv := watchRespRecvU }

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
      v.Fragment', es, uf⟩) :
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
  ipureintro; exact ⟨hm, hs⟩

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
    obtain ⟨hw, hs⟩ := Hm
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
      · ipureintro; exact ⟨hw, hs⟩
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: the receiver's owned copy, at every model of its wire part
    intro l c _ huniq henc m hm
    obtain ⟨c', hc', ⟨hu', hu8, hs'⟩, he⟩ := henc
    have hcc : c' = c := huniq c' ((EtcdPb.pbWatchRespC_marshals c').2 hu8)
      ((EtcdPb.pbWatchRespC_ufValid c').2 hu') he.symm
    subst hcc
    change EtcdPb.watchRespDecC l c' ⊢ |={⊤}=> watchRespRecvU l m
    iintro H
    imod (EtcdPb.watchRespDecC_own l c' ⊤) $$ H with H
    imodintro
    unfold watchRespRecvU
    rw [pbWatchRespO_ownC_eq]
    iexists c'
    iframe H
    ipureintro
    exact ⟨hm.symm, hs'⟩
  · -- the model reads only its wire part
    intro m m' hm
    refine ⟨?_, rfl, fun l => ?_, fun l => ?_⟩
    · show watchRespTree m = watchRespTree m'
      rw [← watchRespTree_wire m, ← watchRespTree_wire m', hm]
    · show watchRespSendU l m ⊣⊢ watchRespSendU l m'
      unfold watchRespSendU; rw [hm]; exact .rfl
    · show watchRespRecvU l m ⊣⊢ watchRespRecvU l m'
      unfold watchRespRecvU; rw [hm]; exact .rfl

end defs

end v3rpc
end EtcdGrove
end Perennial
