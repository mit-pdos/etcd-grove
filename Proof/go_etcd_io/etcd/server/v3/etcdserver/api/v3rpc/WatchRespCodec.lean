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
- `recv` (`watchRespRecvU`): the decoded object split as the client takes it (`watchRespDecC_split`: the
  rest frozen, the header **owned**), with the shape (step D, 2026-12-05; it was the instance's `ownC`).
`own`, `tree` and `wireLen` (the default `grpcMsgMax`: no bound) stay the old model's; none reads `src`
(`WireOnly`). The encodings `watchRespEnc` are heap-free (`ok`: valid unknown fields, the UTF-8 reason the
codec's `marshals` asks, the shape).

**What does not go through** (the compat lemmas; neither is stated):
- *old `send` ⊢ new `send`*: false (frozen; the old `watchRespMsg` holds the reply's own fields `↦□`, with no
  protobuf runtime). Not needed: since D-W (2026-12-05) mvcc's events are protobuf's frozen ones (`mvcc.evIs`
  is `eventRoC` at `mvcc.evCOf`, `mvcc.evIs_roC`; `watchEvToM_evCOf`), so the send loop's producer law W1 holds
  of the restated model too (`WatchIfaceU.lean`'s `pbWatchResponseU_send_intro`, through
  `watchRespSendU_of_lit`).
- *new `recv` ⊢ old `recv`* (`watchRespRecv`): false for the events in general (the old model's events are
  `mvcc.evIs`, protobuf's frozen events with no unknown fields; the decoded ones are `eventRoC` with any valid
  unknown fields). Not needed: since Watch's S-B the client reads a
  received reply through the view `watchRespRd` (`WatchIface.lean`'s W5), which the restated `recv` gives
  (`WatchIfaceU.lean`), its header owned (`watchRespHdrOwn`) and its events through `eventRoC_fields`.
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
old model's shape, reading as `m`'s wire part, with no unknown fields at any level (`watchRespNoUf`, C2b). -/
def watchRespSendU (l : Loc) (m : WatchRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchRespC, (EtcdPb.pbWatchRespC (GF := GF)).data.roC l c ∗
    ⌜watchRespToW c = watchRespWire m ∧ watchRespShape c ∧ watchRespNoUf c⌝)

/-- **A received watch response holding `m`** (S6's restated `recv`; step D of Watch's S-B, 2026-12-05): the
decoded object split as the client takes it (the instance's `watchRespDecC_split`): its fields and events
frozen (`watchRespRest`), its header owned (`watchRespHdrOwn`: the receiver's own allocation, which the
client's users write, `Election.observe`), of the old model's shape, reading as `m`'s wire part. Until step D
it was the instance's `ownC` (the header frozen), from which the client's view `watchRespRd` (`hdrOwn`) does
not follow. -/
def watchRespRecvU (l : Loc) (m : WatchRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchRespC, EtcdPb.watchRespRest (GF := GF) l c ∗ EtcdPb.watchRespHdrOwn l c ∗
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
      v.Fragment', es, uf⟩)
    (hnu : watchRespNoUf ⟨oh, v.WatchId', v.Created', v.Canceled', v.CompactRevision', v.CancelReason',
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
  ipureintro; exact ⟨hm, hs, hnu⟩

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
    obtain ⟨hw, hs, hnu⟩ := Hm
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
      · ipureintro; exact ⟨hw, hs, hnu⟩
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: split, its header owned, at every model of its wire part
    intro l c _ huniq henc m hm
    obtain ⟨c', hc', ⟨hu', hu8, hs'⟩, he⟩ := henc
    have hcc : c' = c := huniq c' ((EtcdPb.pbWatchRespC_marshals c').2 hu8)
      ((EtcdPb.pbWatchRespC_ufValid c').2 hu') he.symm
    subst hcc
    change (EtcdPb.pbWatchRespC (GF := GF)).data.decC l c' ⊢ |={⊤}=> watchRespRecvU l m
    iintro H
    imod (EtcdPb.watchRespDecC_split l c' ⊤) $$ H with ⟨Hr, Hh⟩
    imodintro
    unfold watchRespRecvU
    iexists c'
    iframe Hr Hh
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
