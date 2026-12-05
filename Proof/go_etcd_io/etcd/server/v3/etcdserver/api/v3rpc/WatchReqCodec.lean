/-
**The watch stream's requests as protobuf's codec, on their wire part** (#81 K-a2, step S6 preparation,
decision (A), 2026-12-04; design `grpc/ka1/DESIGN.md` §2.2, §2.5; survey row 37, blockers A/G/H):
`pbWatchRequest` (`InvWatchStream.lean`, a `StreamMsg`, model `WatchReqM`: the oneof, a create's
`CreateReqM` with the ghost `sr` and `bound`) restated over its instance (`etcdserverpb/PbWatchRequest.lean`:
the oneof `request_union` of `WatchCreateRequest`/`WatchCancelRequest`/`WatchProgressRequest`), with the bridge
`StreamMsg.CodecAtW` at the wire projection `watchReqWire` (a create's ghost fields reset to their defaults),
read through `watchReqToW`. The model keeps its ghost fields (decision (A)): they ride in the stream's queue.

- `send` (`watchReqSendU`): the instance's **owned** message (`ownC`: the outer struct owned, its member
  frozen), no unknown fields at either level, at a content whose reading is the model's wire part, and the
  bound `watchReqWireLen m < grpcMsgMax` (which the stream's `Send` asks next to `send`; as `TxnReqCodec.lean`).
  The size bound: `watchReqSize_le_wireLen`.
- `recv` (`watchReqRecvU`): the decoded object as the server reads it (`watchReqSrv`, by the instance's
  `watchReqDecC_elim`: a create member owned), with the same bound (the encodings' `ok`; the old
  `createReqOwn`'s key bound `< 2 ^ 63 - 1` follows from it). Step D (2026-12-05) restated it so; it was the
  instance's `ownC`.
`own`, `tree` and `wireLen` stay the old model's; none reads the ghost fields (`WireOnly`). No freeze law is
used (the sender's copy is owned, the receiver's is the decoded object as the server reads it).

**What does not go through** (the compat lemmas; neither is stated):
- *old `send` ⊢ new `send`*: false. The old `watchReqSend` holds every field `↦□` without protobuf's runtime
  (`pbMsg`: the member's size cache and unknown fields), so no `ownC` can be made of it. **The producer's
  route** (the client's `watchRequest.toPB` literals to `watchReqSendU`) needs laws the instance does not
  export: `watchReqOwnC_intro` (a `WatchRequest` literal whose `RequestUnion` is a wrapper holding a frozen
  member is an owned `WatchRequest`), and the freeze laws of the three members (`watchCreateReqOwnC ⊢
  watchCreateReqRoC`, likewise cancel and progress; their `OwnC_intro`s exist). Asks for #37.
- *new `recv` ⊢ old `recv`*: it does go through since step D (`WatchIfaceU.lean`'s
  `pbWatchRequestU_recv_view`): `watchReqRecvU` holds the decoded object as `watchReqSrv`, whose create
  member is owned (`watchCreateReqOwnC`), so the old `watchReqRecv`'s owned `Key`/`RangeEnd` follow. (Over the
  instance's `ownC`, the member frozen, as it was stated before, it did not.)
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatchStream
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- **A watch request's wire part**: the model with a create's ghost fields (`sr`, `bound`) at their
defaults. -/
def watchReqWire : WatchReqM → WatchReqM
  | .create c => .create { c with sr := false, bound := 0 }
  | m => m

/-- **A `*pb.WatchRequest`'s wire part, read off its content**: its oneof's member, as the old model reads
it (no member: `other`). -/
def watchReqToW (c : EtcdPb.WatchReqC) : WatchReqM :=
  match c.req with
  | none => .other
  | some (.create r) => .create
      { key := r.key, rangeEnd := r.rangeEnd, startRev := r.startRevision,
        progressNotify := r.progressNotify, filters := r.filters, prevKv := r.prevKv,
        watchId := r.watchId, fragment := r.fragment }
  | some (.cancel r) => .cancel r.watchId
  | some (.progress _) => .progress

theorem watchReqWire_toW (c : EtcdPb.WatchReqC) : watchReqWire (watchReqToW c) = watchReqToW c := by
  unfold watchReqToW
  rcases c with ⟨_ | (r | r | r), uf⟩ <;> rfl

/-- **No unknown fields at either level.** -/
def watchReqNoUf (c : EtcdPb.WatchReqC) : Prop := ∀ p ∈ EtcdPb.watchReqLevels c, p.2 = []

theorem watchReqNoUf_ufOk {c : EtcdPb.WatchReqC} (h : watchReqNoUf c) : EtcdPb.watchReqUfOk c := by
  intro p hp
  rw [h p hp]
  exact ufWire_nil _

/-- **The encodings of a watch request whose wire part is `w`** (heap-free): `watchReqEnc` of a content
reading as `w`, without unknown fields, within the request's bound. -/
def watchReqEnc : WatchReqM → List w8 → Prop :=
  wireEncRel watchReqToW (fun c => watchReqNoUf c ∧ watchReqWireLen (watchReqToW c) < grpcMsgMax)
    EtcdPb.watchReqEnc

/-! ### The size bound -/

theorem watchReq_lenSize_le (bs : List w8) (h : bs.length < 2 ^ 64) :
    EtcdPb.lenSize bs ≤ 11 + bs.length := by
  have := EtcdPb.rangeReq_varintSize_lt_two_pow_64 _ h
  unfold EtcdPb.lenSize; split <;> omega

theorem watchReq_varSize_le (x : w64) : EtcdPb.varSize x ≤ 11 := by
  have h : uint.nat x < 2 ^ 64 := by word
  have := EtcdPb.rangeReq_varintSize_lt_two_pow_64 _ h
  unfold EtcdPb.varSize; split <;> omega

theorem watchReq_msgLen_le (n : Nat) (h : n < 2 ^ 64) : EtcdPb.msgLen n ≤ 11 + n := by
  have := EtcdPb.rangeReq_varintSize_lt_two_pow_64 _ h
  unfold EtcdPb.msgLen; omega

theorem watchReq_wcrPack_length_le : ∀ fs : List w32, (EtcdPb.wcrPack fs).length ≤ 10 * fs.length
  | [] => by simp [EtcdPb.wcrPack]
  | e :: fs => by
    rw [EtcdPb.wcrPack_cons, List.length_append, List.length_cons]
    have := EtcdPb.wcrEnumEnc_length_le e
    have := watchReq_wcrPack_length_le fs
    omega

/-- **A watch request without unknown fields fits its model's `wireLen`** (when that is a bound). -/
theorem watchReqSize_le_wireLen (c : EtcdPb.WatchReqC) (hu : watchReqNoUf c)
    (hb : watchReqWireLen (watchReqToW c) < grpcMsgMax) :
    EtcdPb.watchReqSize c ≤ watchReqWireLen (watchReqToW c) := by
  have hu0 : c.uf = [] := hu (EtcdPb.watchReqSchema, c.uf) (by simp [EtcdPb.watchReqLevels])
  rcases c with ⟨_ | (r | r | r), uf⟩
  · simp only at hu0
    simp [EtcdPb.watchReqSize, EtcdPb.watchReqUSize, hu0, watchReqToW, watchReqWireLen, wireSlack]
  · have hr : r.uf = [] := hu (EtcdPb.watchCreateReqSchema, r.uf)
      (by simp [EtcdPb.watchReqLevels, EtcdPb.watchReqULevels])
    simp only at hu0
    simp only [watchReqToW, watchReqWireLen, grpcMsgMax] at hb ⊢
    have hp := watchReq_wcrPack_length_le r.filters
    have h1 := watchReq_lenSize_le r.key (by omega)
    have h2 := watchReq_lenSize_le r.rangeEnd (by omega)
    have h3 := watchReq_lenSize_le (EtcdPb.wcrPack r.filters) (by omega)
    have h4 := watchReq_varSize_le r.startRevision
    have h5 := watchReq_varSize_le r.watchId
    have b1 := EtcdPb.rangeReqBoolSize_le r.progressNotify
    have b2 := EtcdPb.rangeReqBoolSize_le r.prevKv
    have b3 := EtcdPb.rangeReqBoolSize_le r.fragment
    have hs : EtcdPb.watchCreateReqSize r ≤ 61 + r.key.length + r.rangeEnd.length + 10 * r.filters.length := by
      unfold EtcdPb.watchCreateReqSize; rw [hr]; simp only [List.length_nil]; omega
    have hm := watchReq_msgLen_le (EtcdPb.watchCreateReqSize r) (by omega)
    simp only [EtcdPb.watchReqSize, EtcdPb.watchReqUSize, hu0, List.length_nil, wireSlack]
    omega
  · have hr : r.uf = [] := hu (EtcdPb.watchCancelReqSchema, r.uf)
      (by simp [EtcdPb.watchReqLevels, EtcdPb.watchReqULevels])
    simp only at hu0
    have h1 : EtcdPb.watchCancelReqSize r ≤ 11 := by
      have hv := EtcdPb.rangeReq_varintSize_lt_two_pow_64 (uint.nat r.watchId) (by word)
      unfold EtcdPb.watchCancelReqSize; rw [hr]; simp only [List.length_nil]
      split <;> omega
    have hm := watchReq_msgLen_le (EtcdPb.watchCancelReqSize r) (by omega)
    simp only [watchReqToW, watchReqWireLen, EtcdPb.watchReqSize, EtcdPb.watchReqUSize, hu0,
      List.length_nil, wireSlack]
    omega
  · have hr : r.uf = [] := hu (EtcdPb.watchProgressReqSchema, r.uf)
      (by simp [EtcdPb.watchReqLevels, EtcdPb.watchReqULevels])
    simp only at hu0
    have hm := watchReq_msgLen_le (EtcdPb.watchProgressReqSize r) (by
      simp [EtcdPb.watchProgressReqSize, hr])
    have h0 : EtcdPb.watchProgressReqSize r = 0 := by simp [EtcdPb.watchProgressReqSize, hr]
    simp only [watchReqToW, watchReqWireLen, EtcdPb.watchReqSize, EtcdPb.watchReqUSize, hu0,
      List.length_nil, wireSlack]
    omega

/-- **A create request within its bound has a key shorter than `2 ^ 63 - 1` bytes** (the old
`createReqOwn`'s bound, which the server's view `watchReqRecv` holds; `WatchIfaceU.lean`'s R2). -/
theorem watchReqWireLen_create_key_lt (c : CreateReqM)
    (h : watchReqWireLen (watchReqWire (.create c)) < grpcMsgMax) : c.key.length < 2 ^ 63 - 1 := by
  simp only [watchReqWire, watchReqWireLen, grpcMsgMax] at h
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A sender's watch request holding `m`** (S6's restated `send`): the instance's owned message, without
unknown fields, reading as `m`'s wire part, within the request's bound. -/
def watchReqSendU (l : Loc) (m : WatchReqM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchReqC, (EtcdPb.pbWatchReqO (GF := GF)).ownC l c ∗
    ⌜watchReqToW c = watchReqWire m ∧ watchReqNoUf c ∧ watchReqWireLen (watchReqWire m) < grpcMsgMax⌝)

/-- **A received watch request holding `m`** (S6's restated `recv`; step D of Watch's S-B, 2026-12-05): the
instance's decoded object as the server reads it (`watchReqSrv`: the oneof read-only, a create member owned,
which the receive loop rewrites, `watch.go`'s `creq.Key = []byte{0}`; a cancel or progress member frozen),
reading as `m`'s wire part, within the request's bound. Until step D it was the instance's `ownC` (the member
frozen), from which the server's view `watchReqRecv` (a create's `Key`/`RangeEnd` owned) does not follow. -/
def watchReqRecvU (l : Loc) (m : WatchReqM) : IProp GF :=
  iprop(∃ c : EtcdPb.WatchReqC, EtcdPb.watchReqSrv (GF := GF) l c ∗
    ⌜watchReqToW c = watchReqWire m ∧ watchReqWireLen (watchReqWire m) < grpcMsgMax⌝)

/-- **`pbWatchRequest` restated over the instance** (`watchReqSendU`, `watchReqRecvU`; `WatchReqM` kept). -/
def pbWatchRequestU : StreamMsg GF :=
  { pbWatchRequest with send := watchReqSendU, recv := watchReqRecvU }

theorem pbWatchRequestU_send : (pbWatchRequestU (GF := GF)).send = watchReqSendU := rfl

theorem pbWatchReqO_ownC_eq :
    (EtcdPb.pbWatchReqO (GF := GF)).ownC = EtcdPb.watchReqOwnC := rfl

theorem pbHeld_watchReq_own (l : Loc) (c : EtcdPb.WatchReqC) :
    pbHeld (EtcdPb.pbWatchReqC (GF := GF)) EtcdPb.pbWatchReqO PbHold.own l c =
      EtcdPb.watchReqOwnC l c := rfl

theorem watchReqTree_wire (m : WatchReqM) : watchReqTree (watchReqWire m) = watchReqTree m := by
  cases m <;> rfl

theorem watchReqWireLen_wire (m : WatchReqM) : watchReqWireLen (watchReqWire m) = watchReqWireLen m := by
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
    change (EtcdPb.pbWatchReqC (GF := GF)).data.decC l c' ⊢ |={⊤}=> watchReqRecvU l m
    iintro H
    imod (EtcdPb.watchReqDecC_elim l c' ⊤) $$ H with H
    imodintro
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
    · show watchReqRecvU l m ⊣⊢ watchReqRecvU l m'
      unfold watchReqRecvU; rw [hm]; exact .rfl

end defs

end v3rpc
end EtcdGrove
end Perennial
