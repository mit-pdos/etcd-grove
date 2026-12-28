/-
**The KV service's unary request models as protobuf's codec** (#81 K-a2, step S6, 2026-12-04; the template
`wrapperspb/StringValueCodec.lean`): `pbPutRequest`, `pbRangeRequest`, `pbDeleteRangeRequest`,
`pbCompactionRequest` (`InvKVConn.lean`) restated over their protobuf instances
(`etcdserverpb/Pb{Put,Range,DeleteRange,Compaction}Request.lean`), with the bridge `CodecAtE` of each.

- **Put, Range, DeleteRange** (model `OpFull`, read off the content by `txn.putOpOf`/`rangeOpOf`/
  `deleteOpOf`, as the old models' `putReqOp`/`rangeReqOp`/`deleteReqOp` read the struct):
  * `send`: an owned message (the instance's `ownC`, its bytes fields at any fraction: the survey's blocker
    A', the old `↦*□` is one), no unknown fields, and the request's `wireLen` below `grpcMsgMax`
    (`opWireLen o < grpcMsgMax`, which grpc's `Invoke` asks next to `send`: the old `send` and that premise
    give the new one, `*_send_sendU`).
  * `recv`: frozen (`∃ c, roC l c ∗ ⌜toM c = o ∧ opWireLen o < grpcMsgMax⌝`: the bound a fact of the content,
    carried by the wire's encodings), by the instance's freeze law (a hypothesis, `*FreezeLaw`, #37's).
  * **Put's new `recv` gives the old one** (`putReqRecvU_isU`, 2026-12-23: `txn.putRequestIs` keeps the hidden
    cells in protobuf's invariant, as the frozen message does; until then in one of its own). **Range's and
    DeleteRange's do not**, for a reason outside this file: their old `recv`s
    (`txn.rangeRequestIs`, `txn.deleteRangeRequestIs`) state that the decoded `RangeEnd` is `nil` or not empty
    (`esl = slice.nil ∨ e ≠ []`, what `txn.rangeEndOf` needs), which neither `roC` nor `ownC` (the decoded
    message) records. Everything else of the old predicates follows from the frozen cells (the bound
    `sint.Z ksl.len < 2 ^ 63 - 1` from `opWireLen o < grpcMsgMax` and `ownSlice_len`).
- **Compaction**: its old model gives the receiver the whole decoded message owned (`recvOwn`, the server hands
  it to the raft proposal) and `recv` `True`: `recv` stays `True`, `recvOwn` is the instance's `ownC`
  (no freeze law). Both compat lemmas hold.
- `enc` (heap-free): `wireEncRel toM (ufWire ∧ uf = [] ∧ bound)` of the instance's pure encoder; these types
  always marshal (bytes, not strings).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequest
public import Proof.google_golang_org.protobuf.proto.WireSize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestsIntro

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

theorem kvReqCodec_varint_le (v : w64) : varintSize (uint.nat v) ≤ 10 :=
  varintSize_le_of_lt128 9 _
    (Nat.lt_of_lt_of_le (by word : uint.nat v < 2 ^ 64) (by decide : (2 : Nat) ^ 64 ≤ 128 ^ (9 + 1)))

theorem kvReqCodec_varSize_le (v : w64) : EtcdPb.varSize v ≤ 11 := by
  have := kvReqCodec_varint_le v
  unfold EtcdPb.varSize; split <;> omega

theorem kvReqCodec_lenSize_le (bs : List w8) (h : bs.length < 2 ^ 64) : EtcdPb.lenSize bs ≤ bs.length + 11 := by
  have hv := varintSize_le_of_lt128 9 bs.length (Nat.lt_of_lt_of_le h (by decide))
  unfold EtcdPb.lenSize
  split <;> omega

/-! ## The models read off the contents, and the wire's encodings (heap-free) -/

/-- A `CompactionRequest` content's model. -/
def compactReqToM (c : CompactReqC) : CompactReqM := ⟨c.revision, c.physical⟩

/-- **The encodings of a put request** (heap-free). -/
def putReqEncU : OpFull → List w8 → Prop :=
  wireEncRel putReqToM
    (fun c => ufWire putReqSchema c.uf ∧ c.uf = [] ∧ opWireLen (putReqToM c) < grpcMsgMax) putReqEnc
/-- **The encodings of a range request** (heap-free). -/
def rangeReqEncU : OpFull → List w8 → Prop :=
  wireEncRel rangeReqToM
    (fun c => ufWire rangeReqSchema c.uf ∧ c.uf = [] ∧ opWireLen (rangeReqToM c) < grpcMsgMax) rangeReqEnc
/-- **The encodings of a delete-range request** (heap-free). -/
def delRangeReqEncU : OpFull → List w8 → Prop :=
  wireEncRel delRangeReqToM
    (fun c => ufWire delRangeReqSchema c.uf ∧ c.uf = [] ∧ opWireLen (delRangeReqToM c) < grpcMsgMax)
    delRangeReqEnc
/-- **The encodings of a compaction request** (heap-free). -/
def compactReqEncU : CompactReqM → List w8 → Prop :=
  wireEncRel compactReqToM (fun c => ufWire compactReqSchema c.uf ∧ c.uf = []) compactReqEnc

theorem opWireLen_putReqToM (c : PutReqC) :
    opWireLen (putReqToM c) = c.key.length + c.value.length + wireSlack := by
  simp [opWireLen, putReqToM, txn.putOpOf, OpFull.newOp, OpModel.zero]

theorem opWireLen_rangeReqToM (c : RangeReqC) :
    opWireLen (rangeReqToM c) = c.key.length + c.rangeEnd.length + wireSlack := by
  simp [opWireLen, rangeReqToM, txn.rangeOpOf, OpFull.newOp, OpModel.zero]

theorem opWireLen_delRangeReqToM (c : DelRangeReqC) :
    opWireLen (delRangeReqToM c) = c.key.length + c.rangeEnd.length + wireSlack := by
  simp [opWireLen, delRangeReqToM, txn.deleteOpOf, OpFull.newOp, OpModel.zero]

theorem putReqSize_le (c : PutReqC) (h : c.uf = []) (hw : opWireLen (putReqToM c) < grpcMsgMax) :
    putReqSize c ≤ opWireLen (putReqToM c) := by
  rw [opWireLen_putReqToM] at hw ⊢
  unfold grpcMsgMax at hw
  have h1 := kvReqCodec_lenSize_le c.key (by omega)
  have h2 := kvReqCodec_lenSize_le c.value (by omega)
  have h3 := kvReqCodec_varint_le c.lease
  unfold putReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]
  split <;> split <;> split <;> split <;> omega

theorem rangeReqSize_le (c : RangeReqC) (h : c.uf = []) (hw : opWireLen (rangeReqToM c) < grpcMsgMax) :
    rangeReqSize c ≤ opWireLen (rangeReqToM c) := by
  rw [opWireLen_rangeReqToM] at hw ⊢
  unfold grpcMsgMax at hw
  have h1 := kvReqCodec_lenSize_le c.key (by omega)
  have h2 := kvReqCodec_lenSize_le c.rangeEnd (by omega)
  have h3 := kvReqCodec_varSize_le c.limit
  have h4 := kvReqCodec_varSize_le c.revision
  have h5 := kvReqCodec_varSize_le (W64 (sint.Z c.sortOrder))
  have h6 := kvReqCodec_varSize_le (W64 (sint.Z c.sortTarget))
  have h7 := kvReqCodec_varSize_le c.minModRevision
  have h8 := kvReqCodec_varSize_le c.maxModRevision
  have h9 := kvReqCodec_varSize_le c.minCreateRevision
  have h10 := kvReqCodec_varSize_le c.maxCreateRevision
  have b1 := rangeReqBoolSize_le c.serializable
  have b2 := rangeReqBoolSize_le c.keysOnly
  have b3 := rangeReqBoolSize_le c.countOnly
  unfold rangeReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]
  omega

theorem delRangeReqSize_le (c : DelRangeReqC) (h : c.uf = [])
    (hw : opWireLen (delRangeReqToM c) < grpcMsgMax) : delRangeReqSize c ≤ opWireLen (delRangeReqToM c) := by
  rw [opWireLen_delRangeReqToM] at hw ⊢
  unfold grpcMsgMax at hw
  have h1 := kvReqCodec_lenSize_le c.key (by omega)
  have h2 := kvReqCodec_lenSize_le c.rangeEnd (by omega)
  unfold delRangeReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]
  split <;> omega

theorem compactReqSize_le (c : CompactReqC) (h : c.uf = []) : compactReqSize c ≤ 13 := by
  have h1 := kvReqCodec_varint_le c.revision
  unfold compactReqSize
  rw [h]; simp only [List.length_nil]
  split <;> split <;> omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbPutReqO_ownC_eq : (pbPutReqO (GF := GF)).ownC = putReqOwnC := rfl
theorem pbRangeReqO_ownC_eq : (pbRangeReqO (GF := GF)).ownC = rangeReqOwnC := rfl
theorem pbDelRangeReqO_ownC_eq : (pbDelRangeReqO (GF := GF)).ownC = delRangeReqOwnC := rfl
theorem pbCompactReqO_ownC_eq : (pbCompactReqO (GF := GF)).ownC = compactReqOwnC := rfl

theorem pbHeld_putReq_own (l : Loc) (c : PutReqC) :
    pbHeld (pbPutReqC (GF := GF)) pbPutReqO PbHold.own l c = putReqOwnC l c := rfl
theorem pbHeld_rangeReq_own (l : Loc) (c : RangeReqC) :
    pbHeld (pbRangeReqC (GF := GF)) pbRangeReqO PbHold.own l c = rangeReqOwnC l c := rfl
theorem pbHeld_delRangeReq_own (l : Loc) (c : DelRangeReqC) :
    pbHeld (pbDelRangeReqC (GF := GF)) pbDelRangeReqO PbHold.own l c = delRangeReqOwnC l c := rfl
theorem pbHeld_compactReq_own (l : Loc) (c : CompactReqC) :
    pbHeld (pbCompactReqC (GF := GF)) pbCompactReqO PbHold.own l c = compactReqOwnC l c := rfl

/-! ## `Put` -/

/-- **A sender's `*PutRequest` holding the put `o`** (restated): owned, no unknown fields, its encoding's
bound below grpc's. -/
def putReqSendU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : PutReqC, (pbPutReqO (GF := GF)).ownC l c ∗
    ⌜putReqToM c = o ∧ c.uf = [] ∧ opWireLen o < grpcMsgMax⌝)

/-- **A received `*PutRequest` holding the put `o`** (restated): frozen, no unknown fields, its
encoding (its size, and the model's bound on it) below grpc's: the sender's bound, carried by the wire's encodings. -/
def putReqRecvU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : PutReqC, (pbPutReqC (GF := GF)).data.roC l c ∗
    ⌜putReqToM c = o ∧ opWireLen o < grpcMsgMax ∧ c.uf = [] ∧ putReqSize c < grpcMsgMax⌝)

instance putReqRecvU_persistent (l : Loc) (o : OpFull) : Persistent (putReqRecvU (GF := GF) l o) := by
  unfold putReqRecvU; simp only [pbPutReqC_roC]; infer_instance

/-- **A received put gives the server's own request** (`txn.putRequestIsU`, `pbPutRequest`'s `recv`): both keep
the hidden cells in protobuf's invariant (2026-12-23; until then `txn.putRequestIs` had an invariant of its own). -/
theorem putReqRecvU_isU (l : Loc) (o : OpFull) :
    putReqRecvU (GF := GF) l o ⊢ txn.putRequestIsU l o := by
  unfold putReqRecvU
  simp only [pbPutReqC_roC]
  iintro ⟨%c, #H, %hc⟩
  obtain ⟨rfl, hb, -, -⟩ := hc
  have hk : (c.key.length : Int) < 2 ^ 63 - 1 := by
    simp only [opWireLen, grpcMsgMax, putReqToM, txn.putOpOf] at hb
    omega
  unfold txn.putRequestIsU putReqToM
  isplitl
  · iapply txn.putRequestIs_of_roC l c hk $$ H
  · unfold putReqRoC pbMsg
    icases H with ⟨-, -, ⟨-, #HU, -⟩, -⟩
    iexists c.uf
    unfold pbUfRo
    iexact HU

/-- **`pbPutRequest` restated over the instance.** -/
def pbPutRequestU : ProtoMsg GF :=
  { pbPutRequest with enc := some putReqEncU, send := putReqSendU, recv := putReqRecvU,
                      recv_persistent := fun l o => putReqRecvU_persistent l o }

theorem pbPutRequestU_send : (pbPutRequestU (GF := GF)).send = putReqSendU := rfl

/-- **`PutRequest`'s freeze law** (#37's, to come). -/
abbrev putReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : PutReqC), (pbPutReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbPutReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The old `send`, with the bound grpc's `Invoke` asks next to it, gives the restated one** (the bytes
fields' `↦*□` an instance of the owned message's any fraction). -/
theorem putReq_send_sendU (l : Loc) (o : OpFull) :
    (pbPutRequest (GF := GF)).send l o ∗ ⌜(pbPutRequest (GF := GF)).wireLen o < grpcMsgMax⌝ ⊢
      putReqSendU l o := by
  simp only [pbPutRequest]
  unfold putReqSendU
  simp only [pbPutReqO_ownC_eq]
  iintro ⟨⟨%req, %k, %v, Hl, Hk, Hv, %Hm⟩, %Hw⟩
  obtain ⟨rfl, hnil⟩ := Hm
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨k, v, req.Lease', req.PrevKv', req.IgnoreValue', req.IgnoreLease', []⟩ : PutReqC)
  isplitl [Hl Hk Hv Hu]
  · iapply (putReqOwnC_intro l req DFrac.discard DFrac.discard (DFrac.own 1) k v [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    isplitl [Hk]
    · iexact Hk
    isplitl [Hv]
    · iexact Hv
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl, Hw⟩

open Iris.ProofMode in
/-- **The put request model, restated, is protobuf's codec at `pbPutReqC`** (given the instance's freeze
law). -/
theorem pbPutRequestU_codecAt (hfz : putReqFreezeLaw (GF := GF)) :
    (pbPutRequestU (GF := GF)).CodecAtE putReqEncU pbPutReqC pbPutReqO putReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbPutReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbPutRequestU_send]
    unfold putReqSendU
    simp only [pbPutReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf, hw⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_putReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf, hw⟩, rfl⟩,
        fun _ => putReqSize_le c huf hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hw⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.PutRequest)) ⊢ putReqAny l
    unfold putReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ huniq henc
    obtain ⟨c', -, ⟨hu', huf, hw⟩, heq⟩ := henc
    obtain rfl : c' = c := huniq c' trivial ((pbPutReqC_ufValid c').2 hu') heq.symm
    have hsz : putReqSize c' < grpcMsgMax := Nat.lt_of_le_of_lt (putReqSize_le c' huf hw) hw
    have hfz' : putReqOwnC l c' ⊢ |={⊤}=> putReqRoC l c' := hfz l c'
    change putReqOwnC l c' ⊢ |={⊤}=> putReqRecvU l (putReqToM c') ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold putReqRecvU
      simp only [pbPutReqC_roC]
      iexists c'
      isplitl [Hr]
      · iexact Hr
      · ipureintro; exact ⟨rfl, hw, huf, hsz⟩
    · ipureintro; trivial

/-! ## `Range` -/

/-- **A sender's `*RangeRequest` holding the get `o`** (restated). -/
def rangeReqSendU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : RangeReqC, (pbRangeReqO (GF := GF)).ownC l c ∗
    ⌜rangeReqToM c = o ∧ c.uf = [] ∧ opWireLen o < grpcMsgMax⌝)

/-- **A received `*RangeRequest` holding the get `o`** (restated): frozen, no unknown fields, its encoding
below grpc's (as `delRangeReqRecvU`). -/
def rangeReqRecvU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : RangeReqC, (pbRangeReqC (GF := GF)).data.roC l c ∗ rangeReqBytesNil l c ∗
    ⌜rangeReqToM c = o ∧ opWireLen o < grpcMsgMax ∧ c.uf = [] ∧ rangeReqSize c < grpcMsgMax⌝)

instance rangeReqRecvU_persistent (l : Loc) (o : OpFull) : Persistent (rangeReqRecvU (GF := GF) l o) := by
  unfold rangeReqRecvU; simp only [pbRangeReqC_roC]; infer_instance

/-- **`pbRangeRequest` restated over the instance.** -/
def pbRangeRequestU : ProtoMsg GF :=
  { pbRangeRequest with enc := some rangeReqEncU, send := rangeReqSendU, recv := rangeReqRecvU,
                        recv_persistent := fun l o => rangeReqRecvU_persistent l o }

theorem pbRangeRequestU_send : (pbRangeRequestU (GF := GF)).send = rangeReqSendU := rfl

/-- **`RangeRequest`'s freeze law** (#37's, to come). -/
abbrev rangeReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : RangeReqC), (pbRangeReqC (GF := GF)).data.decC l c ⊢
    |={⊤}=> (pbRangeReqC (GF := GF)).data.roC l c ∗ rangeReqBytesNil l c

open Iris.ProofMode in
/-- **The old `send`, with the bound grpc's `Invoke` asks next to it, gives the restated one.** -/
theorem rangeReq_send_sendU (l : Loc) (o : OpFull) :
    (pbRangeRequest (GF := GF)).send l o ∗ ⌜(pbRangeRequest (GF := GF)).wireLen o < grpcMsgMax⌝ ⊢
      rangeReqSendU l o := by
  simp only [pbRangeRequest]
  unfold rangeReqSendU
  simp only [pbRangeReqO_ownC_eq]
  iintro ⟨⟨%req, %k, %e, Hl, Hk, He, %Hm⟩, %Hw⟩
  obtain ⟨rfl, hnil⟩ := Hm
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨k, e, req.Limit', req.Revision', req.SortOrder', req.SortTarget', req.Serializable',
    req.KeysOnly', req.CountOnly', req.MinModRevision', req.MaxModRevision', req.MinCreateRevision',
    req.MaxCreateRevision', []⟩ : RangeReqC)
  isplitl [Hl Hk He Hu]
  · iapply (rangeReqOwnC_intro l req DFrac.discard DFrac.discard (DFrac.own 1) k e [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    isplitl [Hk]
    · iexact Hk
    isplitl [He]
    · iexact He
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl, Hw⟩

open Iris.ProofMode in
/-- **The range request model, restated, is protobuf's codec at `pbRangeReqC`** (given the instance's
freeze law). -/
theorem pbRangeRequestU_codecAt (hfz : rangeReqFreezeLaw (GF := GF)) :
    (pbRangeRequestU (GF := GF)).CodecAtE rangeReqEncU pbRangeReqC pbRangeReqO rangeReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbRangeReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbRangeRequestU_send]
    unfold rangeReqSendU
    simp only [pbRangeReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf, hw⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_rangeReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf, hw⟩, rfl⟩,
        fun _ => rangeReqSize_le c huf hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hw⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.RangeRequest)) ⊢ rangeReqAny l
    unfold rangeReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ huniq henc
    obtain ⟨c', -, ⟨hu', huf, hw⟩, heq⟩ := henc
    obtain rfl : c' = c := huniq c' trivial ((pbRangeReqC_ufValid c').2 hu') heq.symm
    have hsz : rangeReqSize c' < grpcMsgMax := Nat.lt_of_le_of_lt (rangeReqSize_le c' huf hw) hw
    have hfz' : rangeReqDecC l c' ⊢ |={⊤}=> rangeReqRoC l c' ∗ rangeReqBytesNil l c' := hfz l c'
    change rangeReqDecC (GF := GF) l c' ⊢ |={⊤}=> rangeReqRecvU l (rangeReqToM c') ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with ⟨Hr, Hn⟩
    imodintro
    isplitl
    · unfold rangeReqRecvU
      simp only [pbRangeReqC_roC]
      iexists c'
      isplitl [Hr]
      · iexact Hr
      · iframe Hn
        ipureintro; exact ⟨rfl, hw, huf, hsz⟩
    · ipureintro; trivial

/-! ## `DeleteRange` -/

/-- **A sender's `*DeleteRangeRequest` holding the delete `o`** (restated). -/
def delRangeReqSendU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : DelRangeReqC, (pbDelRangeReqO (GF := GF)).ownC l c ∗
    ⌜delRangeReqToM c = o ∧ c.uf = [] ∧ opWireLen o < grpcMsgMax⌝)

/-- **A received `*DeleteRangeRequest` holding the delete `o`** (restated): frozen, no unknown fields, its
encoding below grpc's (as `putReqRecvU`). -/
def delRangeReqRecvU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : DelRangeReqC, (pbDelRangeReqC (GF := GF)).data.roC l c ∗ delRangeReqBytesNil l c ∗
    ⌜delRangeReqToM c = o ∧ opWireLen o < grpcMsgMax ∧ c.uf = [] ∧ delRangeReqSize c < grpcMsgMax⌝)

instance delRangeReqRecvU_persistent (l : Loc) (o : OpFull) :
    Persistent (delRangeReqRecvU (GF := GF) l o) := by
  unfold delRangeReqRecvU; simp only [pbDelRangeReqC_roC]; infer_instance

/-- **`pbDeleteRangeRequest` restated over the instance.** -/
def pbDeleteRangeRequestU : ProtoMsg GF :=
  { pbDeleteRangeRequest with enc := some delRangeReqEncU, send := delRangeReqSendU, recv := delRangeReqRecvU,
                              recv_persistent := fun l o => delRangeReqRecvU_persistent l o }

theorem pbDeleteRangeRequestU_send : (pbDeleteRangeRequestU (GF := GF)).send = delRangeReqSendU := rfl

/-- **`DeleteRangeRequest`'s freeze law** (#37's, to come). -/
abbrev delRangeReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : DelRangeReqC),
    (pbDelRangeReqC (GF := GF)).data.decC l c ⊢ |={⊤}=>
      (pbDelRangeReqC (GF := GF)).data.roC l c ∗ delRangeReqBytesNil l c

open Iris.ProofMode in
/-- **The old `send`, with the bound grpc's `Invoke` asks next to it, gives the restated one.** -/
theorem delRangeReq_send_sendU (l : Loc) (o : OpFull) :
    (pbDeleteRangeRequest (GF := GF)).send l o ∗ ⌜(pbDeleteRangeRequest (GF := GF)).wireLen o < grpcMsgMax⌝ ⊢
      delRangeReqSendU l o := by
  simp only [pbDeleteRangeRequest]
  unfold delRangeReqSendU
  simp only [pbDelRangeReqO_ownC_eq]
  iintro ⟨⟨%req, %k, %e, Hl, Hk, He, %Hm⟩, %Hw⟩
  obtain ⟨rfl, hnil⟩ := Hm
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨k, e, req.PrevKv', []⟩ : DelRangeReqC)
  isplitl [Hl Hk He Hu]
  · iapply (delRangeReqOwnC_intro l req DFrac.discard DFrac.discard (DFrac.own 1) k e [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    isplitl [Hk]
    · iexact Hk
    isplitl [He]
    · iexact He
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl, Hw⟩

open Iris.ProofMode in
/-- **The delete-range request model, restated, is protobuf's codec at `pbDelRangeReqC`** (given the
instance's freeze law). -/
theorem pbDeleteRangeRequestU_codecAt (hfz : delRangeReqFreezeLaw (GF := GF)) :
    (pbDeleteRangeRequestU (GF := GF)).CodecAtE delRangeReqEncU pbDelRangeReqC pbDelRangeReqO
      delRangeReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbDelRangeReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbDeleteRangeRequestU_send]
    unfold delRangeReqSendU
    simp only [pbDelRangeReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf, hw⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_delRangeReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf, hw⟩, rfl⟩,
        fun _ => delRangeReqSize_le c huf hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hw⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.DeleteRangeRequest)) ⊢ delRangeReqAny l
    unfold delRangeReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ huniq henc
    obtain ⟨c', -, ⟨hu', huf, hw⟩, heq⟩ := henc
    obtain rfl : c' = c := huniq c' trivial ((pbDelRangeReqC_ufValid c').2 hu') heq.symm
    have hsz : delRangeReqSize c' < grpcMsgMax := Nat.lt_of_le_of_lt (delRangeReqSize_le c' huf hw) hw
    have hfz' : delRangeReqDecC l c' ⊢ |={⊤}=> delRangeReqRoC l c' ∗ delRangeReqBytesNil l c' := hfz l c'
    change delRangeReqDecC (GF := GF) l c' ⊢ |={⊤}=> delRangeReqRecvU l (delRangeReqToM c') ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with ⟨Hr, Hn⟩
    imodintro
    isplitl
    · unfold delRangeReqRecvU
      simp only [pbDelRangeReqC_roC]
      iexists c'
      isplitl [Hr]
      · iexact Hr
      · iframe Hn
        ipureintro; exact ⟨rfl, hw, huf, hsz⟩
    · ipureintro; trivial

/-! ## `Compact` (owned `recvOwn`) -/

/-- **A sender's `*CompactionRequest` holding `o`** (restated): owned, no unknown fields. -/
def compactReqSendU (l : Loc) (o : CompactReqM) : IProp GF :=
  iprop(∃ c : CompactReqC, (pbCompactReqO (GF := GF)).ownC l c ∗ ⌜compactReqToM c = o ∧ c.uf = []⌝)

/-- **What the receiver owns of a received `*CompactionRequest` holding `o`** (restated): the whole
message, owned (the server hands it to the raft proposal), no unknown fields, its encoding below grpc's. -/
def compactReqRecvOwnU (l : Loc) (o : CompactReqM) : IProp GF :=
  iprop(∃ c : CompactReqC, (pbCompactReqO (GF := GF)).ownC l c ∗
    ⌜compactReqToM c = o ∧ c.uf = [] ∧ compactReqSize c < grpcMsgMax⌝)

/-- **`pbCompactionRequest` restated over the instance** (`recv` stays `True`). -/
def pbCompactionRequestU : ProtoMsg GF :=
  { pbCompactionRequest with enc := some compactReqEncU, send := compactReqSendU, recvOwn := compactReqRecvOwnU }

theorem pbCompactionRequestU_send : (pbCompactionRequestU (GF := GF)).send = compactReqSendU := rfl

open Iris.ProofMode in
/-- **The old `send` gives the restated one.** -/
theorem compactReq_send_sendU (l : Loc) (o : CompactReqM) :
    (pbCompactionRequest (GF := GF)).send l o ⊢ compactReqSendU l o := by
  simp only [pbCompactionRequest]
  unfold compactReqSendU
  simp only [pbCompactReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨rfl, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.Revision', v.Physical', []⟩ : CompactReqC)
  isplitl [Hl Hu]
  · iapply (compactReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `recvOwn` gives the old one** (`recv` is `True` in both). -/
theorem compactReq_recvOwnU_recvOwn (l : Loc) (o : CompactReqM) :
    compactReqRecvOwnU (GF := GF) l o ⊢ (pbCompactionRequest (GF := GF)).recvOwn l o := by
  simp only [pbCompactionRequest]
  unfold compactReqRecvOwnU
  simp only [pbCompactReqO_ownC_eq]
  unfold compactReqOwnC compactReqOwnAt compactReqOwnV
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨⟨%du, Hu⟩, %Hv⟩, -⟩, %Hm⟩
  obtain ⟨h1, h2, -⟩ := Hv
  obtain ⟨rfl, -, -⟩ := Hm
  iexists v
  isplitl [Hl]
  · iexact Hl
  isplitr
  · ipureintro; simp only [compactReqToM]; rw [h1, h2]
  iexists du, c.uf
  iexact Hu

open Iris.ProofMode in
/-- **The compaction request model, restated, is protobuf's codec at `pbCompactReqC`.** -/
theorem pbCompactionRequestU_codecAt :
    (pbCompactionRequestU (GF := GF)).CodecAtE compactReqEncU pbCompactReqC pbCompactReqO compactReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbCompactReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbCompactionRequestU_send]
    unfold compactReqSendU
    simp only [pbCompactReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_compactReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun _ => compactReqSize_le c huf⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.CompactionRequest)) ⊢ compactReqAny l
    unfold compactReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ huniq henc
    obtain ⟨c', -, ⟨hu', huf⟩, heq⟩ := henc
    obtain rfl : c' = c := huniq c' trivial ((pbCompactReqC_ufValid c').2 hu') heq.symm
    have hsz : compactReqSize c' < grpcMsgMax := Nat.lt_of_le_of_lt (compactReqSize_le c' huf) (by decide)
    change compactReqOwnC l c' ⊢ |={⊤}=> iprop(True) ∗ compactReqRecvOwnU l (compactReqToM c')
    iintro H
    imodintro
    isplitr
    · ipureintro; trivial
    · unfold compactReqRecvOwnU
      simp only [pbCompactReqO_ownC_eq]
      iexists c'
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hsz⟩

end defs

end EtcdGrove
end Perennial
