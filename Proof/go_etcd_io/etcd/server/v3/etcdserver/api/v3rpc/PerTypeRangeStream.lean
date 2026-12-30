/-
**Per-type instances: the range stream's messages** (#101 item 7, stage 2b, 2026-12-21; invariant I-N):
the stream models of `/etcdserverpb.KV/RangeStream` (server-streaming: one request, many replies),
without registrations: both are proved to be protobuf's codec (`MsgCodecLinked.lean`).

- `pbRangeRequestS` (`StreamMsgT.ReqSat`, `wireLen_ok`): the unary `pbRangeRequest`'s Go type, model,
  store, `send` and `wireLen`, but the receiver's copy is `txn.rangeRequestAt l (DFrac.own 1) o`:
  `EtcdServer.rangeStream` rewrites `Key`, `Limit` and `Revision` between pages, so the receiver owns
  those three fields (the unary model freezes them all).
- `pbRangeStreamResponse` (`StreamMsgT.RepSat`): the model is the wire content
  (`EtcdPb.RangeStreamRespC`), every level's unknown fields included; its store (`rangeStreamRespTreeD`)
  is what protobuf-go's decoder leaves at every level, unknown fields included (the `*TreeD`s below:
  the `PbModelC` trees, `EtcdPb.rangeRespTree` and the others, leave them out). `send` and `recv` are
  the frozen message (`EtcdPb.rangeStreamRespRoC`) with its `RangeResponse` present (the server always
  sets it); the store gives `recv` by decoding into a `DecSt` and freezing it.
- The sender's route (`rangeStreamSend_of_lit`: the server's literal `&pb.RangeStreamResponse{RangeResponse:
  out}`, `out` an owned `RangeResponse` with frozen header and key-values) and the client's
  (`rangeStreamRecv_inner`: the received chunk's `RangeResponse`, frozen, for `proto.Merge`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.client.v3.PerTypeTxn
public import Proof.go_etcd_io.etcd.client.v3.ReqRecv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestAt
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponse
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

/-! ## The request -/

section req
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A `*pb.RangeRequest` on the range stream** (I-N): the unary `pbRangeRequest`'s type, model, store,
`send` and `wireLen`; the receiver's decoded copy has its `Key`, `Limit` and `Revision` owned
(`txn.rangeRequestAt` at `DFrac.own 1`), the fields `EtcdServer.rangeStream` rewrites between pages. -/
def pbRangeRequestS : StreamMsg GF where
  ty := etcdserverpb.RangeRequest.ty
  M := OpFull
  cnt := inferInstance
  tree := rangeReqTree
  enc := some rangeReqEncU
  send := (pbRangeRequestU (GF := GF)).send
  wireLen := opWireLen
  recv l o := txn.rangeRequestAt l (DFrac.own 1) o
  own l := iprop(∃ v : etcdserverpb.RangeRequest, l ↦ v)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **A decoded `RangeRequest` is the range stream's received request**: `Key`, `Limit` and `Revision` stay owned, the
rest is frozen. -/
theorem rangeReqDecC_rangeRequestAt (l : Loc) (c : RangeReqC) (hk : c.key.length < grpcMsgMax) :
    rangeReqDecC (GF := GF) l c ⊢ |={⊤}=> txn.rangeRequestAt l (DFrac.own 1) (rangeReqToM c) := by
  unfold rangeReqDecC rangeReqOwnV rangeReqNilV
  iintro ⟨%v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, -, %Hv⟩, %Hn⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1, s2, li, re, so, sto, se, ko, co, mi, ma, mic, mac, us, sc'⟩
  simp only at Hv Hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := Hv
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortOrder with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortTarget with #F6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Serializable with #F7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ KeysOnly with #F8
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CountOnly with #F9
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinModRevision with #F10
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxModRevision with #F11
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinCreateRevision with #F12
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxCreateRevision with #F13
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hr
  imodintro
  unfold txn.rangeRequestAt
  isplitr
  · ipureintro; exact Hl0
  iexists s1, s2, c.key, c.rangeEnd, c.revision, c.limit, c.sortOrder, c.sortTarget, c.serializable,
    c.keysOnly, c.countOnly, c.minModRevision, c.maxModRevision, c.minCreateRevision, c.maxCreateRevision
  iframe Key Hk F2 Hr Limit Revision F5 F6 F7 F8 F9 F10 F11 F12 F13
  ipureintro
  refine ⟨?_, reqRecv_keyLen Hkl hk, reqRecv_nil_or Hn.2⟩
  rw [txn.rangeEndOf_ok _ _ Hel.1 (reqRecv_nil_or Hn.2)]; rfl

open Iris.ProofMode EtcdPb in
/-- **The range stream's request model is protobuf's codec at `pbRangeReqC`** (the unary model's bridge for the
sender's side, `rangeReqDecC_rangeRequestAt` for the receiver's). -/
theorem pbRangeRequestS_codecAt (hfz : rangeReqFreezeLaw (GF := GF)) :
    (pbRangeRequestS (GF := GF)).CodecAtE rangeReqEncU pbRangeReqC pbRangeReqO rangeReqToM := by
  have h := pbRangeRequestU_codecAt hfz
  refine ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.2.1, ?_⟩
  intro l c _ _ henc
  obtain ⟨c', hc', ⟨-, -, hw⟩, -⟩ := henc
  have hk : c.key.length < grpcMsgMax := by
    have hw' : opWireLen (rangeReqToM c) < grpcMsgMax := by
      rw [← hc']; exact hw
    have e := opWireLen_rangeReqToM c
    omega
  exact rangeReqDecC_rangeRequestAt l c hk

/-- **`pbRangeRequestS` with its store** (I-N). -/
def pbRangeRequestST : StreamMsgT GF :=
  { pbRangeRequestS with }

theorem pbRangeRequestST_wireLen_ok : ∃ m, (pbRangeRequestST (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨rangeReqOp (zero_val _) [] [], by
    simp [pbRangeRequestST, pbRangeRequestS, opWireLen, wireSlack, grpcMsgMax, rangeReqOp,
      txn.rangeOpOf, OpFull.newOp]⟩

/-- **`pbRangeRequestST`'s request model is satisfiable** (as `pbRangeRequestT_reqSat`, the three rewritten
fields left owned). -/
theorem pbRangeRequestST_reqSat : (pbRangeRequestST (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.RangeRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.RangeRequest etcdserverpb.RangeRequest.ty),
      fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show rangeReqSendU (GF := GF) null m ⊢ False
    unfold rangeReqSendU
    simp only [pbRangeReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := EtcdPb.rangeReqOwnC_any null c $$ Hc
    unfold EtcdPb.rangeReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l o
  change OpFull at o
  simp only [pbRangeRequestST, pbRangeRequestS, pbRangeRequestU]
  iintro ⟨Hs, %Hw, ⟨%x0, Hl⟩⟩
  ihave %Hm : ⌜∃ c, rangeReqToM c = o⌝ $$ [Hs]
  · unfold rangeReqSendU
    icases Hs with ⟨%c, -, %h⟩
    ipureintro; exact ⟨c, h.1⟩
  have hg : GetOk o := by
    obtain ⟨c, rfl⟩ := Hm
    exact ⟨c.key, c.rangeEnd, c.revision, c.limit, c.sortOrder, c.sortTarget, c.serializable,
      c.keysOnly, c.countOnly, c.minModRevision, c.maxModRevision, c.minCreateRevision, c.maxCreateRevision, rfl⟩
  have hk : o.key.length < 2 ^ 32 := by
    simp only [opWireLen, grpcMsgMax] at Hw; omega
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.RangeRequest) (ty := etcdserverpb.RangeRequest.ty) l x0)
  simp only [rangeReqTree, getStrct, treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hks Hks -
  isplitr
  · ipureintro; exact isPanic_intoVal ksl
  iapply treeWp_bytes
  iintro %esl %Hes Hes -
  isplitr
  · ipureintro; exact isPanic_intoVal esl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  iframe Hs
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HK, HE, HL, HR, HSO, HST, HS, HKO, HCO, H1, H2, H3, H4, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ esl).dfractional_persist _ $$ HE with #HE
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HSO with #HSO
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HST with #HST
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HS with #HS
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HKO with #HKO
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HCO with #HCO
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H1 with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H2 with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H3 with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H4 with #H4
  imod bytes_freeze ksl o.key Hks.2 $$ Hks with ⟨#Hks, %Hk'⟩
  imod bytes_freeze esl o.base.rangeEnd Hes.2 $$ Hes with ⟨#Hes, %He'⟩
  imodintro
  unfold txn.rangeRequestAt
  isplitr
  · ipureintro; exact Hnn
  iexists ksl, esl, o.key, o.base.rangeEnd, o.base.rev, o.base.limit, _, _, o.base.serializable,
    o.keysOnly, o.base.countOnly, o.base.minModRev, o.base.maxModRev, o.base.minCreateRev,
    o.base.maxCreateRev
  iframe HK Hks HE Hes HL HR HSO HST HS HKO HCO H1 H2 H3 H4
  isplitr
  · ipureintro; rw [He'.1]; refine (getOk_eq hg).trans ?_; simp
  · ipureintro; exact ⟨len_bound ksl o.key hk Hk'.2.2.1, endOk_of_nil esl o.base.rangeEnd Hes.2⟩

end req

/-! ## The reply: its content, countable -/

/-- (I-N) A header's content, countable (for `RangeStreamRespC.msgCountable` only). -/
abbrev rsHdrCnt : Pos.Countable EtcdPb.HdrC :=
  .ofInjective (fun r => Pos.Countable.encode (r.clusterId, r.memberId, r.revision, r.raftTerm, r.leaderId,
      r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

attribute [local instance] rsHdrCnt

/-- (I-N) A key-value's content, countable (for `RangeStreamRespC.msgCountable` only). -/
abbrev rsKvCnt : Pos.Countable EtcdPb.KvC :=
  .ofInjective (fun r => Pos.Countable.encode (r.key, r.createRevision, r.modRevision, r.version, r.value,
      r.lease, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

attribute [local instance] rsKvCnt

/-- (I-N) A range response's content, countable (for `RangeStreamRespC.msgCountable` only). -/
abbrev rsRangeRespCnt : Pos.Countable EtcdPb.RangeRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.kvs, r.more, r.count, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

attribute [local instance] rsRangeRespCnt

/-- **A streamed range reply's content is countable** (I-N: the stream's queues are ghost lists of it). -/
instance RangeStreamRespC.msgCountable : Pos.Countable EtcdPb.RangeStreamRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.resp, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-! ## The reply: what the decoder leaves, unknown fields included -/

section trees
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- **A decoded `ResponseHeader`'s store** (I-N): its five fields and its unknown fields (`nil` if none). -/
def hdrTreeD (h : EtcdPb.HdrC) : VTree :=
  .strct etcdserverpb.ResponseHeader.ty
    [(go!"ClusterId", go.uint64), (go!"MemberId", go.uint64), (go!"Revision", go.int64),
     (go!"RaftTerm", go.uint64), (go!"LeaderId", go.uint64),
     (go!"unknownFields", google_golang_org.protobuf.runtime.protoimpl.UnknownFields.ty)]
    [.leaf #h.clusterId, .leaf #h.memberId, .leaf #h.revision, .leaf #h.raftTerm, .leaf #h.leaderId,
     bytesTree go.byte h.uf]

/-- An optional `ResponseHeader` field's decoded store: a pointer to `hdrTreeD`, or nil (I-N). -/
def optHdrTreeD : Option EtcdPb.HdrC → VTree
  | none => .leaf #(null : Loc)
  | some h => .ptr etcdserverpb.ResponseHeader.ty (hdrTreeD h)

/-- **A decoded `KeyValue`'s store** (I-N): its fields (`nil` key and value if empty) and its unknown
fields. -/
def kvTreeD (k : EtcdPb.KvC) : VTree :=
  .strct mvccpb.KeyValue.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"CreateRevision", go.int64),
     (go!"ModRevision", go.int64), (go!"Version", go.int64),
     (go!"Value", go.GoType.SliceType go.byte), (go!"Lease", go.int64),
     (go!"unknownFields", google_golang_org.protobuf.runtime.protoimpl.UnknownFields.ty)]
    [bytesTree go.byte k.key, .leaf #k.createRevision, .leaf #k.modRevision, .leaf #k.version,
     bytesTree go.byte k.value, .leaf #k.lease, bytesTree go.byte k.uf]

/-- A pointer to a decoded `KeyValue`'s store (an element of `Kvs`; I-N). -/
def kvPtrTreeD (k : EtcdPb.KvC) : VTree := .ptr mvccpb.KeyValue.ty (kvTreeD k)

/-- **A decoded `RangeResponse`'s store** (I-N): its header, its key-values (`nil` if none), `More`,
`Count`, its unknown fields. -/
def rangeRespTreeD (m : EtcdPb.RangeRespC) : VTree :=
  .strct etcdserverpb.RangeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Kvs", go.GoType.SliceType (go.GoType.PointerType mvccpb.KeyValue.ty)), (go!"More", go.bool),
     (go!"Count", go.int64),
     (go!"unknownFields", google_golang_org.protobuf.runtime.protoimpl.UnknownFields.ty)]
    [optHdrTreeD m.header, sliceTree (go.GoType.PointerType mvccpb.KeyValue.ty) (m.kvs.map kvPtrTreeD),
     .leaf #m.more, .leaf #m.count, bytesTree go.byte m.uf]

/-- An optional `RangeResponse` field's decoded store: a pointer to `rangeRespTreeD`, or nil (I-N). -/
def optRangeRespTreeD : Option EtcdPb.RangeRespC → VTree
  | none => .leaf #(null : Loc)
  | some r => .ptr etcdserverpb.RangeResponse.ty (rangeRespTreeD r)

/-- **A decoded `RangeStreamResponse`'s store** (I-N): its `RangeResponse` (nil if absent) and its unknown
fields; every level as protobuf-go's decoder leaves it, unknown fields included. -/
def rangeStreamRespTreeD (m : EtcdPb.RangeStreamRespC) : VTree :=
  .strct etcdserverpb.RangeStreamResponse.ty
    [(go!"RangeResponse", go.GoType.PointerType etcdserverpb.RangeResponse.ty),
     (go!"unknownFields", google_golang_org.protobuf.runtime.protoimpl.UnknownFields.ty)]
    [optRangeRespTreeD m.resp, bytesTree go.byte m.uf]

/-- **The encodings of a `RangeStreamResponse`** (heap-free): a content with its `RangeResponse` present and its unknown
fields valid at every level, encoded as Go's generated marshal encodes it. -/
def rangeStreamRepEncM : EtcdPb.RangeStreamRespC → List w8 → Prop :=
  wireEncRel (fun c => c) (fun c => c.resp.isSome = true ∧ EtcdPb.rangeStreamRespUfValid c) EtcdPb.rangeStreamRespEnc

end trees

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_pb : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [pkg_mvccpb : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]

open EtcdPb

/-- **A streamed range reply holding `c`, frozen, its `RangeResponse` present** (I-N): the sender's
message and the receiver's decoded copy (`EtcdPb.rangeStreamRespRoC`: every level read-only, its hidden
cells in protobuf's invariant, its unknown fields `ufWire` at its schema). -/
def rangeStreamRespSend (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(rangeStreamRespRoC l c ∗ ⌜c.resp.isSome = true⌝)

instance rangeStreamRespSend_persistent (l : Loc) (c : RangeStreamRespC) :
    Persistent (rangeStreamRespSend (GF := GF) l c) := by
  unfold rangeStreamRespSend; infer_instance

open Iris.ProofMode in
theorem rangeStreamRespSend_valid (l : Loc) (c : RangeStreamRespC) :
    rangeStreamRespSend (GF := GF) l c ⊢ ⌜rangeStreamRespUfValid c ∧ c.resp.isSome = true⌝ := by
  unfold rangeStreamRespSend
  iintro ⟨H, %Hs⟩
  ihave %Hu := rangeStreamRespRoC_valid l c $$ H
  ipureintro; exact ⟨Hu, Hs⟩

open Iris.ProofMode in
theorem rangeStreamRespSend_dup (l : Loc) (c : RangeStreamRespC) :
    rangeStreamRespSend (GF := GF) l c ⊢
      rangeStreamRespSend l c ∗ ⌜rangeStreamRespUfValid c ∧ c.resp.isSome = true⌝ := by
  iintro #H
  ihave %Hv := rangeStreamRespSend_valid l c $$ H
  iframe H
  ipureintro; exact Hv

/-- **A `*pb.RangeStreamResponse` on the range stream** (I-N; the file header). -/
def pbRangeStreamResponse : StreamMsg GF where
  ty := etcdserverpb.RangeStreamResponse.ty
  M := RangeStreamRespC
  cnt := RangeStreamRespC.msgCountable
  tree := rangeStreamRespTreeD
  enc := some rangeStreamRepEncM
  send := rangeStreamRespSend
  recv := rangeStreamRespSend
  own l := iprop(∃ v : etcdserverpb.RangeStreamResponse, l ↦ v)

/-- **`pbRangeStreamResponse` with its store** (I-N). -/
def pbRangeStreamResponseT : StreamMsgT GF :=
  { pbRangeStreamResponse with }

open Iris.ProofMode in
/-- **An owned `RangeStreamResponse` freezes** (I-N; as `rangeRespOwnC_freeze`). -/
theorem rangeStreamRespOwnC_freeze (l : Loc) (c : RangeStreamRespC) (E : CoPset) :
    rangeStreamRespOwnC (GF := GF) l c ⊢ |={E}=> rangeStreamRespRoC l c := by
  unfold rangeStreamRespOwnC rangeStreamRespOwnP rangeStreamRespRoC rangeStreamRespSubs
  iintro ⟨%sc, %pr, %v, Hl, %Hv, #Hr, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, pr', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeResponse with #F1
  imod pbMsg_alloc_frac etcdserverpb.RangeStreamResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.RangeStreamResponse.ty) c.uf
        rw [pbSchemaOf_rangeStreamResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists pr'
    iframe F1 Hr
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
theorem treeWp_hdrD (h : HdrC) (Φ : val → IProp GF) :
    (∀ p : Loc, hdrDecSt p h -∗ Φ #p) ⊢ treeWp (optHdrTreeD (some h)) Φ := by
  iintro H
  simp only [optHdrTreeD]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseHeader))
  simp only [hdrTreeD, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %usl %Hus Hus Huc
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H
  unfold hdrDecSt
  iexists _
  iframe Hp Hus Huc
  ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open Iris.ProofMode in
theorem treeWp_optHdrD (o : Option HdrC) (Φ : val → IProp GF) :
    (∀ p : Loc, optHdrDec p o -∗ Φ #p) ⊢ treeWp (optHdrTreeD o) Φ := by
  cases o with
  | none =>
    simp only [optHdrTreeD, treeWp]
    iintro H
    iapply H
    simp only [optHdrDec]
    ipureintro; first | rfl | trivial
  | some h =>
    iintro H
    iapply treeWp_hdrD
    iintro %p Hp
    iapply H
    simp only [optHdrDec]
    iexact Hp

open Iris.ProofMode in
theorem treeWp_kvD (k : KvC) (Φ : val → IProp GF) :
    (∀ p : Loc, kvDecSt p k -∗ Φ #p) ⊢ treeWp (kvPtrTreeD k) Φ := by
  iintro H
  simp only [kvPtrTreeD]
  iapply (treeWp_ptr_fupd (V := mvccpb.KeyValue))
  simp only [kvTreeD, treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hks Hks Hkc
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %vsl %Hvs Hvs -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %usl %Hus Hus Huc
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H
  unfold kvDecSt
  iexists _
  iframe Hp Hks Hvs Hus Huc Hkc
  ipureintro; exact ⟨rfl, rfl, rfl, rfl, Hus.2⟩

open Iris.ProofMode in
theorem treeWp_rangeRespD (r : RangeRespC) (Φ : val → IProp GF) :
    (∀ p : Loc, rangeRespDecSt p r -∗ Φ #p) ⊢ treeWp (optRangeRespTreeD (some r)) Φ := by
  iintro H
  simp only [optRangeRespTreeD]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RangeResponse))
  simp only [rangeRespTreeD, treeWp, treeWpL]
  iapply treeWp_optHdrD
  iintro %ph Hh
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply (treeWp_sliceMap (V := Loc) kvPtrTreeD (fun k p => kvDecSt (GF := GF) p k)
    (fun a Φ => treeWp_kvD a Φ))
  iintro %ps %sl %Hps Hkvs Hsl Hslc
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %usl %Hus Hus Huc
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imodintro
  iapply H
  unfold rangeRespDecSt
  iexists _
  iframe Hp Hh Hus Huc
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexists ps
  iframe Hsl Hslc
  iapply (BigSepL2.bigSepL2_flip (Φ := fun _ (k : KvC) (p : Loc) => kvDecSt (GF := GF) p k)).2
  iexact Hkvs

open Iris.ProofMode in
theorem treeWp_optRangeRespD (o : Option RangeRespC) (Φ : val → IProp GF) :
    (∀ p : Loc, optRangeRespDec p o -∗ Φ #p) ⊢ treeWp (optRangeRespTreeD o) Φ := by
  cases o with
  | none =>
    simp only [optRangeRespTreeD, treeWp]
    iintro H
    iapply H
    simp only [optRangeRespDec]
    ipureintro; first | rfl | trivial
  | some r =>
    iintro H
    iapply treeWp_rangeRespD
    iintro %p Hp
    iapply H
    simp only [optRangeRespDec]
    iexact Hp

/-- **`pbRangeStreamResponseT`'s reply model is satisfiable** (I-N): the store decodes every level
(`rangeStreamRespDecSt`) and freezes it at the sender's content. -/
theorem pbRangeStreamResponseT_repSat : (pbRangeStreamResponseT (GF := GF)).RepSat := by
  refine ⟨⟨etcdserverpb.RangeStreamResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.RangeStreamResponse etcdserverpb.RangeStreamResponse.ty),
      fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    simp only [pbRangeStreamResponseT, pbRangeStreamResponse, rangeStreamRespSend, rangeStreamRespRoC]
    iintro ⟨⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbRangeStreamResponseT, pbRangeStreamResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  icases rangeStreamRespSend_dup ls m $$ Hs with ⟨Hs, %Hv⟩
  obtain ⟨Hu, Hso⟩ := Hv
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.RangeStreamResponse)
    (ty := etcdserverpb.RangeStreamResponse.ty) l x0)
  simp only [rangeStreamRespTreeD, treeWp, treeWpL]
  iapply treeWp_optRangeRespD
  iintro %pr Hpr
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply treeWp_bytes
  iintro %usl %Hus Hus Huc
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod rangeStreamRespDecSt_freeze l m Hu ⊤ $$ [Hl Hpr Hus Huc] with Ho
  · unfold rangeStreamRespDecSt
    iexists _
    iframe Hl Hpr Hus Huc
  imod rangeStreamRespOwnC_freeze l m ⊤ $$ Ho with Hr
  imodintro
  isplitl [Hs]
  · iexact Hs
  unfold rangeStreamRespSend
  iframe Hr; ipureintro; exact Hso

open Iris.ProofMode in
/-- **The server's chunk is the registered `send`** (I-N): the literal `&pb.RangeStreamResponse{RangeResponse:
out}` owned, with no unknown fields, `out` an owned `RangeResponse` with no unknown fields, its header frozen
(`optHdr`: `hdrRoC_of_ro` from the read-only header the gRPC layer leaves) and its key-values frozen
(`kvRoC`: the store read's, as `rangeRespSend_of_server`). Both levels freeze (`rangeRespOwnC_freeze`,
`rangeStreamRespOwnC_freeze`). -/
theorem rangeStreamSend_of_lit (resp : Loc) (v : etcdserverpb.RangeStreamResponse)
    (w : etcdserverpb.RangeResponse) (oh : Option HdrC) (ps : List Loc) (ks : List KvC) (ds : DFrac)
    (E : CoPset) (hvu : v.unknownFields' = slice.nil) (hwu : w.unknownFields' = slice.nil) :
    resp ↦ v ∗ v.RangeResponse' ↦ w ∗ optHdr w.Header' oh ∗ w.Kvs' ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;ks, kvRoC p k) ⊢
      |={E}=> (pbRangeStreamResponse (GF := GF)).send resp
        ⟨some ⟨oh, ks, w.More', w.Count', []⟩, []⟩ := by
  iintro ⟨Hv, Hw, Hh, Hps, Hks⟩
  ihave Hwu : w.unknownFields' ↦* ([] : List w8) $$ []
  · rw [hwu]; iapply (ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1))
  ihave Hvu : v.unknownFields' ↦* ([] : List w8) $$ []
  · rw [hvu]; iapply (ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1))
  ihave Hr := rangeRespOwnC_intro (GF := GF) v.RangeResponse' w oh ps ks ds (DFrac.own 1) [] (ufWire_nil _)
    $$ [Hw Hh Hps Hks Hwu]
  · iframe
  imod ((show rangeRespOwnC (GF := GF) v.RangeResponse' ⟨oh, ks, w.More', w.Count', []⟩ ⊢
      |={E}=> rangeRespRoC v.RangeResponse' ⟨oh, ks, w.More', w.Count', []⟩ from
      rangeRespOwnC_freeze _ _ E)) $$ Hr with #Hr
  ihave Ho := rangeStreamRespOwnC_intro (GF := GF) resp v (some ⟨oh, ks, w.More', w.Count', []⟩)
    (DFrac.own 1) [] (ufWire_nil _) $$ [Hv Hvu]
  · iframe Hv Hvu
    simp only [optRangeResp]
    iexact Hr
  imod rangeStreamRespOwnC_freeze resp _ E $$ Ho with Ho
  imodintro
  simp only [pbRangeStreamResponse, rangeStreamRespSend]
  iframe Ho
  ipureintro; rfl

open Iris.ProofMode in
/-- **The client's received chunk** (I-N): its `RangeResponse` field, read-only, holds a frozen
`RangeResponse` (`rangeRespRoC`, `proto.Merge`'s source). -/
theorem rangeStreamRecv_inner (l : Loc) (c : RangeStreamRespC) :
    (pbRangeStreamResponse (GF := GF)).recv l c ⊢
      ∃ (pr : Loc) (r : RangeRespC), l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦□ pr ∗
        rangeRespRoC pr r ∗ ⌜c.resp = some r⌝ := by
  rcases c with ⟨_ | r, uf⟩
  · simp only [pbRangeStreamResponse, rangeStreamRespSend]
    iintro ⟨-, %Hs⟩
    simp at Hs
  · simp only [pbRangeStreamResponse, rangeStreamRespSend, rangeStreamRespRoC, rangeStreamRespSubs,
      optRangeResp]
    iintro ⟨⟨-, ⟨%pr, #Hf, #Hr⟩, -, -⟩, -⟩
    iexists pr, r
    iframe Hf Hr
    ipureintro; rfl

/-- **`pbRangeStreamResponse`'s sends marshal** (`SendMarshalsW`): every content does (no string in it). -/
theorem pbRangeStreamResponse_sendMarshals :
    (pbRangeStreamResponse (GF := GF)).SendMarshalsW (fun m => m) rangeStreamRepEncM pbRangeStreamRespC
      pbRangeStreamRespO (fun c => c) := by
  intro l (m : RangeStreamRespC)
  change rangeStreamRespSend l m ⊢ _
  iintro #Hs
  ihave %Hv := rangeStreamRespSend_valid l m $$ Hs
  iexists PbHold.frozen, m
  simp only [pbHeld, pbRangeStreamRespC_roC]
  isplitr
  · ipureintro
    exact ⟨rfl, trivial, ⟨m, rfl, ⟨Hv.2, Hv.1⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
  isplitr
  · iunfold rangeStreamRespSend at Hs
    icases Hs with ⟨#H, -⟩
    iexact H
  · iintro -
    iapply (show rangeStreamRespSend l m ⊢ (pbRangeStreamResponse (GF := GF)).send l m from .rfl)
    iexact Hs

/-- **`pbRangeStreamResponse` is protobuf's codec at `pbRangeStreamRespC`**: a received chunk is the decoder's, frozen. -/
theorem pbRangeStreamResponse_codecAt :
    (pbRangeStreamResponse (GF := GF)).CodecAtE rangeStreamRepEncM pbRangeStreamRespC pbRangeStreamRespO
      (fun c => c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨-, hu⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbRangeStreamRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l (m : RangeStreamRespC)
    change rangeStreamRespSend l m ⊢ _
    iintro #Hs
    ihave %Hv := rangeStreamRespSend_valid l m $$ Hs
    iexists PbHold.frozen, m
    simp only [pbHeld, pbRangeStreamRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨m, rfl, ⟨Hv.2, Hv.1⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iunfold rangeStreamRespSend at Hs
      icases Hs with ⟨#H, -⟩
      iexact H
    · iintro -
      iapply (show rangeStreamRespSend l m ⊢ (pbRangeStreamResponse (GF := GF)).send l m from .rfl)
      iexact Hs
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message, frozen
    intro l c _ huniq henc
    obtain ⟨c', rfl, ⟨hs, hu⟩, he⟩ := henc
    change rangeStreamRespOwnC l c' ⊢ |={⊤}=> rangeStreamRespSend l c'
    iintro H
    imod (rangeStreamRespOwnC_freeze l c' ⊤) $$ H with #H
    imodintro
    unfold rangeStreamRespSend
    iframe H
    ipureintro; exact hs

end rep

section desc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The KV service's first stream descriptor is `RangeStream`'s, server-streaming** (persistent;
#101 item 7; I-N): `KV_ServiceDesc.Streams[0]` (`rpc_grpc.pb.go`: `ServerStreams: true`), read-only,
what `kVClient.RangeStream` passes to `NewStream`. -/
def kvRangeStreamDescOk : IProp GF :=
  iprop(∃ (sl : GoSlice) (sds : List google_golang_org.grpc.StreamDesc),
    structFieldRef google_golang_org.grpc.ServiceDesc go!"Streams"
      (globalAddr etcdserverpb.KV_ServiceDesc) ↦□ sl ∗ sl ↦*□ sds ∗
    ⌜0 < sds.length ∧ ∀ sd, sds[0]? = some sd → sd.ServerStreams' = true⌝)

instance kvRangeStreamDescOk_persistent : Persistent (kvRangeStreamDescOk (GF := GF)) := by
  unfold kvRangeStreamDescOk; infer_instance

end desc

end v3rpc
end EtcdGrove
end Perennial
