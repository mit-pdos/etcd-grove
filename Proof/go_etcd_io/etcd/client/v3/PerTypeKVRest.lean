/-
**Per-type instances: the KV service's remaining messages** (stage A, CP3; the Scope's V for
`ProtoMsg`): each of today's `ProtoMsg`s of the KV service (`InvKVConn.lean`) not done in
`PerTypeKV.lean`/`PerTypeTxn.lean`, with its normalizing store (`tree`: what protobuf-go's decoder
leaves in a fresh message decoding the sender's bytes), its `Sat` and its registration:

- requests (`ReqSat`, `grpcReqModelOf`): `RangeRequest` (`getStrct`, its range end `nil` if
  empty), `DeleteRangeRequest` (`delStrct`), `CompactionRequest` (owned by the receiver), the last two at the
  codec's models (`KVRequestCodec.lean`);
- replies (`RepSat`, `grpcRepModelOf`): `PutResponse` (its `PrevKv` a fresh key-value or `nil`),
  `DeleteRangeResponse`, `CompactionResponse`, and `TxnResponse`, a mutual tree: its `Responses`
  are `ResponseOp`s whose oneof wraps a fresh `RangeResponse`, `PutResponse`,
  `DeleteRangeResponse` or (a nested transaction's) `TxnResponse`, recursively, each nested header
  holding only its revision (`OpRespM`'s model: the other header fields zero, so unset).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.go_etcd_io.etcd.client.v3.PerTypeTxn
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.client.v3.ReqFrozen
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## Compaction -/

/-- **`CompactionRequest`'s model** (2026-12-23): `pbCompactionRequestU`, the message held by its content through protobuf's instance
(sent owned, received owned), a proved codec, with its store. -/
def pbCompactionRequestT : ProtoMsgT GF :=
  { pbCompactionRequestU with }

theorem pbCompactionRequestT_wireLen_ok :
    ∃ m, (pbCompactionRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨W64 0, false⟩, by simp [pbCompactionRequestT, pbCompactionRequestU, pbCompactionRequest, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbCompactionRequestT`'s request model is satisfiable.** -/
theorem pbCompactionRequestT_reqSat : (pbCompactionRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.CompactionRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.CompactionRequest etcdserverpb.CompactionRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.CompactionRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.CompactionRequest etcdserverpb.CompactionRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show compactReqSendU (GF := GF) null m ⊢ False
    unfold compactReqSendU
    simp only [pbCompactReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := compactReqOwnC_any null c $$ Hc
    unfold compactReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbCompactionRequestT, pbCompactionRequestU, pbCompactionRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.CompactionRequest) (ty := etcdserverpb.CompactionRequest.ty) l (zero_val etcdserverpb.CompactionRequest))
  simp only [compactReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := compactReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl ; iexact Hu
  imodintro
  iframe Hs
  isplitr
  · first
    | (ipureintro; trivial)
    | (ipureintro; exact Hnn)
    | (unfold leaseGrantReqRecvU; ipureintro; exact Hnn)
    | (unfold authUserAddReqRecvU; ipureintro; exact Hnn)
  try dsimp only
  unfold compactReqRecvOwnU
  simp only [pbCompactReqO_ownC_eq]
  iexists _
  isplitl
  · iexact Hc
  ipureintro
  exact ⟨rfl, rfl, Nat.lt_of_le_of_lt (compactReqSize_le _ rfl) (by decide)⟩

/-- **`pbCompactionResponse` with its store.** -/
def pbCompactionResponseLocalT : ProtoMsgT GF :=
  { pbCompactionResponse with recv := compactRespMsg, recv_persistent := fun l m => compactRespMsg_persistent l m }

/-- **`pbCompactionResponseLocalT`'s reply model is satisfiable.** -/
theorem pbCompactionResponseLocalT_repSat : (pbCompactionResponseLocalT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.CompactionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.CompactionResponse etcdserverpb.CompactionResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.CompactionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.CompactionResponse etcdserverpb.CompactionResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro (m : CompactRespM)
    simp only [pbCompactionResponseLocalT, pbCompactionResponse, compactRespSend, EtcdPb.compactRespRoC]
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbCompactionResponseLocalT, pbCompactionResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.CompactionResponse)
    (ty := etcdserverpb.CompactionResponse.ty) l x0)
  simp only [compactRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HH, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imodintro
  iframe Hs
  unfold compactRespMsg
  isplitr
  · ipureintro; exact Hnn
  iexists h
  iframe HH Hh

/-! ## Put and delete responses -/

theorem treeWp_prevKv (prev : Option EtcdKv) (Φ : val → IProp GF) :
    (∀ pk : Loc, (match prev with
      | none => iprop(⌜pk = null⌝)
      | some v => iprop(⌜pk ≠ null⌝ ∗ txn.kvIs (GF := GF) pk v)) -∗ Φ #pk) ⊢
      treeWp (prevKvTree prev) Φ := by
  cases prev with
  | none =>
    iintro H
    simp only [prevKvTree, treeWp]
    iapply H $$ %null
    ipureintro; rfl
  | some v =>
    iintro H
    simp only [prevKvTree]
    iapply treeWp_kv
    iintro %p #Hp
    iapply H $$ %p
    isplitr
    · unfold txn.kvIs
      icases Hp with ⟨%ksl, %vsl, -, -, -, -, -, -, -, -, %Hnn⟩
      ipureintro; exact Hnn
    iexact Hp

/-- **A previous key-value, stored, its `Key` field owned** (`treeWp_prevKv` but `client.kvIsK`, #100). -/
theorem treeWp_prevKvK (prev : Option EtcdKv) (Φ : val → IProp GF) :
    (∀ pk : Loc, (match prev with
      | none => iprop(⌜pk = null⌝)
      | some v => iprop(⌜pk ≠ null⌝ ∗ client.kvIsK (GF := GF) pk v)) -∗ Φ #pk) ⊢
      treeWp (prevKvTree prev) Φ := by
  cases prev with
  | none =>
    iintro H
    simp only [prevKvTree, treeWp]
    iapply H $$ %null
    ipureintro; rfl
  | some v =>
    iintro H
    simp only [prevKvTree]
    iapply treeWp_kvK
    iintro %p Hp
    iapply H $$ %p
    iunfold client.kvIsK at Hp
    icases Hp with ⟨%ksl, %vsl, HK, #H1, Hcap, #H2, #H3, #H4, #H5, #H6, #H7, %Hnn⟩
    isplitr
    · ipureintro; exact Hnn
    unfold client.kvIsK
    iexists ksl, vsl
    iframe HK H1 Hcap H2 H3 H4 H5 H6 H7
    ipureintro; exact Hnn

/-- **`pbPutResponse` with its store.** -/
def pbPutResponseLocalT : ProtoMsgT GF :=
  { pbPutResponse with recvOwn := client.putRespMsgK }

/-- **`pbPutResponseLocalT`'s reply model is satisfiable.** -/
theorem pbPutResponseLocalT_repSat : (pbPutResponseLocalT (GF := GF)).RepSat := by
  refine ⟨⟨etcdserverpb.PutResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.PutResponse etcdserverpb.PutResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.PutResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.PutResponse etcdserverpb.PutResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro (m : PutRespM)
    simp only [pbPutResponseLocalT, pbPutResponse, putRespSend, EtcdPb.putRespRoC]
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbPutResponseLocalT, pbPutResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.PutResponse)
    (ty := etcdserverpb.PutResponse.ty) l x0)
  simp only [putRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply treeWp_prevKvK
  iintro %pk Hpk
  isplitr
  · ipureintro; exact isPanic_intoVal pk
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HH, HP, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ pk).dfractional_persist _ $$ HP with #HP
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  unfold client.putRespMsgK
  isplitr
  · ipureintro; exact Hnn
  iexists h, pk
  iframe HH Hh HP Hpk

/-- **`pbDeleteRangeResponse` with its store.** -/
def pbDeleteRangeResponseLocalT : ProtoMsgT GF :=
  { pbDeleteRangeResponse with recvOwn := client.delRespMsgK }

/-- **`pbDeleteRangeResponseLocalT`'s reply model is satisfiable.** -/
theorem pbDeleteRangeResponseLocalT_repSat : (pbDeleteRangeResponseLocalT (GF := GF)).RepSat := by
  refine ⟨⟨etcdserverpb.DeleteRangeResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DeleteRangeResponse etcdserverpb.DeleteRangeResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.DeleteRangeResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DeleteRangeResponse etcdserverpb.DeleteRangeResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro (m : DelRespM)
    simp only [pbDeleteRangeResponseLocalT, pbDeleteRangeResponse, delRespSend, EtcdPb.delRangeRespRoC]
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbDeleteRangeResponseLocalT, pbDeleteRangeResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DeleteRangeResponse)
    (ty := etcdserverpb.DeleteRangeResponse.ty) l x0)
  simp only [delRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply (treeWp_sliceMap (V := Loc) kvTree (fun v p => client.kvIsK (GF := GF) p v)
    (fun a Φ => treeWp_kvK a Φ))
  iintro %ps %sl %Hps Hkvs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HH, HD, HP, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ m.deleted).dfractional_persist _ $$ HD with #HD
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HP with #HP
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hkvs := kvsIsK_of_sepL2 m.prevs ps $$ Hkvs
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  unfold client.delRespMsgK
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe HH Hh HD HP Hsl Hkvs

/-! ## Range and delete requests -/

/-- **`pbRangeRequest` with its store.** -/
def pbRangeRequestT : ProtoMsgT GF :=
  { pbRangeRequest with }

theorem pbRangeRequestT_wireLen_ok : ∃ m, (pbRangeRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨rangeReqOp (zero_val _) [] [], by
    simp [pbRangeRequestT, pbRangeRequest, opWireLen, wireSlack, grpcMsgMax, rangeReqOp,
      txn.rangeOpOf, OpFull.newOp]⟩

/-- **`pbRangeRequestT`'s request model is satisfiable.** -/
theorem pbRangeRequestT_reqSat : (pbRangeRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.RangeRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.RangeRequest etcdserverpb.RangeRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.RangeRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.RangeRequest etcdserverpb.RangeRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbRangeRequestT, pbRangeRequest]
    iintro ⟨%req, %k, %e, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l (o : OpFull)
  simp only [pbRangeRequestT, pbRangeRequest]
  iintro ⟨⟨%req, %k, %e, Hp, #Hk, #He, %Hm⟩, %Hw, Hl⟩
  obtain ⟨Ho, Hu⟩ := Hm
  have hg : GetOk o := ⟨k, e, req.Revision', req.Limit', req.SortOrder', req.SortTarget',
    req.Serializable', req.KeysOnly', req.CountOnly', req.MinModRevision', req.MaxModRevision',
    req.MinCreateRevision', req.MaxCreateRevision', Ho⟩
  have hk : o.key.length < 2 ^ 32 := by
    simp only [opWireLen, grpcMsgMax] at Hw; omega
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.RangeRequest) (ty := etcdserverpb.RangeRequest.ty) l
    (zero_val etcdserverpb.RangeRequest))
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
  isplitl [Hp]
  · iexists req, k, e
    iframe Hp Hk He
    ipureintro; exact ⟨Ho, Hu⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HMS, HK, HE, HL, HR, HSO, HST, HS, HKO, HCO, H1, H2, H3, H4, HU, HSC, -⟩
  imod pbMsg_alloc_nil etcdserverpb.RangeRequest l _ _ ⊤ $$ [HMS HSC HU] with #Hm
  · iframe HMS HSC HU
  imod (typedPointsto_dfractional (GF := GF) _ ksl).dfractional_persist _ $$ HK with #HK
  imod (typedPointsto_dfractional (GF := GF) _ esl).dfractional_persist _ $$ HE with #HE
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HL with #HL
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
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
  ihave #His : txn.rangeRequestIs (GF := GF) l o $$ []
  · unfold txn.rangeRequestIs
    isplitr
    · ipureintro; exact Hnn
    iexists ksl, esl, o.key, o.base.rangeEnd, o.base.rev, o.base.limit, _, _, o.base.serializable,
      o.keysOnly, o.base.countOnly, o.base.minModRev, o.base.maxModRev, o.base.minCreateRev,
      o.base.maxCreateRev
    iframe HK Hks HE Hes HL HR HSO HST HS HKO HCO H1 H2 H3 H4
    isplitr
    · ipureintro; rw [He'.1]; refine (getOk_eq hg).trans ?_; simp
    · ipureintro; exact ⟨len_bound ksl o.key hk Hk'.2.2.1, endOk_of_nil esl o.base.rangeEnd Hes.2⟩
  imodintro
  isplitl
  · iframe His
    iapply (rangeReqRoC_of_is l o)
    iframe His Hm
  · ipureintro; trivial

/-- **`DeleteRangeRequest`'s model** (2026-12-23): `pbDeleteRangeRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbDeleteRangeRequestT : ProtoMsgT GF :=
  { pbDeleteRangeRequestU with }

theorem pbDeleteRangeRequestT_wireLen_ok :
    ∃ m, (pbDeleteRangeRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨txn.deleteOpOf [] [] false, by
    simp [pbDeleteRangeRequestT, pbDeleteRangeRequestU, pbDeleteRangeRequest, opWireLen, wireSlack, grpcMsgMax,
      txn.deleteOpOf, OpFull.newOp]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbDeleteRangeRequestT`'s request model is satisfiable.** -/
theorem pbDeleteRangeRequestT_reqSat : (pbDeleteRangeRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.DeleteRangeRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.DeleteRangeRequest etcdserverpb.DeleteRangeRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.DeleteRangeRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.DeleteRangeRequest etcdserverpb.DeleteRangeRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show delRangeReqSendU (GF := GF) null m ⊢ False
    unfold delRangeReqSendU
    simp only [pbDelRangeReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := delRangeReqOwnC_any null c $$ Hc
    unfold delRangeReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  change OpFull at m
  simp only [pbDeleteRangeRequestT, pbDeleteRangeRequestU, pbDeleteRangeRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  ihave %Hm : ⌜∃ c, delRangeReqToM c = m⌝ $$ [Hs]
  · unfold delRangeReqSendU
    icases Hs with ⟨%c, -, %h⟩
    ipureintro; exact ⟨c, h.1⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DeleteRangeRequest) (ty := etcdserverpb.DeleteRangeRequest.ty) l (zero_val etcdserverpb.DeleteRangeRequest))
  simp only [delReqTree, delStrct, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %s1 %Hn1 Hb1 -
  isplitr
  · ipureintro; exact isPanic_intoVal s1
  iapply treeWp_bytes
  iintro %s2 %Hn2 Hb2 -
  isplitr
  · ipureintro; exact isPanic_intoVal s2
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hd : delRangeReqDecC (GF := GF) l ⟨m.key, m.base.rangeEnd, m.base.prevKV, []⟩ $$ [Hl Hb1 Hb2 Hu]
  · unfold delRangeReqDecC delRangeReqOwnV
    iexists _
    iframe Hl
    isplitl
    · isplitl [Hb1]
      · iexists (DFrac.own 1); iexact Hb1
      isplitl [Hb2]
      · iexists (DFrac.own 1); iexact Hb2
      isplitl [Hu]
      · iexists (DFrac.own 1); iexact Hu
      ipureintro; exact ⟨rfl, ufWire_nil _⟩
    · ipureintro; exact ⟨Hn1.2, Hn2.2⟩
  imod ((show delRangeReqDecC l _ ⊢ |={⊤}=> delRangeReqRoC l _ ∗ delRangeReqBytesNil l _ from delRangeReqDecC_freeze l _ ⊤)) $$ Hd with ⟨Hc, HN⟩
  imodintro
  iframe Hs
  isplitl
  · try dsimp only
    unfold delRangeReqRecvU
    simp only [pbDelRangeReqC_roC]
    iexists _
    isplitl [Hc]
    · iexact Hc
    iframe HN
    ipureintro
    obtain ⟨c, rfl⟩ := Hm
    exact ⟨rfl, Hw, rfl, Nat.lt_of_le_of_lt (delRangeReqSize_le _ rfl Hw) Hw⟩
  · ipureintro; trivial

/-! ## Transaction responses -/

/-- **`pbTxnResponse` with its store.** -/
def pbTxnResponseLocalT : ProtoMsgT GF :=
  { pbTxnResponse with recvOwn := client.txnRespMsgK }

theorem respOpsTree_length : ∀ ms : List OpRespM, (respOpsTree ms).length = ms.length
  | [] => rfl
  | _ :: ms => by simp only [respOpsTree, List.length_cons, respOpsTree_length ms]

/-! ### The inner responses, stored behind a pointer -/

/-- **A stored `*pb.RangeResponse` holding `m`, owned** (its header's contents and its key-values'
bytes read-only; the inner range response of a transaction's `ResponseOp`, #102 item 14). -/
def rangeRespMsgKF (r : Loc) (m : RangeRespM) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Header" r ↦ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" r ↦ sl ∗ sl ↦* ps ∗
    ownSliceCap Loc sl (DFrac.own 1) ∗ client.kvsIsO ps m.kvs ∗
    structFieldRef etcdserverpb.RangeResponse go!"More" r ↦ m.more ∗
    structFieldRef etcdserverpb.RangeResponse go!"Count" r ↦ m.count)

theorem treeWp_rangeRespP (m : RangeRespM) (Φ : val → IProp GF) :
    (∀ r : Loc, rangeRespMsgKF r m -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.RangeResponse.ty (rangeRespTree m)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RangeResponse))
  simp only [rangeRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply (treeWp_sliceMap (V := Loc) kvTree (fun v p => client.kvIsO (GF := GF) p v)
    (fun a Φ => treeWp_kvO a Φ))
  iintro %ps %sl %Hps Hkvs Hsl Hcap
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HH, HK, HM, HC, -, -, -⟩
  ihave Hkvs := kvsIsO_of_sepL2 m.kvs ps $$ Hkvs
  imodintro
  iapply H
  unfold rangeRespMsgKF
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe HH Hh HK Hsl Hcap Hkvs HM HC

/-- **A stored `*pb.PutResponse` holding `m`, its `Header` pointer owned** (`client.putRespMsgK` but that; an inner
put response, which stays writable until leasing installs the outer header). -/
def putRespMsgKH (l : Loc) (m : PutRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h pk : Loc,
    structFieldRef etcdserverpb.PutResponse go!"Header" l ↦ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.PutResponse go!"PrevKv" l ↦□ pk ∗
    match m.prev with
    | none => iprop(⌜pk = null⌝)
    | some v => iprop(⌜pk ≠ null⌝ ∗ client.kvIsK pk v))

theorem treeWp_putRespP (m : PutRespM) (Φ : val → IProp GF) :
    (∀ r : Loc, putRespMsgKH r m -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.PutResponse.ty (putRespTree m)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.PutResponse))
  simp only [putRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply treeWp_prevKvK
  iintro %pk Hpk
  isplitr
  · ipureintro; exact isPanic_intoVal pk
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HH, HP, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ pk).dfractional_persist _ $$ HP with #HP
  imodintro
  iapply H
  unfold putRespMsgKH
  isplitr
  · ipureintro; exact Hnn
  iexists h, pk
  iframe HH Hh HP Hpk

/-- An inner reply remains writable until leasing installs the outer header. -/
def delRespMsgKH (l : Loc) (m : DelRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" l ↦ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" l ↦□ m.deleted ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" l ↦□ sl ∗ sl ↦*□ ps ∗
    client.kvsIsK ps m.prevs)

def txnRespMsgKH (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦□ m.succeeded ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗
    client.opRespsMsgK ps m.resps)

/-- A stored `*pb.TxnResponse` holding `m`, before it is known to be the outer one (whose `Header` is then made
read-only, `client.txnRespMsgK`) or an inner one (whose `Succeeded` is, `txnRespMsgKH`). -/
def txnRespMsgKF (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦ m.succeeded ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗
    client.opRespsMsgK ps m.resps)

theorem treeWp_delRespP (m : DelRespM) (Φ : val → IProp GF) :
    (∀ r : Loc, delRespMsgKH r m -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.DeleteRangeResponse.ty (delRespTree m)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.DeleteRangeResponse))
  simp only [delRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply (treeWp_sliceMap (V := Loc) kvTree (fun v p => client.kvIsK (GF := GF) p v)
    (fun a Φ => treeWp_kvK a Φ))
  iintro %ps %sl %Hps Hkvs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HH, HD, HP, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m.deleted).dfractional_persist _ $$ HD with #HD
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HP with #HP
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hkvs := kvsIsK_of_sepL2 m.prevs ps $$ Hkvs
  imodintro
  iapply H
  unfold delRespMsgKH
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe HH Hh HD HP Hsl Hkvs

/-! ### A nested header holds its revision -/

theorem hdrFull_rev (h : Loc) (rev : w64) :
    hdrFull (GF := GF) h (revHdr rev) ⊢
      ⌜h ≠ null⌝ ∗ structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev := by
  simp only [hdrFull, revHdr]
  iintro ⟨%Hn, -, -, #HR, -, -⟩
  iframe HR
  ipureintro; exact Hn

theorem rangeRespMsgKF_rev (r : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64) :
    rangeRespMsgKF (GF := GF) r ⟨revHdr rev, kvs, more, count⟩ ⊢
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.RangeResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" r ↦ sl ∗ sl ↦* ps ∗
      ownSliceCap Loc sl (DFrac.own 1) ∗ client.kvsIsO ps kvs ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" r ↦ more ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" r ↦ count := by
  simp only [rangeRespMsgKF]
  iintro ⟨%Hn, %h, %sl, %ps, HH, #Hh, HK, Hsl, Hcap, Hkvs, HM, HC⟩
  icases hdrFull_rev h rev $$ Hh with ⟨%Hhn, #HR⟩
  isplitr
  · ipureintro; exact Hn
  iexists h, sl, ps
  iframe HH HR HK Hsl Hcap Hkvs HM HC
  ipureintro; exact Hhn

theorem putRespMsgK_rev (r : Loc) (rev : w64) (prev : Option EtcdKv) :
    putRespMsgKH (GF := GF) r ⟨revHdr rev, prev⟩ ⊢
      ⌜r ≠ null⌝ ∗ ∃ (h pk : Loc),
      structFieldRef etcdserverpb.PutResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.PutResponse go!"PrevKv" r ↦□ pk ∗
      match prev with
      | none => iprop(⌜pk = null⌝)
      | some v => iprop(⌜pk ≠ null⌝ ∗ client.kvIsK pk v) := by
  simp only [putRespMsgKH]
  iintro ⟨%Hn, %h, %pk, HH, #Hh, #HP, Hpk⟩
  icases hdrFull_rev h rev $$ Hh with ⟨%Hhn, #HR⟩
  isplitr
  · ipureintro; exact Hn
  iexists h, pk
  iframe HH HR HP Hpk
  ipureintro; exact Hhn

theorem delRespMsgK_rev (r : Loc) (rev n : w64) (prevs : List EtcdKv) :
    delRespMsgKH (GF := GF) r ⟨revHdr rev, n, prevs⟩ ⊢
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" r ↦□ n ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" r ↦□ sl ∗ sl ↦*□ ps ∗
      client.kvsIsK ps prevs := by
  simp only [delRespMsgKH]
  iintro ⟨%Hn, %h, %sl, %ps, HH, #Hh, #HD, #HP, #Hsl, Hkvs⟩
  icases hdrFull_rev h rev $$ Hh with ⟨%Hhn, #HR⟩
  isplitr
  · ipureintro; exact Hn
  iexists h, sl, ps
  iframe HH HR HD HP Hsl Hkvs
  ipureintro; exact Hhn

/-- An inner transaction response keeps its `Header` pointer owned, its `Succeeded` read-only. -/
theorem txnRespMsgKF_inner (l : Loc) (m : TxnRespM) :
    txnRespMsgKF (GF := GF) l m ⊢ |==> txnRespMsgKH l m := by
  unfold txnRespMsgKF txnRespMsgKH
  iintro ⟨%Hn, %h, %sl, %ps, HH, #Hh, HS, #HR, #Hsl, Hrs⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HS with #HS
  imodintro
  isplitr
  · ipureintro; exact Hn
  iexists h, sl, ps
  iframe HH Hh HS HR Hsl Hrs

theorem txnRespMsgK_rev (r : Loc) (rev : w64) (ok : Bool) (resps : List OpRespM) :
    txnRespMsgKH (GF := GF) r ⟨revHdr rev, ok, resps⟩ ⊢
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ ok ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      client.opRespsMsgK ps resps := by
  simp only [txnRespMsgKH]
  iintro ⟨%Hn, %h, %sl, %ps, HH, #Hh, #HS, #HR, #Hsl, Hrs⟩
  icases hdrFull_rev h rev $$ Hh with ⟨%Hhn, #Hrev⟩
  isplitr
  · ipureintro; exact Hn
  iexists h, sl, ps
  iframe HH Hrev HS HR Hsl Hrs
  ipureintro; exact Hhn

/-! ### The responses' wrappers -/

/-- **A `ResponseOp` wrapping a fresh `ResponseRange`** (its response's store `inner`, giving
`Q`). -/
theorem treeWp_wrapResponseRange (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponseRange.ty go!"ResponseRange" etcdserverpb.RangeResponse.ty inner) Φ := by
  iintro H
  unfold respWrap
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp_ResponseRange))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ r).dfractional_persist _ $$ HW with #HW
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imodintro
  iapply H $$ %p %w %r %Hnn HR HW Hr

/-- **A `ResponseOp` wrapping a fresh `ResponsePut`** (its response's store `inner`, giving
`Q`). -/
theorem treeWp_wrapResponsePut (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponsePut.ty go!"ResponsePut" etcdserverpb.PutResponse.ty inner) Φ := by
  iintro H
  unfold respWrap
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp_ResponsePut))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ r).dfractional_persist _ $$ HW with #HW
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imodintro
  iapply H $$ %p %w %r %Hnn HR HW Hr

/-- **A `ResponseOp` wrapping a fresh `ResponseDeleteRange`** (its response's store `inner`, giving
`Q`). -/
theorem treeWp_wrapResponseDeleteRange (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponseDeleteRange.ty go!"ResponseDeleteRange" etcdserverpb.DeleteRangeResponse.ty inner) Φ := by
  iintro H
  unfold respWrap
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp_ResponseDeleteRange))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ r).dfractional_persist _ $$ HW with #HW
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imodintro
  iapply H $$ %p %w %r %Hnn HR HW Hr

/-- **A `ResponseOp` wrapping a fresh `ResponseTxn`** (its response's store `inner`, giving
`Q`). -/
theorem treeWp_wrapResponseTxn (inner : VTree) (Q : Loc → IProp GF)
    (hin : ∀ Ψ : val → IProp GF, (∀ r : Loc, Q r -∗ Ψ #r) ⊢ treeWp inner Ψ) (Φ : val → IProp GF) :
    (∀ (p : Loc) (w : Loc) (r : Loc), ⌜p ≠ null⌝ -∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w : GoInterface) -∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r -∗ Q r -∗ Φ #p) ⊢
      treeWp (respWrap etcdserverpb.ResponseOp_ResponseTxn.ty go!"ResponseTxn" etcdserverpb.TxnResponse.ty inner) Φ := by
  iintro H
  unfold respWrap
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseOp_ResponseTxn))
  simp only [treeWp.eq_4, treeWpL.eq_2, treeWpL.eq_1]
  iapply hin
  iintro %r Hr
  isplitr
  · ipureintro; exact isPanic_intoVal r
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %w Hw
  icases typedPointsto_split _ _ _ $$ Hw with Hw
  simp only [TypedPointsto.typedPointstoDef]
  icases Hw with ⟨HW, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ r).dfractional_persist _ $$ HW with #HW
  imodintro
  repeat (isplitr; · ipureintro; first | trivial | exact isPanic_intoVal w)
  try simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imodintro
  iapply H $$ %p %w %r %Hnn HR HW Hr

/-! ### A transaction response's fields, and its responses -/

theorem opRespsMsgK_of_sepL2 : ∀ (ms : List OpRespM) (ps : List Loc),
    ([∗list] m;p ∈ ms;ps, client.opRespMsgK (GF := GF) p m) ⊢ client.opRespsMsgK ps ms
  | [], [] => by
    iintro -; unfold client.opRespsMsgK; itrivial
  | [], _ :: _ => by
    iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | m :: ms, p :: ps => by
    iintro ⟨H1, Hs⟩
    ihave H2 := opRespsMsgK_of_sepL2 ms ps $$ Hs
    simp only [client.opRespsMsgK]
    iframe H1 H2

/-- A responses' slice store: its responses' slice, each response's `client.opRespMsgK`. -/
def RespsWp (rs : List OpRespM) (bt : VTree) : Prop :=
  ∀ Φ : val → IProp GF,
    (∀ (xs : List Loc) (sl : GoSlice), ⌜xs.length < 2 ^ 63 ∧ (xs = [] → sl = slice.nil)⌝ -∗
      ([∗list] a;x ∈ rs;xs, client.opRespMsgK x a) -∗ sl ↦* xs -∗ ownSliceCap Loc sl (DFrac.own 1) -∗ Φ #sl) ⊢
      treeWp bt Φ

/-- **A transaction response's fields, stored.** -/
theorem treeWp_txnRespStrct (hdr : HdrM) (ok : Bool) (rs : List OpRespM) (rsT : VTree)
    (hR : RespsWp (GF := GF) rs rsT) (Φ : val → IProp GF) :
    (∀ x : etcdserverpb.TxnResponse, (∀ p : Loc, p ↦ x ={⊤}=∗ txnRespMsgKF p ⟨hdr, ok, rs⟩) -∗ Φ #x) ⊢
      treeWp (txnRespStrct hdr ok rsT) Φ := by
  iintro H
  simp only [txnRespStrct, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply (hR _)
  iintro %xs %sl %Hs Hrs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iapply H
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HH, HS, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HR with #HR
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hrs := opRespsMsgK_of_sepL2 rs xs $$ Hrs
  imodintro
  unfold txnRespMsgKF
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, xs
  iframe HH Hh HS HR Hsl Hrs

mutual
/-- **An operation's response, stored**, a nested transaction's recursively. -/
theorem treeWp_respOp : ∀ (m : OpRespM) (Φ : val → IProp GF),
    (∀ p : Loc, client.opRespMsgK p m -∗ Φ #p) ⊢ treeWp (respOpTree m) Φ
  | .range rev kvs more count, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponseRange _ (fun r => rangeRespMsgKF r ⟨revHdr rev, kvs, more, count⟩)
      (fun Ψ => treeWp_rangeRespP _ Ψ))
    iintro %p %w %r %Hnn #HR #HW Hr
    iapply H
    simp only [client.opRespMsgK]
    icases rangeRespMsgKF_rev r rev kvs more count $$ Hr with
      ⟨%Hrn, %h, %sl, %ps, HH, %Hhn, #Hrev, HK, Hsl, Hcap, Hkvs, HM, HC⟩
    isplitr
    · ipureintro; exact Hnn
    iexists w, r, h, sl, ps
    iframe HR HW HH Hrev HK Hsl Hcap Hkvs HM HC
    isplitr
    · ipureintro; exact Hrn
    ipureintro; exact Hhn
  | .put rev prev, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponsePut _ (fun r => putRespMsgKH r ⟨revHdr rev, prev⟩)
      (fun Ψ => treeWp_putRespP _ Ψ))
    iintro %p %w %r %Hnn #HR #HW Hr
    iapply H
    simp only [client.opRespMsgK]
    icases putRespMsgK_rev r rev prev $$ Hr with ⟨%Hrn, %h, %pk, HH, %Hhn, #Hrev, #HP, Hpk⟩
    isplitr
    · ipureintro; exact Hnn
    iexists w, r, h, pk
    iframe HR HW HH Hrev HP Hpk
    isplitr
    · ipureintro; exact Hrn
    ipureintro; exact Hhn
  | .delete rev n prevs, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponseDeleteRange _ (fun r => delRespMsgKH r ⟨revHdr rev, n, prevs⟩)
      (fun Ψ => treeWp_delRespP _ Ψ))
    iintro %p %w %r %Hnn #HR #HW Hr
    iapply H
    simp only [client.opRespMsgK]
    icases delRespMsgK_rev r rev n prevs $$ Hr with ⟨%Hrn, %h, %sl, %ps, HH, %Hhn, #Hrev, #HD, #HP, #Hsl, Hkvs⟩
    isplitr
    · ipureintro; exact Hnn
    iexists w, r
    iframe HR HW
    isplitr
    · ipureintro; exact Hrn
    iexists h, sl, ps
    iframe HH Hrev HD HP Hsl Hkvs
    ipureintro; exact Hhn
  | .txn rev ok resps, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponseTxn _ (fun r => txnRespMsgKH r ⟨revHdr rev, ok, resps⟩)
      (fun Ψ => by
        iintro HΨ
        iapply (treeWp_ptr_fupd (V := etcdserverpb.TxnResponse))
        iapply (treeWp_txnRespStrct (revHdr rev) ok resps _
          (fun Φ' => treeWp_sliceL (respOpsTree resps) resps (fun a x => client.opRespMsgK x a)
            (respOpsTree_length resps) (fun Ψ' => treeWpL_respOps resps [] Ψ') Φ'))
        iintro %x Hx
        iexists x
        isplitr
        · ipureintro; rfl
        iintro %q Hq
        imod Hx $$ Hq with HQ
        imod txnRespMsgKF_inner q _ $$ HQ with HQ
        imodintro
        iapply HΨ $$ HQ))
    iintro %p %w %r %Hnn #HR #HW Hr
    iapply H
    simp only [client.opRespMsgK]
    icases txnRespMsgK_rev r rev ok resps $$ Hr with ⟨%Hrn, %h, %sl, %ps, HH, %Hhn, #Hrev, #HS, #HRs, #Hsl, Hrs⟩
    isplitr
    · ipureintro; exact Hnn
    iexists w, r, h, sl, ps
    iframe HR HW HH Hrev HS HRs Hsl Hrs
    isplitr
    · ipureintro; exact Hrn
    ipureintro; exact Hhn

/-- **Responses, stored, in order.** -/
theorem treeWpL_respOps : ∀ (ms : List OpRespM) (acc : List val) (Ψ : List val → IProp GF),
    (∀ xs : List Loc, ([∗list] a;x ∈ ms;xs, client.opRespMsgK x a) -∗ Ψ (acc ++ xs.map fun x => #x)) ⊢
      treeWpL (respOpsTree ms) acc Ψ
  | [], acc, Ψ => by
    simp only [respOpsTree, treeWpL]
    iintro H
    ihave H := H $$ %([] : List Loc)
    simp only [List.map_nil, List.append_nil]
    iapply H
    iempintro
  | m :: ms, acc, Ψ => by
    simp only [respOpsTree, treeWpL]
    iintro HΨ
    iapply (treeWp_respOp m)
    iintro %x Hx
    isplitr
    · ipureintro; exact isPanic_intoVal x
    iapply (treeWpL_respOps ms (acc ++ [(#x)]) Ψ)
    iintro %xs Hxs
    ihave H := HΨ $$ %(x :: xs) [Hx Hxs]
    · iframe
    simp only [List.map_cons, List.append_assoc, List.singleton_append]
    iexact H
end

/-- **`pbTxnResponseLocalT`'s reply model is satisfiable.** -/
theorem pbTxnResponseLocalT_repSat : (pbTxnResponseLocalT (GF := GF)).RepSat := by
  refine ⟨⟨etcdserverpb.TxnResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.TxnResponse etcdserverpb.TxnResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.TxnResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.TxnResponse etcdserverpb.TxnResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro (m : TxnRespM)
    simp only [pbTxnResponseLocalT, pbTxnResponse, txnRespSend]
    iintro ⟨%t, Ht, -⟩
    rw [EtcdPb.txnRespRoC_eq]
    icases Ht with ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : TxnRespM)
  simp only [pbTxnResponseLocalT, pbTxnResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.TxnResponse)
    (ty := etcdserverpb.TxnResponse.ty) l x0)
  simp only [txnRespTree]
  iapply (treeWp_txnRespStrct m.hdr m.succeeded m.resps _
    (fun Φ' => treeWp_sliceL (respOpsTree m.resps) m.resps (fun a x => client.opRespMsgK x a)
      (respOpsTree_length m.resps) (fun Ψ' => treeWpL_respOps m.resps [] Ψ') Φ'))
  iintro %x Hx
  iexists x
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imod Hx $$ Hl with HQ
  iunfold txnRespMsgKF at HQ
  icases HQ with ⟨-, %h, %sl, %ps, HH, Hrest⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  iunfold client.txnRespMsgK
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe HH Hrest

/-! ## Registrations -/

/-- **`RangeRequest`'s registration** (stage A: the one model of the Go type `RangeRequest` as a
method's request).
**Its unknown fields** (#102 8004514291; the evidence accepted for `PutRequest`, `DeleteRangeRequest` and `TxnRequest`): the
received message's are well-formed (`recv`'s `EtcdPb.rangeReqRoC`). protobuf's decoder puts there exactly the bytes it parsed
and skipped as fields, copied into the message's own slice, which nothing writes afterwards
(`notes/axiom-review/marshalirr-uf-recv.md`); malformed ones are refused before any handler (tested:
`notes/axiom-review/string-unknown-fields.md`). `RangeRequest` has no message-typed field, so there is no deeper level. -/
axiom pbRangeRequestT_reg :
    grpcReqModelOf GF etcdserverpb.RangeRequest.ty = some (pbRangeRequestT (GF := GF))

/-- `pbRangeRequestT` may be used (registered). -/
theorem pbRangeRequestT_ok : grpcReqOk (pbRangeRequestT (GF := GF)) := .of_reg rfl pbRangeRequestT_reg

/-- **`DeleteRangeRequest`'s registration** (stage A: the one model of the Go type
`DeleteRangeRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbDeleteRangeRequestT_reg :
    grpcReqModelOf GF etcdserverpb.DeleteRangeRequest.ty = some (pbDeleteRangeRequestT (GF := GF))

/-- `pbDeleteRangeRequestT` may be used (registered). -/
theorem pbDeleteRangeRequestT_ok : grpcReqOk (pbDeleteRangeRequestT (GF := GF)) := .of_reg rfl pbDeleteRangeRequestT_reg

/-- **`CompactionRequest`'s registration** (stage A: the one model of the Go type
`CompactionRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbCompactionRequestT_reg :
    grpcReqModelOf GF etcdserverpb.CompactionRequest.ty = some (pbCompactionRequestT (GF := GF))

/-- `pbCompactionRequestT` may be used (registered). -/
theorem pbCompactionRequestT_ok : grpcReqOk (pbCompactionRequestT (GF := GF)) := .of_reg rfl pbCompactionRequestT_reg

end defs

end EtcdGrove
end Perennial
