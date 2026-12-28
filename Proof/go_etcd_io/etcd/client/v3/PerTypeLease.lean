/-
**Per-type instances: the Lease service's unary messages** (stage A, CP3): `LeaseGrantRequest`,
`LeaseRevokeRequest`, `LeaseTimeToLiveRequest`, `LeaseLeasesRequest` (`ReqSat`, `wireLen_ok`) and
`LeaseGrantResponse`, `LeaseRevokeResponse`, `LeaseTimeToLiveResponse`, `LeaseLeasesResponse`
(`RepSat`), with their registrations. Each instance is today's `ProtoMsg` (`InvLease.lean`,
`InvLeaseRead.lean`; `LeaseGrantRequest`'s and `LeaseRevokeRequest`'s the codec's, `LeaseRequestCodec.lean`) with its
normalizing store (`tree`).

The `LeaseTimeToLiveResponse` model carries the keys' contents (`LeaseTTLRespM.keys`, #81 (b), 2026-12-05), and
its store writes them, each a fresh byte slice. (Until then the model did not carry them and the store left `Keys`
`nil` whatever the sender's keys.) Since (b) the replies' `send` is the frozen message (`lease*RespSend`): a `RepSat`
frames it, and builds the field-wise `recv` from the store, as before.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-! ## `LeaseGrant` -/

/-- **`LeaseGrantRequest`'s model** (2026-12-23): `pbLeaseGrantRequestU`, the message held by its content through protobuf's instance
(sent owned, received owned), a proved codec, with its store. -/
def pbLeaseGrantRequestT : ProtoMsgT GF :=
  { pbLeaseGrantRequestU with }

theorem pbLeaseGrantRequestT_wireLen_ok :
    ∃ m, (pbLeaseGrantRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨(0, 0), by simp [pbLeaseGrantRequestT, pbLeaseGrantRequestU, pbLeaseGrantRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbLeaseGrantRequestT`'s request model is satisfiable.** -/
theorem pbLeaseGrantRequestT_reqSat : (pbLeaseGrantRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.LeaseGrantRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.LeaseGrantRequest etcdserverpb.LeaseGrantRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseGrantRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.LeaseGrantRequest etcdserverpb.LeaseGrantRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show leaseGrantReqSendU (GF := GF) null m ⊢ False
    unfold leaseGrantReqSendU
    simp only [pbLeaseGrantReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := leaseGrantReqOwnC_any null c $$ Hc
    unfold leaseGrantReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbLeaseGrantRequestT, pbLeaseGrantRequestU, pbLeaseGrantRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseGrantRequest) (ty := etcdserverpb.LeaseGrantRequest.ty) l (zero_val etcdserverpb.LeaseGrantRequest))
  simp only [leaseGrantReqTree, treeWp, treeWpL]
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
  ihave Hc := leaseGrantReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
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
  unfold leaseGrantReqRecvOwnU
  simp only [pbLeaseGrantReqO_ownC_eq]
  iexists _
  isplitl
  · iexact Hc
  ipureintro
  exact ⟨rfl, rfl, Nat.lt_of_le_of_lt (leaseGrantReqSize_le _ rfl) (by decide)⟩

/-- **`pbLeaseGrantResponse` with its store.** -/
def pbLeaseGrantResponseT : ProtoMsgT GF :=
  { pbLeaseGrantResponse with }

/-- **`pbLeaseGrantResponseT`'s reply model is satisfiable.** -/
theorem pbLeaseGrantResponseT_repSat : (pbLeaseGrantResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.LeaseGrantResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseGrantResponse
        etcdserverpb.LeaseGrantResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseGrantResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseGrantResponse
        etcdserverpb.LeaseGrantResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show leaseGrantRespSend (GF := GF) null m ⊢ False
    unfold leaseGrantRespSend EtcdPb.leaseGrantRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l (m : LeaseGrantRespM)
  show leaseGrantRespSend (GF := GF) ls m ∗ (∃ v : etcdserverpb.LeaseGrantResponse, l ↦ v) ⊢
    WP (storeInto etcdserverpb.LeaseGrantResponse.ty l (leaseGrantRespTree m)) {{ _v, leaseGrantRespSend ls m ∗ leaseGrantRespMsg l m }}
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseGrantResponse)
    (ty := etcdserverpb.LeaseGrantResponse.ty) l x0)
  simp only [leaseGrantRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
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
  icases Hl with ⟨-, HH, HI, HT, HE, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ m.id).dfractional_persist _ $$ HI with #HI
  imod (typedPointsto_dfractional (GF := GF) _ m.ttl).dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ m.err).dfractional_persist _ $$ HE with #HE
  imodintro
  iframe Hs
  unfold leaseGrantRespMsg
  isplitr
  · ipureintro; exact Hnn
  iexists h
  iframe HH Hh HI HT HE

/-! ## `LeaseRevoke` -/

/-- **`LeaseRevokeRequest`'s model** (2026-12-23): `pbLeaseRevokeRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbLeaseRevokeRequestT : ProtoMsgT GF :=
  { pbLeaseRevokeRequestU with }

theorem pbLeaseRevokeRequestT_wireLen_ok :
    ∃ m, (pbLeaseRevokeRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨(0 : w64), by simp [pbLeaseRevokeRequestT, pbLeaseRevokeRequestU, pbLeaseRevokeRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbLeaseRevokeRequestT`'s request model is satisfiable.** -/
theorem pbLeaseRevokeRequestT_reqSat : (pbLeaseRevokeRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.LeaseRevokeRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.LeaseRevokeRequest etcdserverpb.LeaseRevokeRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseRevokeRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.LeaseRevokeRequest etcdserverpb.LeaseRevokeRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show leaseRevokeReqSendU (GF := GF) null m ⊢ False
    unfold leaseRevokeReqSendU
    simp only [pbLeaseRevokeReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := leaseRevokeReqOwnC_any null c $$ Hc
    unfold leaseRevokeReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbLeaseRevokeRequestT, pbLeaseRevokeRequestU, pbLeaseRevokeRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseRevokeRequest) (ty := etcdserverpb.LeaseRevokeRequest.ty) l (zero_val etcdserverpb.LeaseRevokeRequest))
  simp only [leaseRevokeReqTree, treeWp, treeWpL]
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
  ihave Hc := leaseRevokeReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl ; iexact Hu
  imod ((show leaseRevokeReqOwnC l _ ⊢ |={⊤}=> leaseRevokeReqRoC l _ from leaseRevokeReqOwnC_freeze l _ ⊤)) $$ Hc with #Hc
  imodintro
  iframe Hs
  isplitl
  · try dsimp only
    unfold leaseRevokeReqRecvU
    simp only [pbLeaseRevokeReqC_roC]
    iexists _
    iframe Hc
    ipureintro
    exact ⟨rfl, rfl, Nat.lt_of_le_of_lt (leaseRevokeReqSize_le _ rfl) (by decide)⟩
  · ipureintro; trivial

/-- **`pbLeaseRevokeResponse` with its store.** -/
def pbLeaseRevokeResponseT : ProtoMsgT GF :=
  { pbLeaseRevokeResponse with }

/-- **`pbLeaseRevokeResponseT`'s reply model is satisfiable.** -/
theorem pbLeaseRevokeResponseT_repSat : (pbLeaseRevokeResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.LeaseRevokeResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseRevokeResponse
        etcdserverpb.LeaseRevokeResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseRevokeResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseRevokeResponse
        etcdserverpb.LeaseRevokeResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show leaseRevokeRespSend (GF := GF) null m ⊢ False
    unfold leaseRevokeRespSend EtcdPb.leaseRevokeRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l (m : LeaseRevokeRespM)
  show leaseRevokeRespSend (GF := GF) ls m ∗ (∃ v : etcdserverpb.LeaseRevokeResponse, l ↦ v) ⊢
    WP (storeInto etcdserverpb.LeaseRevokeResponse.ty l (leaseRevokeRespTree m)) {{ _v, leaseRevokeRespSend ls m ∗ leaseRevokeRespMsg l m }}
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseRevokeResponse)
    (ty := etcdserverpb.LeaseRevokeResponse.ty) l x0)
  simp only [leaseRevokeRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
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
  icases Hl with ⟨-, HH, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imodintro
  iframe Hs
  unfold leaseRevokeRespMsg
  isplitr
  · ipureintro; exact Hnn
  iexists h
  iframe HH Hh

/-! ## `LeaseTimeToLive` -/

/-- **`pbLeaseTimeToLiveRequest` with its store.** -/
def pbLeaseTimeToLiveRequestT : ProtoMsgT GF :=
  { pbLeaseTimeToLiveRequest with }

/-- **`pbLeaseTimeToLiveRequestT`'s request model is satisfiable.** -/
theorem pbLeaseTimeToLiveRequestT_reqSat : (pbLeaseTimeToLiveRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.LeaseTimeToLiveRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseTimeToLiveRequest
        etcdserverpb.LeaseTimeToLiveRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseTimeToLiveRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseTimeToLiveRequest
        etcdserverpb.LeaseTimeToLiveRequest.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseTimeToLiveRequest)
    (ty := etcdserverpb.LeaseTimeToLiveRequest.ty) l
    (zero_val etcdserverpb.LeaseTimeToLiveRequest))
  simp only [leaseTTLReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; exact ⟨by simp, Hu⟩
  imod (typedPointsto_dfractional (GF := GF) l _).dfractional_persist _ $$ Hl with #Hl
  imodintro
  isplitl
  · iexists _
    iframe Hl
    ipureintro; exact ⟨rfl, rfl⟩
  · ipureintro; trivial

theorem pbLeaseTimeToLiveRequestT_wireLen_ok :
    ∃ m, (pbLeaseTimeToLiveRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨(0, false), by simp [pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveRequest, wireSlack,
    grpcMsgMax]⟩

/-- **A key's store**: a fresh byte slice holding it (`nil` if empty), owned. -/
theorem treeWp_keyBytes (k : List w8) (Φ : val → IProp GF) :
    (∀ s : GoSlice, s ↦* k -∗ Φ #s) ⊢ treeWp (bytesTree go.byte k) Φ := by
  iintro H
  iapply treeWp_bytes
  iintro %s %_ Hs -
  iapply H $$ Hs

/-- **`pbLeaseTimeToLiveResponse` with its store.** -/
def pbLeaseTimeToLiveResponseT : ProtoMsgT GF :=
  { pbLeaseTimeToLiveResponse with }

/-- **`pbLeaseTimeToLiveResponseT`'s reply model is satisfiable.** -/
theorem pbLeaseTimeToLiveResponseT_repSat : (pbLeaseTimeToLiveResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.LeaseTimeToLiveResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseTimeToLiveResponse
        etcdserverpb.LeaseTimeToLiveResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseTimeToLiveResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseTimeToLiveResponse
        etcdserverpb.LeaseTimeToLiveResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show leaseTTLRespSend (GF := GF) null m ⊢ False
    unfold leaseTTLRespSend EtcdPb.leaseTTLRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l (m : LeaseTTLRespM)
  show leaseTTLRespSend (GF := GF) ls m ∗ (∃ v : etcdserverpb.LeaseTimeToLiveResponse, l ↦ v) ⊢
    WP (storeInto etcdserverpb.LeaseTimeToLiveResponse.ty l (leaseTTLRespTree m)) {{ _v, leaseTTLRespSend ls m ∗ leaseTTLRespMsg l m }}
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseTimeToLiveResponse)
    (ty := etcdserverpb.LeaseTimeToLiveResponse.ty) l x0)
  simp only [leaseTTLRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply (treeWp_sliceMap (V := GoSlice) (fun k => bytesTree go.byte k)
    (fun k s => iprop(s ↦* k)) (fun a Φ => treeWp_keyBytes a Φ))
  iintro %ss %ksl %Hss Hkb Hksl -
  isplitr
  · ipureintro; exact isPanic_intoVal ksl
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
  icases Hl with ⟨-, HH, HI, HT, HG, HK, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ m.id).dfractional_persist _ $$ HI with #HI
  imod (typedPointsto_dfractional (GF := GF) _ m.ttl).dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ m.grantedTtl).dfractional_persist _ $$ HG with #HG
  imod (typedPointsto_dfractional (GF := GF) _ ksl).dfractional_persist _ $$ HK with #HK
  ihave Hkb := (BigSepL2.bigSepL2_flip (Φ := fun _ (s : GoSlice) (k : List w8) => iprop(s ↦* k))).1 $$ Hkb
  icombine Hksl Hkb as Hk
  ihave Hk := leaseTTLKeys_persist ⊤ ksl ss m.keys $$ Hk
  imod Hk with ⟨#Hksl, #Hkb'⟩
  imodintro
  iframe Hs
  unfold leaseTTLRespMsg
  isplitr
  · ipureintro; exact Hnn
  iexists h, ksl, ss
  iframe HH Hh HI HT HG HK Hksl Hkb'

/-! ## `LeaseLeases` -/

/-- **`pbLeaseLeasesRequest` with its store.** -/
def pbLeaseLeasesRequestT : ProtoMsgT GF :=
  { pbLeaseLeasesRequest with }

/-- **`pbLeaseLeasesRequestT`'s request model is satisfiable.** -/
theorem pbLeaseLeasesRequestT_reqSat : (pbLeaseLeasesRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.LeaseLeasesRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseLeasesRequest
        etcdserverpb.LeaseLeasesRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseLeasesRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseLeasesRequest
        etcdserverpb.LeaseLeasesRequest.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbLeaseLeasesRequestT, pbLeaseLeasesRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbLeaseLeasesRequestT, pbLeaseLeasesRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseLeasesRequest)
    (ty := etcdserverpb.LeaseLeasesRequest.ty) l (zero_val etcdserverpb.LeaseLeasesRequest))
  simp only [leaseLeasesReqTree, treeWp, treeWpL]
  try simp [litBody, strctKes, kesσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  imodintro
  iframe Hs
  isplit <;> ipureintro <;> trivial

theorem pbLeaseLeasesRequestT_wireLen_ok :
    ∃ m, (pbLeaseLeasesRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨(), by simp [pbLeaseLeasesRequestT, pbLeaseLeasesRequest, wireSlack, grpcMsgMax]⟩

/-- **`pbLeaseLeasesResponse` with its store.** -/
def pbLeaseLeasesResponseT : ProtoMsgT GF :=
  { pbLeaseLeasesResponse with }

theorem treeWp_leaseStatus (id : w64) (Φ : val → IProp GF) :
    (∀ p : Loc, structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id -∗ Φ #p) ⊢
      treeWp (leaseStatusTree id) Φ := by
  iintro H
  unfold leaseStatusTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.LeaseStatus))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HI, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ id).dfractional_persist _ $$ HI with #HI
  imodintro
  iapply H
  iexact HI

theorem leasesIs_of_sepL2 (ids : List w64) (ps : List Loc) :
    ([∗list] id;p ∈ ids;ps, structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id : IProp GF) ⊢
      iprop(⌜ps.length = ids.length⌝ ∗
        [∗list] k ↦ p ∈ ps, ∃ id : w64, ⌜ids[k]? = some id⌝ ∗
          structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id) := by
  iintro #H
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  isplitr
  · ipureintro; exact Hl.symm
  have key : ∀ (k : Nat) (p : Loc), ps[k]? = some p →
      (iprop(□ [∗list] id;p ∈ ids;ps, structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id) :
        IProp GF) ⊢
        (iprop(∃ id : w64, ⌜ids[k]? = some id⌝ ∗
          structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id) : IProp GF) := by
    intro k p hp
    have hk : k < ids.length := by
      have := (List.getElem?_eq_some_iff.mp hp).1; omega
    obtain ⟨id, hid⟩ : ∃ id, ids[k]? = some id := ⟨ids[k], List.getElem?_eq_getElem hk⟩
    iintro #H
    iexists id
    isplitr
    · ipureintro; exact hid
    iapply (BigSepL2.bigSepL2_lookup hid hp) $$ H
  iapply (BigSepL.bigSepL_intro key)
  imodintro
  iexact H

/-- **`pbLeaseLeasesResponseT`'s reply model is satisfiable.** -/
theorem pbLeaseLeasesResponseT_repSat : (pbLeaseLeasesResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.LeaseLeasesResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseLeasesResponse
        etcdserverpb.LeaseLeasesResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.LeaseLeasesResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.LeaseLeasesResponse
        etcdserverpb.LeaseLeasesResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show leaseLeasesRespSend (GF := GF) null m ⊢ False
    unfold leaseLeasesRespSend EtcdPb.leaseLeasesRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l (m : LeaseLeasesRespM)
  show leaseLeasesRespSend (GF := GF) ls m ∗ (∃ v : etcdserverpb.LeaseLeasesResponse, l ↦ v) ⊢
    WP (storeInto etcdserverpb.LeaseLeasesResponse.ty l (leaseLeasesRespTree m)) {{ _v, leaseLeasesRespSend ls m ∗ leaseLeasesRespMsg l m }}
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.LeaseLeasesResponse)
    (ty := etcdserverpb.LeaseLeasesResponse.ty) l x0)
  simp only [leaseLeasesRespTree, treeWp, treeWpL]
  iapply treeWp_hdr
  iintro %h Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply (treeWp_sliceMap (V := Loc) leaseStatusTree
    (fun id p => iprop(structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id))
    (fun a Φ => treeWp_leaseStatus a Φ))
  iintro %ps %sl %Hps Hids Hsl -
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
  icases Hl with ⟨-, HH, HL, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HL with #HL
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave ⟨%Hlen, #Hids⟩ := leasesIs_of_sepL2 m.ids ps $$ Hids
  imodintro
  iframe Hs
  unfold leaseLeasesRespMsg
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe HH Hh HL Hsl Hids
  ipureintro; exact Hlen

/-! ## Registrations -/

/-- **`LeaseGrantRequest`'s registration** (stage A: the one model of the Go type
`LeaseGrantRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbLeaseGrantRequestT_reg :
    grpcReqModelOf GF etcdserverpb.LeaseGrantRequest.ty = some (pbLeaseGrantRequestT (GF := GF))

/-- `pbLeaseGrantRequestT` may be used (registered). -/
theorem pbLeaseGrantRequestT_ok : grpcReqOk (pbLeaseGrantRequestT (GF := GF)) := .of_reg rfl pbLeaseGrantRequestT_reg

/-- **`LeaseGrantResponse`'s registration** (stage A: the one model of the Go type
`LeaseGrantResponse` as a method's reply). -/
axiom pbLeaseGrantResponseT_reg :
    grpcRepModelOf GF etcdserverpb.LeaseGrantResponse.ty = some (pbLeaseGrantResponseT (GF := GF))

/-- `pbLeaseGrantResponseT` may be used (registered). -/
theorem pbLeaseGrantResponseT_ok : grpcRepOk (pbLeaseGrantResponseT (GF := GF)) := .of_reg rfl pbLeaseGrantResponseT_reg

/-- **`LeaseRevokeRequest`'s registration** (stage A: the one model of the Go type
`LeaseRevokeRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbLeaseRevokeRequestT_reg :
    grpcReqModelOf GF etcdserverpb.LeaseRevokeRequest.ty = some (pbLeaseRevokeRequestT (GF := GF))

/-- `pbLeaseRevokeRequestT` may be used (registered). -/
theorem pbLeaseRevokeRequestT_ok : grpcReqOk (pbLeaseRevokeRequestT (GF := GF)) := .of_reg rfl pbLeaseRevokeRequestT_reg

/-- **`LeaseRevokeResponse`'s registration** (stage A: the one model of the Go type
`LeaseRevokeResponse` as a method's reply). -/
axiom pbLeaseRevokeResponseT_reg :
    grpcRepModelOf GF etcdserverpb.LeaseRevokeResponse.ty =
      some (pbLeaseRevokeResponseT (GF := GF))

/-- `pbLeaseRevokeResponseT` may be used (registered). -/
theorem pbLeaseRevokeResponseT_ok : grpcRepOk (pbLeaseRevokeResponseT (GF := GF)) := .of_reg rfl pbLeaseRevokeResponseT_reg

/-- **`LeaseTimeToLiveRequest`'s registration** (stage A: the one model of the Go type
`LeaseTimeToLiveRequest` as a method's request). -/
axiom pbLeaseTimeToLiveRequestT_reg :
    grpcReqModelOf GF etcdserverpb.LeaseTimeToLiveRequest.ty =
      some (pbLeaseTimeToLiveRequestT (GF := GF))

/-- `pbLeaseTimeToLiveRequestT` may be used (registered). -/
theorem pbLeaseTimeToLiveRequestT_ok : grpcReqOk (pbLeaseTimeToLiveRequestT (GF := GF)) := .of_reg rfl pbLeaseTimeToLiveRequestT_reg

/-- **`LeaseTimeToLiveResponse`'s registration** (stage A: the one model of the Go type
`LeaseTimeToLiveResponse` as a method's reply). -/
axiom pbLeaseTimeToLiveResponseT_reg :
    grpcRepModelOf GF etcdserverpb.LeaseTimeToLiveResponse.ty =
      some (pbLeaseTimeToLiveResponseT (GF := GF))

/-- `pbLeaseTimeToLiveResponseT` may be used (registered). -/
theorem pbLeaseTimeToLiveResponseT_ok : grpcRepOk (pbLeaseTimeToLiveResponseT (GF := GF)) := .of_reg rfl pbLeaseTimeToLiveResponseT_reg

/-- **`LeaseLeasesRequest`'s registration** (stage A: the one model of the Go type
`LeaseLeasesRequest` as a method's request). -/
axiom pbLeaseLeasesRequestT_reg :
    grpcReqModelOf GF etcdserverpb.LeaseLeasesRequest.ty = some (pbLeaseLeasesRequestT (GF := GF))

/-- `pbLeaseLeasesRequestT` may be used (registered). -/
theorem pbLeaseLeasesRequestT_ok : grpcReqOk (pbLeaseLeasesRequestT (GF := GF)) := .of_reg rfl pbLeaseLeasesRequestT_reg

/-- **`LeaseLeasesResponse`'s registration** (stage A: the one model of the Go type
`LeaseLeasesResponse` as a method's reply). -/
axiom pbLeaseLeasesResponseT_reg :
    grpcRepModelOf GF etcdserverpb.LeaseLeasesResponse.ty =
      some (pbLeaseLeasesResponseT (GF := GF))

/-- `pbLeaseLeasesResponseT` may be used (registered). -/
theorem pbLeaseLeasesResponseT_ok : grpcRepOk (pbLeaseLeasesResponseT (GF := GF)) := .of_reg rfl pbLeaseLeasesResponseT_reg

end defs

end EtcdGrove
end Perennial
