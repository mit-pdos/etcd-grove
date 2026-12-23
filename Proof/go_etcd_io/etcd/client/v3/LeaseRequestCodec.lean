/-
**The Lease service's request models as protobuf's codec** (#81 K-a2, step S6, 2026-12-04; the template
`wrapperspb/StringValueCodec.lean`): `pbLeaseGrantRequest`, `pbLeaseRevokeRequest`,
`pbLeaseTimeToLiveRequest`, `pbLeaseLeasesRequest` (`InvLease.lean`, `InvLeaseRead.lean`) restated over their
protobuf instances (`etcdserverpb/PbLease*Request.lean`), with the bridge `CodecAtE` of each.

- `send` (every one): an owned message, the instance's `ownC`, at a content `toM` reads as the model, with no
  unknown fields. The old `send` gives it (`*_send_sendU`: a literal's nil unknown fields hold `[]`).
- `recv`, two shapes:
  * **frozen** (Revoke, Leases): `∃ c, roC l c ∗ ⌜toM c = m⌝`, the decoded message frozen by the instance's
    freeze law (a hypothesis, `*FreezeLaw`, #37's); `recvOwn` `True` as before. The new `recv` gives the old
    one (`*_recvU_recv`: the frozen cells).
  * **owned** (Grant, TimeToLive): `recv` only `⌜l ≠ null⌝`, and `recvOwn` the instance's `ownC` at a content
    `toM` reads as the model (no freeze law). Grant's old model holds its `ID` field owned (`recvOwn`: the
    server writes a fresh id there), which a frozen message cannot give; TimeToLive's old `recv` holds the
    whole struct `↦□` (`LeaseServer.LeaseTimeToLive` reads it whole), which the frozen message (its hidden
    fields in protobuf's invariant) cannot give either. Both old shapes follow from the owned message
    after an update (`*_recvU_recv`: the struct split, the read-only fields persisted).
- `enc` (heap-free): `wireEncRel toM (ufWire ∧ uf = [])` of the instance's pure encoder; these types always
  marshal (no string field), and their `wireLen` (`wireSlack`) bounds every content without unknown fields.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesRequest
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- A 64-bit varint is at most 10 bytes. -/
theorem leaseReqCodec_varint_le (v : w64) : varintSize (uint.nat v) ≤ 10 :=
  varintSize_le_of_lt128 9 _
    (Nat.lt_of_lt_of_le (by word : uint.nat v < 2 ^ 64) (by decide : (2 : Nat) ^ 64 ≤ 128 ^ (9 + 1)))

/-! ## The models read off the contents, and the wire's encodings (heap-free) -/

/-- A `LeaseGrantRequest` content's model: `(TTL, ID)`. -/
def leaseGrantReqToM (c : LeaseGrantReqC) : w64 × w64 := (c.ttl, c.id)
/-- A `LeaseRevokeRequest` content's model: its `ID`. -/
def leaseRevokeReqToM (c : LeaseRevokeReqC) : w64 := c.id
/-- A `LeaseTimeToLiveRequest` content's model: `(ID, Keys)`. -/
def leaseTTLReqToM (c : LeaseTTLReqC) : w64 × Bool := (c.id, c.keys)
/-- A `LeaseLeasesRequest` content's model: nothing. -/
def leaseLeasesReqToM (_ : LeaseLeasesReqC) : Unit := ()

/-- **The encodings of a lease-grant request** (heap-free). -/
def leaseGrantReqEncU : w64 × w64 → List w8 → Prop :=
  wireEncRel leaseGrantReqToM (fun c => ufWire leaseGrantReqSchema c.uf ∧ c.uf = []) leaseGrantReqEnc
/-- **The encodings of a lease-revoke request** (heap-free). -/
def leaseRevokeReqEncU : w64 → List w8 → Prop :=
  wireEncRel leaseRevokeReqToM (fun c => ufWire leaseRevokeReqSchema c.uf ∧ c.uf = []) leaseRevokeReqEnc
/-- **The encodings of a lease time-to-live request** (heap-free). -/
def leaseTTLReqEncU : w64 × Bool → List w8 → Prop :=
  wireEncRel leaseTTLReqToM (fun c => ufWire leaseTTLReqSchema c.uf ∧ c.uf = []) leaseTTLReqEnc
/-- **The encodings of a lease-list request** (heap-free). -/
def leaseLeasesReqEncU : Unit → List w8 → Prop :=
  wireEncRel leaseLeasesReqToM (fun c => ufWire leaseLeasesReqSchema c.uf ∧ c.uf = []) leaseLeasesReqEnc

theorem leaseGrantReqSize_le (c : LeaseGrantReqC) (h : c.uf = []) : leaseGrantReqSize c ≤ wireSlack := by
  have h1 := leaseReqCodec_varint_le c.ttl
  have h2 := leaseReqCodec_varint_le c.id
  unfold leaseGrantReqSize wireSlack
  rw [h]
  simp only [List.length_nil]
  split <;> split <;> omega

theorem leaseRevokeReqSize_le (c : LeaseRevokeReqC) (h : c.uf = []) : leaseRevokeReqSize c ≤ wireSlack := by
  have h1 := leaseReqCodec_varint_le c.id
  unfold leaseRevokeReqSize wireSlack
  rw [h]
  simp only [List.length_nil]
  split <;> omega

theorem leaseTTLReqSize_le (c : LeaseTTLReqC) (h : c.uf = []) : leaseTTLReqSize c ≤ wireSlack := by
  have h1 := leaseReqCodec_varint_le c.id
  unfold leaseTTLReqSize wireSlack
  rw [h]
  simp only [List.length_nil]
  split <;> split <;> omega

theorem leaseLeasesReqSize_le (c : LeaseLeasesReqC) (h : c.uf = []) : leaseLeasesReqSize c ≤ wireSlack := by
  unfold leaseLeasesReqSize wireSlack
  rw [h]
  simp only [List.length_nil]
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbLeaseGrantReqO_ownC_eq : (pbLeaseGrantReqO (GF := GF)).ownC = leaseGrantReqOwnC := rfl
theorem pbLeaseRevokeReqO_ownC_eq : (pbLeaseRevokeReqO (GF := GF)).ownC = leaseRevokeReqOwnC := rfl
theorem pbLeaseTTLReqO_ownC_eq : (pbLeaseTTLReqO (GF := GF)).ownC = leaseTTLReqOwnC := rfl
theorem pbLeaseLeasesReqO_ownC_eq : (pbLeaseLeasesReqO (GF := GF)).ownC = leaseLeasesReqOwnC := rfl

theorem pbHeld_leaseGrantReq_own (l : Loc) (c : LeaseGrantReqC) :
    pbHeld (pbLeaseGrantReqC (GF := GF)) pbLeaseGrantReqO PbHold.own l c = leaseGrantReqOwnC l c := rfl
theorem pbHeld_leaseRevokeReq_own (l : Loc) (c : LeaseRevokeReqC) :
    pbHeld (pbLeaseRevokeReqC (GF := GF)) pbLeaseRevokeReqO PbHold.own l c = leaseRevokeReqOwnC l c := rfl
theorem pbHeld_leaseTTLReq_own (l : Loc) (c : LeaseTTLReqC) :
    pbHeld (pbLeaseTTLReqC (GF := GF)) pbLeaseTTLReqO PbHold.own l c = leaseTTLReqOwnC l c := rfl
theorem pbHeld_leaseLeasesReq_own (l : Loc) (c : LeaseLeasesReqC) :
    pbHeld (pbLeaseLeasesReqC (GF := GF)) pbLeaseLeasesReqO PbHold.own l c = leaseLeasesReqOwnC l c := rfl

open Iris.ProofMode in
theorem leaseGrantReqOwnC_nn (l : Loc) (c : LeaseGrantReqC) :
    leaseGrantReqOwnC (GF := GF) l c ⊢ leaseGrantReqOwnC l c ∗ ⌜l ≠ null⌝ := by
  unfold leaseGrantReqOwnC leaseGrantReqOwnAt
  iintro ⟨%sc, %v, Hl, Hv, %Hs⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  isplitl
  · iexists sc, v
    isplitl [Hl]
    · iexact Hl
    isplitl [Hv]
    · iexact Hv
    · ipureintro; exact Hs
  · ipureintro; exact Hnn

open Iris.ProofMode in
theorem leaseTTLReqOwnC_nn (l : Loc) (c : LeaseTTLReqC) :
    leaseTTLReqOwnC (GF := GF) l c ⊢ leaseTTLReqOwnC l c ∗ ⌜l ≠ null⌝ := by
  unfold leaseTTLReqOwnC leaseTTLReqOwnAt
  iintro ⟨%sc, %v, Hl, Hv, %Hs⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  isplitl
  · iexists sc, v
    isplitl [Hl]
    · iexact Hl
    isplitl [Hv]
    · iexact Hv
    · ipureintro; exact Hs
  · ipureintro; exact Hnn

/-! ## `LeaseGrant` (owned `recv`) -/

/-- **A sender's `*LeaseGrantRequest` holding `m`** (restated): owned, no unknown fields. -/
def leaseGrantReqSendU (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : LeaseGrantReqC, (pbLeaseGrantReqO (GF := GF)).ownC l c ∗ ⌜leaseGrantReqToM c = m ∧ c.uf = []⌝)

/-- **A received `*LeaseGrantRequest`** (restated): not `null`; the message itself is `recvOwn`'s. -/
def leaseGrantReqRecvU (l : Loc) (_ : w64 × w64) : IProp GF := iprop(⌜l ≠ null⌝)

/-- **What the receiver owns of a received `*LeaseGrantRequest` holding `m`** (restated): the whole
message, owned (the server writes its `ID`), no unknown fields, its encoding below grpc's. -/
def leaseGrantReqRecvOwnU (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : LeaseGrantReqC, (pbLeaseGrantReqO (GF := GF)).ownC l c ∗
    ⌜leaseGrantReqToM c = m ∧ c.uf = [] ∧ leaseGrantReqSize c < grpcMsgMax⌝)

/-- **`pbLeaseGrantRequest` restated over the instance.** -/
def pbLeaseGrantRequestU : ProtoMsg GF :=
  { pbLeaseGrantRequest with send := leaseGrantReqSendU, recv := leaseGrantReqRecvU,
                             recv_persistent := fun _ _ => by unfold leaseGrantReqRecvU; infer_instance,
                             recvOwn := leaseGrantReqRecvOwnU }

theorem pbLeaseGrantRequestU_send : (pbLeaseGrantRequestU (GF := GF)).send = leaseGrantReqSendU := rfl

open Iris.ProofMode in
/-- **The old `send` gives the restated one.** -/
theorem leaseGrantReq_send_sendU (l : Loc) (m : w64 × w64) :
    (pbLeaseGrantRequest (GF := GF)).send l m ⊢ leaseGrantReqSendU l m := by
  simp only [pbLeaseGrantRequest]
  unfold leaseGrantReqSendU
  simp only [pbLeaseGrantReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨rfl, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.TTL', v.ID', []⟩ : LeaseGrantReqC)
  isplitl [Hl Hu]
  · iapply (leaseGrantReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `recv` and `recvOwn` give the old ones** (after an update: the `TTL` cell persisted). -/
theorem leaseGrantReq_recvU_recv (l : Loc) (m : w64 × w64) :
    leaseGrantReqRecvU (GF := GF) l m ∗ leaseGrantReqRecvOwnU l m ⊢
      |={⊤}=> (pbLeaseGrantRequest (GF := GF)).recv l m ∗ (pbLeaseGrantRequest (GF := GF)).recvOwn l m := by
  simp only [pbLeaseGrantRequest]
  unfold leaseGrantReqRecvU leaseGrantReqRecvOwnU
  simp only [pbLeaseGrantReqO_ownC_eq]
  unfold leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV
  iintro ⟨%Hnn, %c, ⟨%sc, %v, Hl, ⟨⟨%du, Hus⟩, %Hv⟩, -⟩, %Hm⟩
  obtain ⟨h1, h2, -⟩ := Hv
  obtain ⟨rfl, -, -⟩ := Hm
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HT, HI, HU, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ v.TTL').dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HU with #HU
  imod ownSlice_persist _ _ _ $$ Hus with #Hus
  imodintro
  simp only [leaseGrantReqToM]
  rw [← h1, ← h2]
  isplitr
  · isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexact HT
    iexists c.uf
    unfold EtcdPb.pbUfRo
    iexists v.unknownFields'
    iframe HU Hus
  · iexact HI

open Iris.ProofMode in
/-- **The lease-grant request model, restated, is protobuf's codec at `pbLeaseGrantReqC`.** -/
theorem pbLeaseGrantRequestU_codecAt :
    (pbLeaseGrantRequestU (GF := GF)).CodecAtE leaseGrantReqEncU pbLeaseGrantReqC pbLeaseGrantReqO
      leaseGrantReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseGrantReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbLeaseGrantRequestU_send]
    unfold leaseGrantReqSendU
    simp only [pbLeaseGrantReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_leaseGrantReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun _ => leaseGrantReqSize_le c huf⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseGrantRequest)) ⊢ leaseGrantReqAny l
    unfold leaseGrantReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ huniq henc
    obtain ⟨c', -, ⟨hu', huf⟩, heq⟩ := henc
    obtain rfl : c' = c := huniq c' trivial ((pbLeaseGrantReqC_ufValid c').2 hu') heq.symm
    have hsz : leaseGrantReqSize c' < grpcMsgMax := Nat.lt_of_le_of_lt (leaseGrantReqSize_le c' huf) (by decide)
    change leaseGrantReqOwnC l c' ⊢
      |={⊤}=> leaseGrantReqRecvU l (leaseGrantReqToM c') ∗ leaseGrantReqRecvOwnU l (leaseGrantReqToM c')
    iintro H
    icases leaseGrantReqOwnC_nn l c' $$ H with ⟨H, %Hnn⟩
    imodintro
    unfold leaseGrantReqRecvU leaseGrantReqRecvOwnU
    simp only [pbLeaseGrantReqO_ownC_eq]
    isplitr
    · ipureintro; exact Hnn
    · iexists c'
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hsz⟩

/-! ## `LeaseRevoke` (frozen `recv`) -/

/-- **A sender's `*LeaseRevokeRequest` holding `m`** (restated): owned, no unknown fields. -/
def leaseRevokeReqSendU (l : Loc) (m : w64) : IProp GF :=
  iprop(∃ c : LeaseRevokeReqC, (pbLeaseRevokeReqO (GF := GF)).ownC l c ∗ ⌜leaseRevokeReqToM c = m ∧ c.uf = []⌝)

/-- **A received `*LeaseRevokeRequest` holding `m`** (restated): frozen, no unknown fields, its encoding below grpc's. -/
def leaseRevokeReqRecvU (l : Loc) (m : w64) : IProp GF :=
  iprop(∃ c : LeaseRevokeReqC, (pbLeaseRevokeReqC (GF := GF)).data.roC l c ∗
    ⌜leaseRevokeReqToM c = m ∧ c.uf = [] ∧ leaseRevokeReqSize c < grpcMsgMax⌝)

instance leaseRevokeReqRecvU_persistent (l : Loc) (m : w64) :
    Persistent (leaseRevokeReqRecvU (GF := GF) l m) := by
  unfold leaseRevokeReqRecvU; simp only [pbLeaseRevokeReqC_roC]; infer_instance

/-- **`pbLeaseRevokeRequest` restated over the instance.** -/
def pbLeaseRevokeRequestU : ProtoMsg GF :=
  { pbLeaseRevokeRequest with send := leaseRevokeReqSendU, recv := leaseRevokeReqRecvU,
                              recv_persistent := fun l m => leaseRevokeReqRecvU_persistent l m }

theorem pbLeaseRevokeRequestU_send : (pbLeaseRevokeRequestU (GF := GF)).send = leaseRevokeReqSendU := rfl

/-- **`LeaseRevokeRequest`'s freeze law** (#37's, to come): a hypothesis of the bridge until it lands. -/
abbrev leaseRevokeReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : LeaseRevokeReqC),
    (pbLeaseRevokeReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbLeaseRevokeReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The old `send` gives the restated one.** -/
theorem leaseRevokeReq_send_sendU (l : Loc) (m : w64) :
    (pbLeaseRevokeRequest (GF := GF)).send l m ⊢ leaseRevokeReqSendU l m := by
  simp only [pbLeaseRevokeRequest]
  unfold leaseRevokeReqSendU
  simp only [pbLeaseRevokeReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨rfl, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.ID', []⟩ : LeaseRevokeReqC)
  isplitl [Hl Hu]
  · iapply (leaseRevokeReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `recv` gives the old one** (the frozen `ID` cell). -/
theorem leaseRevokeReq_recvU_recv (l : Loc) (m : w64) :
    leaseRevokeReqRecvU (GF := GF) l m ⊢ (pbLeaseRevokeRequest (GF := GF)).recv l m := by
  simp only [pbLeaseRevokeRequest]
  unfold leaseRevokeReqRecvU
  simp only [pbLeaseRevokeReqC_roC]
  unfold leaseRevokeReqRoC leaseRevokeReqCells leaseRevokeReqFields
  iintro ⟨%c, ⟨%Hnn, #Hc, #Hm', -⟩, %Hm⟩
  obtain ⟨rfl, -, -⟩ := Hm
  simp only [leaseRevokeReqToM]
  iunfold pbMsg at Hm'
  icases Hm' with ⟨-, #Hu, -⟩
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexact Hc
  iexists c.uf
  unfold EtcdPb.pbUfRo
  iexact Hu

open Iris.ProofMode in
/-- **The lease-revoke request model, restated, is protobuf's codec at `pbLeaseRevokeReqC`** (given the
instance's freeze law). -/
theorem pbLeaseRevokeRequestU_codecAt (hfz : leaseRevokeReqFreezeLaw (GF := GF)) :
    (pbLeaseRevokeRequestU (GF := GF)).CodecAtE leaseRevokeReqEncU pbLeaseRevokeReqC pbLeaseRevokeReqO
      leaseRevokeReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseRevokeReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbLeaseRevokeRequestU_send]
    unfold leaseRevokeReqSendU
    simp only [pbLeaseRevokeReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_leaseRevokeReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun _ => leaseRevokeReqSize_le c huf⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeRequest)) ⊢ leaseRevokeReqAny l
    unfold leaseRevokeReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ huniq henc
    obtain ⟨c', -, ⟨hu', huf⟩, heq⟩ := henc
    obtain rfl : c' = c := huniq c' trivial ((pbLeaseRevokeReqC_ufValid c').2 hu') heq.symm
    have hsz : leaseRevokeReqSize c' < grpcMsgMax := Nat.lt_of_le_of_lt (leaseRevokeReqSize_le c' huf) (by decide)
    have hfz' : leaseRevokeReqOwnC l c' ⊢ |={⊤}=> leaseRevokeReqRoC l c' := hfz l c'
    change leaseRevokeReqOwnC l c' ⊢ |={⊤}=> leaseRevokeReqRecvU l (leaseRevokeReqToM c') ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold leaseRevokeReqRecvU
      simp only [pbLeaseRevokeReqC_roC]
      iexists c'
      isplitl [Hr]
      · iexact Hr
      · ipureintro; exact ⟨rfl, huf, hsz⟩
    · ipureintro; trivial

/-! ## `LeaseTimeToLive` (owned `recv`) -/

/-- **A sender's `*LeaseTimeToLiveRequest` holding `m`** (restated): owned, no unknown fields. -/
def leaseTTLReqSendU (l : Loc) (m : w64 × Bool) : IProp GF :=
  iprop(∃ c : LeaseTTLReqC, (pbLeaseTTLReqO (GF := GF)).ownC l c ∗ ⌜leaseTTLReqToM c = m ∧ c.uf = []⌝)

/-- **A received `*LeaseTimeToLiveRequest`** (restated): not `null`; the message itself is `recvOwn`'s. -/
def leaseTTLReqRecvU (l : Loc) (_ : w64 × Bool) : IProp GF := iprop(⌜l ≠ null⌝)

/-- **What the receiver owns of a received `*LeaseTimeToLiveRequest` holding `m`** (restated): the whole
message, owned. -/
def leaseTTLReqRecvOwnU (l : Loc) (m : w64 × Bool) : IProp GF :=
  iprop(∃ c : LeaseTTLReqC, (pbLeaseTTLReqO (GF := GF)).ownC l c ∗ ⌜leaseTTLReqToM c = m⌝)

/-- **`pbLeaseTimeToLiveRequest` restated over the instance.** -/
def pbLeaseTimeToLiveRequestU : ProtoMsg GF :=
  { pbLeaseTimeToLiveRequest with send := leaseTTLReqSendU, recv := leaseTTLReqRecvU,
                                  recv_persistent := fun _ _ => by unfold leaseTTLReqRecvU; infer_instance,
                                  recvOwn := leaseTTLReqRecvOwnU }

theorem pbLeaseTimeToLiveRequestU_send :
    (pbLeaseTimeToLiveRequestU (GF := GF)).send = leaseTTLReqSendU := rfl

open Iris.ProofMode in
/-- **The old `send` gives the restated one.** -/
theorem leaseTTLReq_send_sendU (l : Loc) (m : w64 × Bool) :
    (pbLeaseTimeToLiveRequest (GF := GF)).send l m ⊢ leaseTTLReqSendU l m := by
  simp only [pbLeaseTimeToLiveRequest]
  unfold leaseTTLReqSendU
  simp only [pbLeaseTTLReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨rfl, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.ID', v.Keys', []⟩ : LeaseTTLReqC)
  isplitl [Hl Hu]
  · iapply (leaseTTLReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `recv` and `recvOwn` give the old ones** (after an update: the whole struct persisted, as
the old model's `↦□`). -/
theorem leaseTTLReq_recvU_recv (l : Loc) (m : w64 × Bool) :
    leaseTTLReqRecvU (GF := GF) l m ∗ leaseTTLReqRecvOwnU l m ⊢
      |={⊤}=> (pbLeaseTimeToLiveRequest (GF := GF)).recv l m ∗
        (pbLeaseTimeToLiveRequest (GF := GF)).recvOwn l m := by
  simp only [pbLeaseTimeToLiveRequest]
  unfold leaseTTLReqRecvU leaseTTLReqRecvOwnU
  simp only [pbLeaseTTLReqO_ownC_eq]
  unfold leaseTTLReqOwnC leaseTTLReqOwnAt leaseTTLReqOwnV
  iintro ⟨-, %c, ⟨%sc, %v, Hl, ⟨-, %Hv⟩, -⟩, %Hm⟩
  obtain ⟨h1, h2, -⟩ := Hv
  subst Hm
  imod (typedPointsto_dfractional (GF := GF) l v).dfractional_persist _ $$ Hl with #Hl
  imodintro
  isplitl
  · iexists v
    isplitl
    · iexact Hl
    · ipureintro; simp only [leaseTTLReqToM]; rw [h1, h2]
  · ipureintro; trivial

open Iris.ProofMode in
/-- **The lease time-to-live request model, restated, is protobuf's codec at `pbLeaseTTLReqC`.** -/
theorem pbLeaseTimeToLiveRequestU_codecAt :
    (pbLeaseTimeToLiveRequestU (GF := GF)).CodecAtE leaseTTLReqEncU pbLeaseTTLReqC pbLeaseTTLReqO
      leaseTTLReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨huf, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseTTLReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbLeaseTimeToLiveRequestU_send]
    unfold leaseTTLReqSendU
    simp only [pbLeaseTTLReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_leaseTTLReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun _ => leaseTTLReqSize_le c huf⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveRequest)) ⊢ leaseTTLReqAny l
    unfold leaseTTLReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    change leaseTTLReqOwnC l c ⊢
      |={⊤}=> leaseTTLReqRecvU l (leaseTTLReqToM c) ∗ leaseTTLReqRecvOwnU l (leaseTTLReqToM c)
    iintro H
    icases leaseTTLReqOwnC_nn l c $$ H with ⟨H, %Hnn⟩
    imodintro
    unfold leaseTTLReqRecvU leaseTTLReqRecvOwnU
    simp only [pbLeaseTTLReqO_ownC_eq]
    isplitr
    · ipureintro; exact Hnn
    · iexists c
      isplitl [H]
      · iexact H
      · ipureintro; rfl

/-! ## `LeaseLeases` (frozen `recv`) -/

/-- **A sender's `*LeaseLeasesRequest`** (restated): owned, no unknown fields. -/
def leaseLeasesReqSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : LeaseLeasesReqC, (pbLeaseLeasesReqO (GF := GF)).ownC l c ∗ ⌜c.uf = []⌝)

/-- **A received `*LeaseLeasesRequest`** (restated): frozen. -/
def leaseLeasesReqRecvU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : LeaseLeasesReqC, (pbLeaseLeasesReqC (GF := GF)).data.roC l c)

instance leaseLeasesReqRecvU_persistent (l : Loc) (m : Unit) :
    Persistent (leaseLeasesReqRecvU (GF := GF) l m) := by
  unfold leaseLeasesReqRecvU; simp only [pbLeaseLeasesReqC_roC]; infer_instance

/-- **`pbLeaseLeasesRequest` restated over the instance.** -/
def pbLeaseLeasesRequestU : ProtoMsg GF :=
  { pbLeaseLeasesRequest with send := leaseLeasesReqSendU, recv := leaseLeasesReqRecvU,
                              recv_persistent := fun l m => leaseLeasesReqRecvU_persistent l m }

theorem pbLeaseLeasesRequestU_send : (pbLeaseLeasesRequestU (GF := GF)).send = leaseLeasesReqSendU := rfl

/-- **`LeaseLeasesRequest`'s freeze law** (#37's, to come): a hypothesis of the bridge until it lands. -/
abbrev leaseLeasesReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : LeaseLeasesReqC),
    (pbLeaseLeasesReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbLeaseLeasesReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The old `send` gives the restated one.** -/
theorem leaseLeasesReq_send_sendU (l : Loc) (m : Unit) :
    (pbLeaseLeasesRequest (GF := GF)).send l m ⊢ leaseLeasesReqSendU l m := by
  simp only [pbLeaseLeasesRequest]
  unfold leaseLeasesReqSendU
  simp only [pbLeaseLeasesReqO_ownC_eq]
  iintro ⟨%v, Hl, %hnil⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨[]⟩ : LeaseLeasesReqC)
  isplitl [Hl Hu]
  · iapply (leaseLeasesReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; rfl

open Iris.ProofMode in
/-- **The restated `recv` gives the old one** (`True`). -/
theorem leaseLeasesReq_recvU_recv (l : Loc) (m : Unit) :
    leaseLeasesReqRecvU (GF := GF) l m ⊢ (pbLeaseLeasesRequest (GF := GF)).recv l m := by
  simp only [pbLeaseLeasesRequest]
  iintro -
  ipureintro; trivial

open Iris.ProofMode in
/-- **The lease-list request model, restated, is protobuf's codec at `pbLeaseLeasesReqC`** (given the
instance's freeze law). -/
theorem pbLeaseLeasesRequestU_codecAt (hfz : leaseLeasesReqFreezeLaw (GF := GF)) :
    (pbLeaseLeasesRequestU (GF := GF)).CodecAtE leaseLeasesReqEncU pbLeaseLeasesReqC pbLeaseLeasesReqO
      leaseLeasesReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, -, ⟨huf, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseLeasesReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbLeaseLeasesRequestU_send]
    unfold leaseLeasesReqSendU
    simp only [pbLeaseLeasesReqO_ownC_eq]
    iintro ⟨%c, Hc, %huf⟩
    iexists PbHold.own, c
    rw [pbHeld_leaseLeasesReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun _ => leaseLeasesReqSize_le c huf⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact huf
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesRequest)) ⊢ leaseLeasesReqAny l
    unfold leaseLeasesReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    have hfz' : leaseLeasesReqOwnC l c ⊢ |={⊤}=> leaseLeasesReqRoC l c := hfz l c
    change leaseLeasesReqOwnC l c ⊢ |={⊤}=> leaseLeasesReqRecvU l (leaseLeasesReqToM c) ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold leaseLeasesReqRecvU
      simp only [pbLeaseLeasesReqC_roC]
      iexists c
      iexact Hr
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial
