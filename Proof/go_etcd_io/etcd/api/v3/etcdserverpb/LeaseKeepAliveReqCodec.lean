/-
**The lease keep-alive stream's requests as protobuf's codec, on their wire part** (#81 K-a2, step S6
preparation, decision (A), 2026-12-04; design `grpc/ka1/DESIGN.md` §2.2; survey row 35, blockers A/G):
`pbLeaseKeepAliveRequest` (`LeaseKeepAliveMsg.lean`, a `StreamMsg` whose model `KaReqM` is the request's `ID`
and two ghost bounds `nb`/`mb` not on the wire) restated over its instance (`PbLeaseKeepAliveRequest.lean`),
with the bridge `StreamMsg.CodecAtW` at the wire projection `kaReqWire` (`q ↦ q.id`), read through
`kaReqToW` (the content's `id`). The model `KaReqM` is kept: the ghost bounds ride in the stream's queue, as
before (coordinator-E's decision (A), #81 7424511946).

As `StringValueCodec.lean` (the template), for a stream request:
- `send` (`kaReqSendU`): the instance's owned message at a content whose `id` is the model's, with no
  unknown fields. The old `send` (the struct, its unknown fields `nil`) gives it (`kaReqSend_sendU`).
- `recv` (`kaReqRecvU`): the instance's **owned** message (a stream's `recv` is owned), so the receive clause
  needs no freeze law. It gives the old `recv` (`kaReqRecvU_recv`).
`own`, `tree` and `wireLen` (`wireSlack`, which a content without unknown fields fits:
`leaseKeepAliveReqSize_le_wireSlack`) stay the old model's; all read only `q.id` (`WireOnly`). The wire's
encodings `kaReqEnc` are heap-free.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- **A keep-alive request's wire part**: its `ID` (the ghost bounds are not on the wire). -/
def kaReqWire (q : KaReqM) : w64 := q.id

/-- **A `*pb.LeaseKeepAliveRequest`'s wire part, read off its content**: its `ID`. -/
def kaReqToW (c : LeaseKeepAliveReqC) : w64 := c.id

/-- **The encodings of a keep-alive request whose `ID` is `id`** (heap-free): `leaseKeepAliveReqEnc` of a
content whose `ID` is `id`, with valid unknown fields, none of them. -/
def kaReqEnc : w64 → List w8 → Prop :=
  wireEncRel kaReqToW (fun c => ufWire leaseKeepAliveReqSchema c.uf ∧ c.uf = []) leaseKeepAliveReqEnc

/-- A `LeaseKeepAliveRequest` with no unknown fields fits the model's `wireLen` (`wireSlack`). -/
theorem leaseKeepAliveReqSize_le_wireSlack (c : LeaseKeepAliveReqC) (hu : c.uf = []) :
    leaseKeepAliveReqSize c ≤ wireSlack := by
  have h64 : uint.nat c.id < 2 ^ 64 := by word
  have h128 : (2 : Nat) ^ 64 ≤ 128 ^ (9 + 1) := by decide
  have hv : varintSize (uint.nat c.id) ≤ 10 :=
    varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le h64 h128)
  unfold leaseKeepAliveReqSize wireSlack
  rw [hu]
  simp only [List.length_nil, Nat.add_zero]
  split <;> omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A sender's keep-alive request holding `q`** (S6's restated `send`): the instance's owned message whose
`ID` is `q.id`, with no unknown fields. -/
def kaReqSendU (l : Loc) (q : KaReqM) : IProp GF :=
  iprop(∃ c : LeaseKeepAliveReqC, (pbLeaseKeepAliveReqO (GF := GF)).ownC l c ∗
    ⌜kaReqToW c = kaReqWire q ∧ c.uf = []⌝)

/-- **A received keep-alive request holding `q`** (S6's restated `recv`): the instance's owned message whose
`ID` is `q.id`. -/
def kaReqRecvU (l : Loc) (q : KaReqM) : IProp GF :=
  iprop(∃ c : LeaseKeepAliveReqC, (pbLeaseKeepAliveReqO (GF := GF)).ownC l c ∗
    ⌜kaReqToW c = kaReqWire q⌝)

/-- **`pbLeaseKeepAliveRequest`, its sender's message held through the instance** (`kaReqSendU`; `KaReqM` and `recv`
kept): a proved codec on its wire part (2026-12-28). -/
@[reducible] def pbLeaseKeepAliveRequestU : StreamMsg GF :=
  { pbLeaseKeepAliveRequest with enc := some (fun q => kaReqEnc (kaReqWire q)), send := kaReqSendU }

theorem pbLeaseKeepAliveRequestU_send :
    (pbLeaseKeepAliveRequestU (GF := GF)).send = kaReqSendU := rfl

theorem pbLeaseKeepAliveReqO_ownC_eq :
    (pbLeaseKeepAliveReqO (GF := GF)).ownC = leaseKeepAliveReqOwnC := rfl

theorem pbHeld_leaseKeepAliveReq_own (l : Loc) (c : LeaseKeepAliveReqC) :
    pbHeld (pbLeaseKeepAliveReqC (GF := GF)) pbLeaseKeepAliveReqO PbHold.own l c =
      leaseKeepAliveReqOwnC l c := rfl

open Iris.ProofMode in
/-- **The old `send` gives the restated one** (a producer's proof is kept at the switch): a literal's nil
unknown fields hold `[]`. -/
theorem kaReqSend_sendU (l : Loc) (q : KaReqM) :
    (pbLeaseKeepAliveRequest (GF := GF)).send l q ⊢ kaReqSendU l q := by
  show iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗
    ⌜q.id = v.ID' ∧ v.unknownFields' = slice.nil⌝) ⊢ _
  unfold kaReqSendU
  simp only [pbLeaseKeepAliveReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨hid, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.ID', []⟩ : LeaseKeepAliveReqC)
  isplitl [Hl Hu]
  · iapply (leaseKeepAliveReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨hid.symm, rfl⟩

open Iris.ProofMode in
/-- **The restated `recv` gives the old one** (a consumer's proof is kept at the switch): the owned struct,
its `ID`. -/
theorem kaReqRecvU_recv (l : Loc) (q : KaReqM) :
    kaReqRecvU (GF := GF) l q ⊢ (pbLeaseKeepAliveRequest (GF := GF)).recv l q := by
  show _ ⊢ iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ ⌜q.id = v.ID'⌝)
  unfold kaReqRecvU
  simp only [pbLeaseKeepAliveReqO_ownC_eq]
  unfold leaseKeepAliveReqOwnC leaseKeepAliveReqOwnAt leaseKeepAliveReqOwnV
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨-, %Hv⟩, -⟩, %Hc⟩
  iexists v
  iframe Hl
  ipureintro
  have : q.id = c.id := Hc.symm
  rw [this]
  exact Hv.1.symm

open Iris.ProofMode in
/-- **The restated keep-alive request model is protobuf's codec at `pbLeaseKeepAliveReqC` on its wire part**
(no hypothesis: the receiver's copy is owned). -/
theorem pbLeaseKeepAliveRequestU_codecAtW :
    (pbLeaseKeepAliveRequestU (GF := GF)).CodecAtW kaReqWire kaReqEnc pbLeaseKeepAliveReqC
      pbLeaseKeepAliveReqO kaReqToW := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro w bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseKeepAliveReqC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: owned, comes back
    intro l m
    rw [pbLeaseKeepAliveRequestU_send]
    unfold kaReqSendU
    simp only [pbLeaseKeepAliveReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨hw, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_leaseKeepAliveReq_own]
    isplitr
    · ipureintro
      refine ⟨hw, fun _ => ⟨c, hw, ⟨?_, huf⟩, rfl⟩, fun _ => ?_⟩
      · rw [huf]; exact ufWire_nil _
      · exact leaseKeepAliveReqSize_le_wireSlack c huf
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      iframe H
      ipureintro; exact ⟨hw, huf⟩
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: the receiver's owned copy, at every model of its wire part
    intro l c _ _ _ m hm
    change leaseKeepAliveReqOwnC l c ⊢ |={⊤}=> (pbLeaseKeepAliveRequest (GF := GF)).recv l m
    iintro H
    imodintro
    iapply (kaReqRecvU_recv l m)
    unfold kaReqRecvU
    rw [pbLeaseKeepAliveReqO_ownC_eq]
    iexists c
    iframe H
    ipureintro; exact hm.symm
  · -- the model reads only `q.id`
    intro m m' hm
    have hid : m.id = m'.id := hm
    refine ⟨?_, rfl, fun l => ?_, fun l => ?_⟩
    · show kaReqTree m = kaReqTree m'
      unfold kaReqTree; rw [hid]
    · show kaReqSendU l m ⊣⊢ kaReqSendU l m'
      unfold kaReqSendU kaReqWire; rw [hid]; exact .rfl
    · show iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ ⌜m.id = v.ID'⌝) ⊣⊢
        iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ ⌜m'.id = v.ID'⌝)
      rw [hid]; exact .rfl

end defs

end EtcdGrove
end Perennial
