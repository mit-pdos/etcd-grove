/-
**The lease keep-alive stream's replies as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
design `grpc/ka1/DESIGN.md` §2.2; survey row 36, blockers C/C'): `pbLeaseKeepAliveResponse`
(`LeaseKeepAliveMsg.lean`, a `StreamMsg`) restated over its instance (`PbLeaseKeepAliveResponse.lean`), with
the bridge `StreamMsg.CodecAtE`, read through `kaRespToM` (its `(ID, TTL)`; the header is not in the model).

As `StringValueCodec.lean` (the template), for a stream message whose sender's copy is frozen:
- `send` (`kaRespSendU`): the instance's frozen message at a content whose model is `m` (the old `send`,
  fields `↦□`, does not give it; the producer's route is `kaRespSendU_of_lit`: the handler's struct literal,
  its header frozen or nil, is an owned message by the instance's intro law, frozen by the instance's
  freeze law, #37's `leaseKeepAliveRespOwnC_freeze`);
- `recv` (`kaRespRecvU`): the instance's **owned** message (a stream's `recv` is owned, not persistent), so
  the receive clause needs no freeze law (the decoded object is the instance's `ownC`). The old `recv`
  (fields `↦□`) follows by persisting the fields (`kaRespRecvU_recv`, an update).
`own` and `wireLen` (the default `grpcMsgMax`) stay the old model's. The wire's encodings `kaRespRepEnc` are
heap-free.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A sender's keep-alive response holding `m`** (S6's restated `send`): the instance's frozen message. -/
def kaRespSendU (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : LeaseKeepAliveRespC, (pbLeaseKeepAliveRespC (GF := GF)).data.roC l c ∗ ⌜kaRespToM c = m⌝)

/-- **A received keep-alive response holding `m`** (S6's restated `recv`): the instance's owned message. -/
def kaRespRecvU (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : LeaseKeepAliveRespC, (pbLeaseKeepAliveRespO (GF := GF)).ownC l c ∗ ⌜kaRespToM c = m⌝)

/-- **`pbLeaseKeepAliveResponse` restated over the instance** (`kaRespSendU`, `kaRespRecvU`). -/
def pbLeaseKeepAliveResponseU : StreamMsg GF :=
  { pbLeaseKeepAliveResponse with send := kaRespSendU, recv := kaRespRecvU }

theorem pbLeaseKeepAliveResponseU_send :
    (pbLeaseKeepAliveResponseU (GF := GF)).send = kaRespSendU := rfl

/-- **The restated `send` is the registered model's** (`kaRespSend`, #81 S6R, 2026-12-05). -/
theorem kaRespSendU_eq (l : Loc) (m : w64 × w64) : kaRespSendU (GF := GF) l m = kaRespSend l m := by
  unfold kaRespSendU kaRespSend; rw [pbLeaseKeepAliveRespC_roC]

theorem pbLeaseKeepAliveRespO_ownC_eq :
    (pbLeaseKeepAliveRespO (GF := GF)).ownC = leaseKeepAliveRespOwnC := rfl

open Iris.ProofMode in
/-- **The restated `recv` gives the old one, after an update** (a consumer's proof is kept at the switch):
the owned struct's `Header`, `ID`, `TTL` cells persisted. -/
theorem kaRespRecvU_recv (l : Loc) (m : w64 × w64) :
    kaRespRecvU (GF := GF) l m ⊢ |==> keepAliveRespMsg l m := by
  unfold kaRespRecvU
  rw [pbLeaseKeepAliveRespO_ownC_eq]
  unfold leaseKeepAliveRespOwnC leaseKeepAliveRespOwnP keepAliveRespMsg
  iintro ⟨%c, ⟨%sc, %ph, %v, Hl, %Hv, -, -⟩, %Hm⟩
  obtain ⟨-, hid, httl, -, -⟩ := Hv
  subst Hm
  simp only [kaRespToM]
  rw [← hid, ← httl]
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HH, HI, HT, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ v.Header').dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ v.ID').dfractional_persist _ $$ HI with #HI
  imod (typedPointsto_dfractional (GF := GF) _ v.TTL').dfractional_persist _ $$ HT with #HT
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists v.Header'
  isplitr
  · iexact HH
  isplitr
  · iexact HI
  iexact HT

open Iris.ProofMode in
/-- **The producer's route to the restated `send`**: a struct literal with a frozen (or nil) header is an
owned message (the instance's intro law), frozen by the instance's freeze law (#37's
`leaseKeepAliveRespOwnC_freeze`, landed; until 2026-12-05 a hypothesis here, `kaRespFreezeLaw`). -/
theorem kaRespSendU_of_lit (l : Loc)
    (v : etcdserverpb.LeaseKeepAliveResponse) (oh : Option HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire leaseKeepAliveRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> kaRespSendU (GF := GF) l (v.ID', v.TTL') := by
  have hfz' : leaseKeepAliveRespOwnC l ⟨oh, v.ID', v.TTL', uf⟩ ⊢
      |={⊤}=> leaseKeepAliveRespRoC (GF := GF) l ⟨oh, v.ID', v.TTL', uf⟩ :=
    leaseKeepAliveRespOwnC_freeze l _ ⊤
  iintro H
  ihave Ho := leaseKeepAliveRespOwnC_intro l v oh du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold kaRespSendU
  rw [pbLeaseKeepAliveRespC_roC]
  iexists (⟨oh, v.ID', v.TTL', uf⟩ : LeaseKeepAliveRespC)
  iframe Hr
  ipureintro; rfl

open Iris.ProofMode in
/-- **The restated keep-alive response model is protobuf's codec at `pbLeaseKeepAliveRespC`** (no
hypothesis: the receiver's copy is owned). -/
theorem pbLeaseKeepAliveResponseU_codecAt :
    (pbLeaseKeepAliveResponseU (GF := GF)).CodecAtE kaRespRepEnc pbLeaseKeepAliveRespC
      pbLeaseKeepAliveRespO kaRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseKeepAliveRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbLeaseKeepAliveResponseU_send]
    unfold kaRespSendU
    rw [pbLeaseKeepAliveRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    subst Hm
    ihave %Hu := leaseKeepAliveRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbLeaseKeepAliveRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; rfl
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: the receiver's owned copy
    intro l c _ _ _
    change leaseKeepAliveRespOwnC l c ⊢ |={⊤}=> kaRespRecvU l (kaRespToM c)
    iintro H
    imodintro
    unfold kaRespRecvU
    rw [pbLeaseKeepAliveRespO_ownC_eq]
    iexists c
    iframe H
    ipureintro; rfl

open Iris.ProofMode in
/-- **The keep-alive response model is protobuf's codec at `pbLeaseKeepAliveRespC`** (no
hypothesis: the receiver's owned copy is made read-only, `kaRespRecvU_recv`). -/
theorem pbLeaseKeepAliveResponse_codecAt :
    (pbLeaseKeepAliveResponse (GF := GF)).CodecAtE kaRespRepEnc pbLeaseKeepAliveRespC
      pbLeaseKeepAliveRespO kaRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseKeepAliveRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    change kaRespSend l m ⊢ _
    rw [← kaRespSendU_eq]
    unfold kaRespSendU
    rw [pbLeaseKeepAliveRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    subst Hm
    ihave %Hu := leaseKeepAliveRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbLeaseKeepAliveRespC_roC]
    isplitr
    · ipureintro
      exact ⟨trivial, fun _ => ⟨c, rfl, Hu, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      rw [← kaRespSendU_eq]
      unfold kaRespSendU
      rw [pbLeaseKeepAliveRespC_roC]
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; rfl
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: the receiver's owned copy
    intro l c _ _ _
    change leaseKeepAliveRespOwnC l c ⊢ |={⊤}=> keepAliveRespMsg l (kaRespToM c)
    have h : leaseKeepAliveRespOwnC (GF := GF) l c ⊢ kaRespRecvU l (kaRespToM c) := by
      iintro H
      unfold kaRespRecvU
      rw [pbLeaseKeepAliveRespO_ownC_eq]
      iexists c
      iframe H
      ipureintro; rfl
    iintro H
    ihave H := h $$ H
    imod kaRespRecvU_recv l (kaRespToM c) $$ H with H
    imodintro
    iexact H

end defs

end EtcdGrove
end Perennial
