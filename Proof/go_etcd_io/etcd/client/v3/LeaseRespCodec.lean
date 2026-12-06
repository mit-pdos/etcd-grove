/-
**The Lease service's frozen unary replies as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
design `grpc/ka1/DESIGN.md` §2.2; survey rows 19-21, blockers C/C'): `pbLeaseGrantResponse`,
`pbLeaseRevokeResponse` (`InvLease.lean`) and `pbLeaseTimeToLiveResponse` (`InvLeaseRead.lean`) restated over
their instances (`PbLeaseGrantResponse.lean`, `PbLeaseRevokeResponse.lean`, `PbLeaseTimeToLiveResponse.lean`),
with the bridge `CodecAtE` to each, read through `xToM`.

Built as `KVRespCodec.lean` (its header says how): `send = recv` the instance's frozen message at a content
whose model is `m`, with a header (the old `recv`'s `hdrFull` holds `h ≠ null`). The old sends left the
header's unknown fields unpinned (`ProtoMsg.wireLen`'s docstring); the frozen `roC` holds the content
exactly, so nothing needs pinning, and the replies' `wireLen` is the default `grpcMsgMax` (the send clause's
size bound is vacuous). `LeaseGrantResponse`'s `Error` is a proto3 `string`: the encodings ask it to be
valid UTF-8 (the content marshals), the restated `send`/`recv` do not (question B, answer (ii)).
`LeaseTimeToLiveResponse`'s `Keys` are in the model (#81 (b), 2026-12-05; until then not).

(#81 (b), 2026-12-05, ledger of that date) The registered models' `send` is now this file's frozen message (the old
models' `send` is `leaseGrantRespSend`/`leaseTTLRespSend`, the same text as `…MsgU` with `roC` unfolded; the `…ToM`
maps moved to `InvLease.lean`/`InvLeaseRead.lean`); their `recv` stays the field-wise form, which `…MsgU_msg` gives.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.RespCodecBase
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ### `LeaseGrantResponse` (its header, `ID`, `TTL`, `Error`) -/

/-- **The encodings of a `*pb.LeaseGrantResponse` holding `m`** (heap-free): its `Error` valid UTF-8 (the
content marshals), its unknown fields valid, a header. -/
def leaseGrantRespRepEnc : LeaseGrantRespM → List w8 → Prop :=
  wireEncRel leaseGrantRespToM
    (fun c => models_lab.pbcodec.utf8Valid c.error = true ∧ leaseGrantRespUfValid c ∧
      c.header.isSome = true)
    leaseGrantRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.LeaseGrantResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply; no UTF-8
conjunct: question B, answer (ii)). -/
def leaseGrantRespMsgU (l : Loc) (m : LeaseGrantRespM) : IProp GF :=
  iprop(∃ c : LeaseGrantRespC, (pbLeaseGrantRespC (GF := GF)).data.roC l c ∗
    ⌜leaseGrantRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseGrantRespMsgU_persistent (l : Loc) (m : LeaseGrantRespM) :
    Persistent (leaseGrantRespMsgU (GF := GF) l m) := by
  unfold leaseGrantRespMsgU; rw [pbLeaseGrantRespC_roC]; infer_instance

/-- **`pbLeaseGrantResponse` restated over the instance** (`leaseGrantRespMsgU` its `send` and `recv`). -/
def pbLeaseGrantResponseU : ProtoMsg GF :=
  { pbLeaseGrantResponse with
    send := leaseGrantRespMsgU, recv := leaseGrantRespMsgU,
    recv_persistent := fun l m => leaseGrantRespMsgU_persistent l m }

theorem pbLeaseGrantResponseU_send : (pbLeaseGrantResponseU (GF := GF)).send = leaseGrantRespMsgU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `LeaseGrantResponse` can be frozen. -/
abbrev leaseGrantRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : LeaseGrantRespC),
    (pbLeaseGrantRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbLeaseGrantRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The restated message gives the old one** (a consumer's proof is kept at the switch). -/
theorem leaseGrantRespMsgU_msg (l : Loc) (m : LeaseGrantRespM) :
    leaseGrantRespMsgU (GF := GF) l m ⊢ leaseGrantRespMsg l m := by
  unfold leaseGrantRespMsgU
  rw [pbLeaseGrantRespC_roC]
  unfold leaseGrantRespRoC leaseGrantRespSubs leaseGrantRespMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ph, #H1, #H2, #H3, #H4, #Hh⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  simp only [leaseGrantRespToM]
  isplitr
  · ipureintro; exact Hn
  iexists ph
  isplitr
  · iexact H1
  isplitr
  · iapply (optHdr_hdrFull ph c.header hs)
    iexact Hh
  isplitr
  · iexact H2
  isplitr
  · iexact H3
  iexact H4

open Iris.ProofMode in
/-- **The producer's route to the restated message**: a struct literal with a frozen header is an owned
message (the instance's intro law), frozen by the instance's freeze law. -/
theorem leaseGrantRespMsgU_of_lit (hfz : leaseGrantRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.LeaseGrantResponse) (h : HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire leaseGrantRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> leaseGrantRespMsgU (GF := GF) l ⟨hdrMOfC h, v.ID', v.TTL', v.Error'⟩ := by
  have hfz' : leaseGrantRespOwnC l ⟨some h, v.ID', v.TTL', v.Error', uf⟩ ⊢
      |={⊤}=> leaseGrantRespRoC (GF := GF) l ⟨some h, v.ID', v.TTL', v.Error', uf⟩ := hfz l _
  iintro H
  ihave Ho := leaseGrantRespOwnC_intro l v (some h) du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold leaseGrantRespMsgU
  rw [pbLeaseGrantRespC_roC]
  iexists (⟨some h, v.ID', v.TTL', v.Error', uf⟩ : LeaseGrantRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbLeaseGrantResponse` is protobuf's codec at `pbLeaseGrantRespC`** (given the instance's
freeze law). -/
theorem pbLeaseGrantResponseU_codecAt (hfz : leaseGrantRespFreezeLaw (GF := GF)) :
    (pbLeaseGrantResponseU (GF := GF)).CodecAtE leaseGrantRespRepEnc pbLeaseGrantRespC pbLeaseGrantRespO
      leaseGrantRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨h8, hu, -⟩, rfl⟩
    exact ⟨c, rfl, (pbLeaseGrantRespC_marshals c).2 h8, (pbLeaseGrantRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbLeaseGrantResponseU_send]
    unfold leaseGrantRespMsgU
    rw [pbLeaseGrantRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := leaseGrantRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbLeaseGrantRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨c, rfl, ⟨(pbLeaseGrantRespC_marshals c).1 hm, Hu, hs⟩, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseGrantResponse)) ⊢ leaseGrantRespAny l
    unfold leaseGrantRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨h8', hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c :=
      huniq c' ((pbLeaseGrantRespC_marshals c').2 h8') ((pbLeaseGrantRespC_ufValid c').2 hu') heq.symm
    have hs : c.header.isSome = true := by rw [← hcc]; exact hs'
    have hfz' : leaseGrantRespOwnC l c ⊢ |={⊤}=> leaseGrantRespRoC (GF := GF) l c := hfz l c
    change leaseGrantRespOwnC l c ⊢ |={⊤}=> iprop(leaseGrantRespMsgU l (leaseGrantRespToM c) ∗ True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold leaseGrantRespMsgU
      rw [pbLeaseGrantRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hs⟩
    · ipureintro; trivial


open Iris.ProofMode in
/-- **The grant handler's route to the registered `send`** (#81 (b), 2026-12-05): the reply's fields read-only, its
header frozen, its hidden cells in protobuf's invariant with no unknown fields (`v3rpc.leaseGrantOut`'s, D11g). -/
theorem leaseGrantRespSend_of_cells (r h : Loc) (cid mid rv t ld id ttl : w64) (e : GoString) (hn : r ≠ null) :
    (structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" r ↦□ h ∗ hdrRoC h ⟨cid, mid, rv, t, ld, []⟩ ∗
      structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" r ↦□ id ∗
      structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" r ↦□ ttl ∗
      structFieldRef etcdserverpb.LeaseGrantResponse go!"Error" r ↦□ e ∗
      pbMsg etcdserverpb.LeaseGrantResponse r [] : IProp GF) ⊢
      leaseGrantRespSend r ⟨⟨cid, mid, rv, t, ld⟩, id, ttl, e⟩ := by
  iintro ⟨#HH, #Hh, #HI, #HT, #HE, #Hp⟩
  unfold leaseGrantRespSend
  iexists (⟨some ⟨cid, mid, rv, t, ld, []⟩, id, ttl, e, []⟩ : LeaseGrantRespC)
  isplitl
  · unfold leaseGrantRespRoC leaseGrantRespSubs
    isplitr
    · ipureintro; exact hn
    isplitl
    · iexists h
      iframe HH HI HT HE
      simp only [optHdr]
      iexact Hh
    iframe Hp
    ipureintro; exact ufWire_nil _
  · ipureintro; exact ⟨rfl, rfl⟩

end defs

/-! ### `LeaseTimeToLiveResponse` (its header, `ID`, `TTL`, `GrantedTTL`; `Keys` not in the model) -/

/-- **The encodings of a `*pb.LeaseTimeToLiveResponse` holding `m`** (heap-free). -/
def leaseTTLRespRepEnc : LeaseTTLRespM → List w8 → Prop :=
  wireEncRel leaseTTLRespToM (fun c => leaseTTLRespUfValid c ∧ c.header.isSome = true) leaseTTLRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.LeaseTimeToLiveResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply). -/
def leaseTTLRespMsgU (l : Loc) (m : LeaseTTLRespM) : IProp GF :=
  iprop(∃ c : LeaseTTLRespC, (pbLeaseTTLRespC (GF := GF)).data.roC l c ∗
    ⌜leaseTTLRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseTTLRespMsgU_persistent (l : Loc) (m : LeaseTTLRespM) :
    Persistent (leaseTTLRespMsgU (GF := GF) l m) := by
  unfold leaseTTLRespMsgU; rw [pbLeaseTTLRespC_roC]; infer_instance

/-- **`pbLeaseTimeToLiveResponse` restated over the instance** (`leaseTTLRespMsgU` its `send` and `recv`). -/
def pbLeaseTimeToLiveResponseU : ProtoMsg GF :=
  { pbLeaseTimeToLiveResponse with
    send := leaseTTLRespMsgU, recv := leaseTTLRespMsgU,
    recv_persistent := fun l m => leaseTTLRespMsgU_persistent l m }

theorem pbLeaseTimeToLiveResponseU_send :
    (pbLeaseTimeToLiveResponseU (GF := GF)).send = leaseTTLRespMsgU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `LeaseTimeToLiveResponse` can be frozen. -/
abbrev leaseTTLRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : LeaseTTLRespC),
    (pbLeaseTTLRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbLeaseTTLRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The restated message gives the old one** (a consumer's proof is kept at the switch). -/
theorem leaseTTLRespMsgU_msg (l : Loc) (m : LeaseTTLRespM) :
    leaseTTLRespMsgU (GF := GF) l m ⊢ leaseTTLRespMsg l m := by
  unfold leaseTTLRespMsgU
  rw [pbLeaseTTLRespC_roC]
  unfold leaseTTLRespRoC leaseTTLRespSubs leaseTTLRespMsg keysFz
  iintro ⟨%c, ⟨%Hn, ⟨%ph, %ks, %ss, #H1, #H2, #H3, #H4, #H5, #Hss, #Hkf, #Hh⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  simp only [leaseTTLRespToM]
  isplitr
  · ipureintro; exact Hn
  iexists ph, ks, ss
  isplitr
  · iexact H1
  isplitr
  · iapply (optHdr_hdrFull ph c.header hs)
    iexact Hh
  isplitr
  · iexact H2
  isplitr
  · iexact H3
  isplitr
  · iexact H4
  isplitr
  · iexact H5
  isplitr
  · iexact Hss
  iexact Hkf

open Iris.ProofMode in
/-- **The producer's route to the restated message**: a struct literal with a frozen header and frozen keys
is an owned message (the instance's intro law), frozen by the instance's freeze law. -/
theorem leaseTTLRespMsgU_of_lit (hfz : leaseTTLRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.LeaseTimeToLiveResponse) (h : HdrC) (ss : List GoSlice) (ks : List (List w8))
    (ds du : DFrac) (uf : List w8) (hu : ufWire leaseTTLRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.Keys' ↦*{ds} ss ∗ keysFz ss ks ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> leaseTTLRespMsgU (GF := GF) l ⟨hdrMOfC h, v.ID', v.TTL', v.GrantedTTL', ks⟩ := by
  have hfz' : leaseTTLRespOwnC l ⟨some h, v.ID', v.TTL', v.GrantedTTL', ks, uf⟩ ⊢
      |={⊤}=> leaseTTLRespRoC (GF := GF) l ⟨some h, v.ID', v.TTL', v.GrantedTTL', ks, uf⟩ := hfz l _
  iintro H
  ihave Ho := leaseTTLRespOwnC_intro l v (some h) ss ks ds du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold leaseTTLRespMsgU
  rw [pbLeaseTTLRespC_roC]
  iexists (⟨some h, v.ID', v.TTL', v.GrantedTTL', ks, uf⟩ : LeaseTTLRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbLeaseTimeToLiveResponse` is protobuf's codec at `pbLeaseTTLRespC`** (given the
instance's freeze law). -/
theorem pbLeaseTimeToLiveResponseU_codecAt (hfz : leaseTTLRespFreezeLaw (GF := GF)) :
    (pbLeaseTimeToLiveResponseU (GF := GF)).CodecAtE leaseTTLRespRepEnc pbLeaseTTLRespC pbLeaseTTLRespO
      leaseTTLRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseTTLRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbLeaseTimeToLiveResponseU_send]
    unfold leaseTTLRespMsgU
    rw [pbLeaseTTLRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := leaseTTLRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbLeaseTTLRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨Hu, hs⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse)) ⊢ leaseTTLRespAny l
    unfold leaseTTLRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbLeaseTTLRespC_ufValid c').2 hu') heq.symm
    have hs : c.header.isSome = true := by rw [← hcc]; exact hs'
    have hfz' : leaseTTLRespOwnC l c ⊢ |={⊤}=> leaseTTLRespRoC (GF := GF) l c := hfz l c
    change leaseTTLRespOwnC l c ⊢ |={⊤}=> iprop(leaseTTLRespMsgU l (leaseTTLRespToM c) ∗ True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold leaseTTLRespMsgU
      rw [pbLeaseTTLRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hs⟩
    · ipureintro; trivial


/-- **The TimeToLive handler's route to the registered `send`** (#81 (b), 2026-12-05): `leaseTTLRespMsgU_of_lit` at
#37's freeze law (`leaseTTLRespOwnC_freeze`, landed). -/
theorem leaseTTLRespSend_of_lit (l : Loc) (v : etcdserverpb.LeaseTimeToLiveResponse) (h : HdrC)
    (ss : List GoSlice) (ks : List (List w8)) (ds du : DFrac) (uf : List w8) (hu : ufWire leaseTTLRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.Keys' ↦*{ds} ss ∗ keysFz ss ks ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> leaseTTLRespSend (GF := GF) l ⟨hdrMOfC h, v.ID', v.TTL', v.GrantedTTL', ks⟩ :=
  leaseTTLRespMsgU_of_lit (fun l c => leaseTTLRespOwnC_freeze l c ⊤) l v h ss ks ds du uf hu

end defs

/-! ### `LeaseRevokeResponse` (its header only) -/

/-- **The encodings of a `*pb.LeaseRevokeResponse` holding `m`** (heap-free): `leaseRevokeRespEnc` of a content whose model is
`m`, with valid unknown fields and a header. -/
def leaseRevokeRespRepEnc : LeaseRevokeRespM → List w8 → Prop :=
  wireEncRel leaseRevokeRespToM (fun c => leaseRevokeRespUfValid c ∧ c.header.isSome = true) leaseRevokeRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.LeaseRevokeResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply): the instance's
frozen message at a content whose model is `m`, with a header. -/
def leaseRevokeRespMsgU (l : Loc) (m : LeaseRevokeRespM) : IProp GF :=
  iprop(∃ c : LeaseRevokeRespC, (pbLeaseRevokeRespC (GF := GF)).data.roC l c ∗ ⌜leaseRevokeRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseRevokeRespMsgU_persistent (l : Loc) (m : LeaseRevokeRespM) : Persistent (leaseRevokeRespMsgU (GF := GF) l m) := by
  unfold leaseRevokeRespMsgU; rw [pbLeaseRevokeRespC_roC]; infer_instance

/-- **`pbLeaseRevokeResponse` restated over the instance** (`leaseRevokeRespMsgU` its `send` and `recv`). -/
def pbLeaseRevokeResponseU : ProtoMsg GF :=
  { pbLeaseRevokeResponse with
    send := leaseRevokeRespMsgU, recv := leaseRevokeRespMsgU, recv_persistent := fun l m => leaseRevokeRespMsgU_persistent l m }

theorem pbLeaseRevokeResponseU_send : (pbLeaseRevokeResponseU (GF := GF)).send = leaseRevokeRespMsgU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `LeaseRevokeResponse` can be frozen. -/
abbrev leaseRevokeRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : LeaseRevokeRespC),
    (pbLeaseRevokeRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbLeaseRevokeRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The restated message gives the old one** (a consumer's proof is kept at the switch): the frozen
message's `Header` cell and its frozen header's fields. -/
theorem leaseRevokeRespMsgU_msg (l : Loc) (m : LeaseRevokeRespM) : leaseRevokeRespMsgU (GF := GF) l m ⊢ leaseRevokeRespMsg l m := by
  unfold leaseRevokeRespMsgU
  rw [pbLeaseRevokeRespC_roC]
  unfold leaseRevokeRespRoC leaseRevokeRespSubs leaseRevokeRespMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ph, #Hph, #Hh⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  simp only [leaseRevokeRespToM]
  isplitr
  · ipureintro; exact Hn
  iexists ph
  isplitr
  · iexact Hph
  iapply (optHdr_hdrFull ph c.header hs)
  iexact Hh

open Iris.ProofMode in
/-- **The producer's route to the restated message** (the old `send`, fields `↦□`, does not give it: it lacks
protobuf's runtime): a struct literal with a frozen header is an owned message (the instance's intro law),
frozen by the instance's freeze law. -/
theorem leaseRevokeRespMsgU_of_lit (hfz : leaseRevokeRespFreezeLaw (GF := GF)) (l : Loc) (v : etcdserverpb.LeaseRevokeResponse)
    (h : HdrC) (du : DFrac) (uf : List w8) (hu : ufWire leaseRevokeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> leaseRevokeRespMsgU (GF := GF) l ⟨hdrMOfC h⟩ := by
  have hfz' : leaseRevokeRespOwnC l ⟨some h, uf⟩ ⊢ |={⊤}=> leaseRevokeRespRoC (GF := GF) l ⟨some h, uf⟩ := hfz l _
  iintro H
  ihave Ho := leaseRevokeRespOwnC_intro l v (some h) du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold leaseRevokeRespMsgU
  rw [pbLeaseRevokeRespC_roC]
  iexists (⟨some h, uf⟩ : LeaseRevokeRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbLeaseRevokeResponse` is protobuf's codec at `pbLeaseRevokeRespC`** (given the instance's freeze law). -/
theorem pbLeaseRevokeResponseU_codecAt (hfz : leaseRevokeRespFreezeLaw (GF := GF)) :
    (pbLeaseRevokeResponseU (GF := GF)).CodecAtE leaseRevokeRespRepEnc pbLeaseRevokeRespC pbLeaseRevokeRespO leaseRevokeRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseRevokeRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbLeaseRevokeResponseU_send]
    unfold leaseRevokeRespMsgU
    rw [pbLeaseRevokeRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := leaseRevokeRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbLeaseRevokeRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨Hu, hs⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeResponse)) ⊢ leaseRevokeRespAny l
    unfold leaseRevokeRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbLeaseRevokeRespC_ufValid c').2 hu') heq.symm
    have hs : c.header.isSome = true := by rw [← hcc]; exact hs'
    have hfz' : leaseRevokeRespOwnC l c ⊢ |={⊤}=> leaseRevokeRespRoC (GF := GF) l c := hfz l c
    change leaseRevokeRespOwnC l c ⊢ |={⊤}=> iprop(leaseRevokeRespMsgU l (leaseRevokeRespToM c) ∗ True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold leaseRevokeRespMsgU
      rw [pbLeaseRevokeRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hs⟩
    · ipureintro; trivial

open Iris.ProofMode in
/-- **The revoke handler's route to the registered `send`** (#81 S6R, 2026-12-05): the reply's header field
read-only and the header frozen, its hidden cells in protobuf's invariant with no unknown fields
(`v3rpc.leaseRevokeOut`'s, D12r). -/
theorem leaseRevokeRespSend_of_cells (r h : Loc) (cid mid rv t ld : w64) (hn : r ≠ null) :
    (structFieldRef etcdserverpb.LeaseRevokeResponse go!"Header" r ↦□ h ∗ hdrRoC h ⟨cid, mid, rv, t, ld, []⟩ ∗
      pbMsg etcdserverpb.LeaseRevokeResponse r [] : IProp GF) ⊢
      leaseRevokeRespSend r ⟨⟨cid, mid, rv, t, ld⟩⟩ := by
  iintro ⟨#HH, #Hh, #Hp⟩
  unfold leaseRevokeRespSend
  iexists (⟨some ⟨cid, mid, rv, t, ld, []⟩, []⟩ : LeaseRevokeRespC)
  isplitl
  · unfold leaseRevokeRespRoC leaseRevokeRespSubs
    isplitr
    · ipureintro; exact hn
    isplitl
    · iexists h
      iframe HH
      simp only [optHdr]
      iexact Hh
    iframe Hp
    ipureintro; exact ufWire_nil _
  · ipureintro; exact ⟨rfl, rfl⟩

end defs

end EtcdGrove
end Perennial
