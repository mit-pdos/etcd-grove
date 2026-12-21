/-
**`RangeResponse`'s grpc reply model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2; survey row 11, blockers C/C'/H): `pbRangeResponse` (`InvKVConn.lean`) restated over
its instance (`etcdserverpb/PbRangeResponse.lean`), with the bridge `CodecAtE`, read through `rangeRespToM`
(the header's model, the key-values' models, `More`, `Count`).

- `send`: the instance's frozen message (`roC`) at a content whose model is `m`, with a header (as
  `KVRespCodec.lean`'s frozen replies). It gives the old `send` (`rangeRespSendU_msg`); the producer's route is
  the handler's literal, owned by the instance's intro law and frozen by #37's landed freeze law
  (`rangeRespSendU_of_lit`).
- `recv`/`recvOwn`: the old model splits the decoded reply into a persistent part (header, `More`, `Count`)
  and the `Kvs` slice's cells, OWNED (`rangeRespKvsOwn`: Kubernetes' store writes `resp.Kvs[i] = nil`). A
  frozen whole-message `recv` cannot give owned cells, so the split is the instance's own split of the decoded
  message (`rangeRespDecC_split`, #37's): `recv` is `⌜l ≠ null⌝`, `recvOwn` the frozen rest
  (`EtcdPb.rangeRespRest`: header, `More`, `Count`) and the `Kvs` slice's cells owned at the full fraction
  (`EtcdPb.rangeRespKvsOwn`), at a content whose model is `m`, with a header. No freeze law is used. Both give
  the old pair (`rangeRespRecvU_recv`; until 2026-12-05 the restated `recvOwn` was the instance's `ownC`, whose
  slice is at some fraction only, and the old pair followed but for that fraction).

(#81 S6R, 2026-12-05, ledger of that date) The registered models' `send` is now this file's frozen message (`rangeRespSend` in
`InvKVConn.lean`: the same text as `…U`'s with `roC` unfolded; the `…ToM` maps moved there); their `recv` stays the
field-wise form, which `…_msg` gives. The handlers reach the registered `send` from the server's runtime cells
(`client/v3/ReplySend.lean`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.RespCodecBase
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- **The encodings of a `*pb.RangeResponse` holding `m`** (heap-free): `rangeRespEnc` of a content whose model
is `m`, with valid unknown fields at every level and a header. -/
def rangeRespRepEnc : RangeRespM → List w8 → Prop :=
  wireEncRel rangeRespToM (fun c => rangeRespUfValid c ∧ c.header.isSome = true) rangeRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem pbRangeRespO_ownC_eq : (pbRangeRespO (GF := GF)).ownC = rangeRespOwnC := rfl

/-- **A sender's `*pb.RangeResponse` holding `m`** (S6's restated `send`, a frozen reply). -/
def rangeRespSendU (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(∃ c : RangeRespC, (pbRangeRespC (GF := GF)).data.roC l c ∗
    ⌜rangeRespToM c = m ∧ c.header.isSome = true⌝)

/-- **A received `*pb.RangeResponse`** (S6's restated `recv`): not `null`; the message is `recvOwn`'s. -/
def rangeRespRecvU (l : Loc) (_ : RangeRespM) : IProp GF := iprop(⌜l ≠ null⌝)

/-- **What the receiver owns of a received `*pb.RangeResponse` holding `m`** (S6's restated `recvOwn`; since
2026-12-05, s8k, the decoded message split by the instance's `rangeRespDecC_split`): its frozen rest (header,
`More`, `Count`) and its `Kvs` slice's cells owned at the full fraction, each element a frozen `KeyValue`,
with a header. -/
def rangeRespRecvOwnU (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(∃ c : RangeRespC, EtcdPb.rangeRespRest l c ∗ EtcdPb.rangeRespKvsOwn l c ∗
    ⌜rangeRespToM c = m ∧ c.header.isSome = true⌝)

/-- **`pbRangeResponse` restated over the instance.** -/
def pbRangeResponseU : ProtoMsg GF :=
  { pbRangeResponse with
    send := rangeRespSendU, recv := rangeRespRecvU,
    recv_persistent := fun _ _ => by unfold rangeRespRecvU; infer_instance,
    recvOwn := rangeRespRecvOwnU }

theorem pbRangeResponseU_send : (pbRangeResponseU (GF := GF)).send = rangeRespSendU := rfl

open Iris.ProofMode in
/-- **The restated `send` gives the old one** (`rangeRespMsg`: the frozen cells). -/
theorem rangeRespSendU_msg (l : Loc) (m : RangeRespM) :
    rangeRespSendU (GF := GF) l m ⊢ rangeRespMsg l m := by
  unfold rangeRespSendU
  rw [pbRangeRespC_roC]
  unfold rangeRespRoC rangeRespSubs rangeRespMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #Hh, #Hk⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  simp only [rangeRespToM]
  isplitr
  · ipureintro; exact Hn
  iexists ph, ss, ps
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
  · iapply (kvsRoC_kvsIs ps c.kvs)
    iexact Hk
  isplitr
  · iexact H4
  iexact H5

open Iris.ProofMode in
/-- **The producer's route to the restated `send`**: a struct literal with a frozen header and frozen
key-values is an owned message (the instance's intro law), frozen by #37's landed freeze law. -/
theorem rangeRespSendU_of_lit (l : Loc) (v : etcdserverpb.RangeResponse) (h : HdrC) (ps : List Loc)
    (ks : List KvC) (ds du : DFrac) (uf : List w8) (hu : ufWire rangeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.Kvs' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, kvRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> rangeRespSendU (GF := GF) l ⟨hdrMOfC h, ks.map kvOfC, v.More', v.Count'⟩ := by
  have hf : rangeRespOwnC (GF := GF) l ⟨some h, ks, v.More', v.Count', uf⟩ ⊢
      |={⊤}=> rangeRespRoC l ⟨some h, ks, v.More', v.Count', uf⟩ := rangeRespOwnC_freeze l _ ⊤
  iintro H
  ihave Ho := rangeRespOwnC_intro l v (some h) ps ks ds du uf hu $$ H
  imod hf $$ Ho with Hr
  imodintro
  unfold rangeRespSendU
  rw [pbRangeRespC_roC]
  iexists (⟨some h, ks, v.More', v.Count', uf⟩ : RangeRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `recv` and `recvOwn` give the old ones** (the `Kvs` slice at the full fraction, by the
instance's split of the decoded message; each element read-only, `txn.kvsIs`: not yet the registered model's owned
`Key` fields of #100, `rangeRespKvsOwn`, which need the instance's `decC` to hand the elements out owned). -/
theorem rangeRespRecvU_recv (l : Loc) (m : RangeRespM) :
    rangeRespRecvU (GF := GF) l m ∗ rangeRespRecvOwnU l m ⊢ rangeRespRecv l m ∗ ∃ (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦* ps ∗ txn.kvsIs ps m.kvs := by
  unfold rangeRespRecvU rangeRespRecvOwnU EtcdPb.rangeRespRest EtcdPb.rangeRespKvsOwn
  iintro ⟨%Hnn, %c, ⟨-, %ph, #F1, #Hh, #F3, #F4⟩, ⟨%ss, %ps, #F2, Hps, #Hks⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  unfold rangeRespRecv
  simp only [rangeRespToM]
  isplitr
  · isplitr
    · ipureintro; exact Hnn
    iexists ph
    isplitr
    · iexact F1
    isplitr
    · iapply (optHdr_hdrFull ph c.header hs)
      iexact Hh
    isplitr
    · iexact F3
    iexact F4
  · iexists ss, ps
    isplitr
    · iexact F2
    isplitl [Hps]
    · iexact Hps
    iapply (kvsRoC_kvsIs ps c.kvs)
    iexact Hks

open Iris.ProofMode in
/-- **The restated `pbRangeResponse` is protobuf's codec at `pbRangeRespC`** (closed: its sent message is
frozen, its received one owned). -/
theorem pbRangeResponseU_codecAt :
    (pbRangeResponseU (GF := GF)).CodecAtE rangeRespRepEnc pbRangeRespC pbRangeRespO rangeRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbRangeRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbRangeResponseU_send]
    unfold rangeRespSendU
    rw [pbRangeRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := rangeRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbRangeRespC_roC]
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
    change iprop(l ↦ (zero_val etcdserverpb.RangeResponse)) ⊢ rangeRespAny l
    unfold rangeRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, the receiver's
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbRangeRespC_ufValid c').2 hu') heq.symm
    subst hcc
    change (pbRangeRespC (GF := GF)).data.decC l c' ⊢
      |={⊤}=> rangeRespRecvU l (rangeRespToM c') ∗ rangeRespRecvOwnU l (rangeRespToM c')
    have hnn : EtcdPb.rangeRespRest (GF := GF) l c' ⊢ ⌜l ≠ null⌝ := by
      unfold EtcdPb.rangeRespRest; iintro ⟨%H, -⟩; ipureintro; exact H
    iintro H
    imod EtcdPb.rangeRespDecC_split l c' ⊤ $$ H with ⟨#Hr, Hk⟩
    ihave %Hnn := hnn $$ Hr
    imodintro
    unfold rangeRespRecvU rangeRespRecvOwnU
    isplitr
    · ipureintro; exact Hnn
    · iexists c'
      iframe Hr Hk
      ipureintro; exact ⟨rfl, hs'⟩

end defs

end EtcdGrove
end Perennial
