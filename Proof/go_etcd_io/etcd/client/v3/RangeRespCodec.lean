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
  frozen whole-message `recv` cannot give owned cells, and the instance exports no predicate for a part of a
  message, so the split is over the owned message: `recv` is `⌜l ≠ null⌝`, `recvOwn` the instance's owned
  message (`ownC`, its header and elements frozen) at a content whose model is `m`, with a header (as
  `AuthMsgCodec.lean`'s `AuthenticateRequest`). No freeze law is used.

**What the restated `recv`/`recvOwn` cannot give**: the old `recvOwn`'s `Kvs` slice at the full fraction
(`sl ↦* ps`). The instance's `ownC` holds the slice at some fraction (`∃ ds, ss ↦*{ds} ps`,
`rangeRespOwnP`), although its decoder owns it fully (`rangeRespDecSt`); the old pair follows but for that
fraction (`rangeRespRecvU_recv`, the slice at `∃ ds`). Closing it needs a law of the instance (an ask for
#37): the decoded message (`decC`) holding its `Kvs` slice at `DFrac.own 1`, e.g. `decC` an owned form whose
slice fraction is full (`rangeRespDecSt_freeze` already produces it before it forgets the fraction). (#37, 2026-12-04:
the instance now has it: `decC` is `rangeRespDecC`, the slice whole, and `rangeRespDecC_split` gives `rangeRespKvsOwn`.)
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

/-- **A `*pb.RangeResponse`'s model, read off its content.** -/
def rangeRespToM (c : RangeRespC) : RangeRespM := ⟨optHdrM c.header, c.kvs.map kvOfC, c.more, c.count⟩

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

/-- **What the receiver owns of a received `*pb.RangeResponse` holding `m`** (S6's restated `recvOwn`): the
instance's owned message (its header and key-values frozen, its `Kvs` slice its own), with a header. -/
def rangeRespRecvOwnU (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(∃ c : RangeRespC, (pbRangeRespO (GF := GF)).ownC l c ∗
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
theorem rangeRespOwnC_nn (l : Loc) (c : RangeRespC) :
    rangeRespOwnC (GF := GF) l c ⊢ rangeRespOwnC l c ∗ ⌜l ≠ null⌝ := by
  unfold rangeRespOwnC rangeRespOwnP
  iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, Hr⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  isplitl
  · iexists sc, ph, ss, ps, v
    isplitl [Hl]
    · iexact Hl
    · iexact Hr
  · ipureintro; exact Hnn

open Iris.ProofMode in
/-- **The restated `recv` and `recvOwn` give the old ones, but for the `Kvs` slice's fraction** (after an
update: the struct's fields persisted). The old `recvOwn` holds the slice at `DFrac.own 1`; the instance's
`ownC` only at some `ds` (see the header). -/
theorem rangeRespRecvU_recv (l : Loc) (m : RangeRespM) :
    rangeRespRecvU (GF := GF) l m ∗ rangeRespRecvOwnU l m ⊢
      |={⊤}=> rangeRespRecv l m ∗ ∃ (sl : GoSlice) (ps : List Loc) (ds : DFrac),
        structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦*{ds} ps ∗ txn.kvsIs ps m.kvs := by
  unfold rangeRespRecvU rangeRespRecvOwnU
  simp only [pbRangeRespO_ownC_eq]
  unfold rangeRespOwnC rangeRespOwnP
  iintro ⟨%Hnn, %c, ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, #Hh, ⟨%ds, Hps⟩, #Hks, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  rcases v with ⟨st, ph', ss', mo, co, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, -, -⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kvs with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ More with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Count with #F4
  imodintro
  unfold rangeRespRecv
  simp only [rangeRespToM]
  isplitr
  · isplitr
    · ipureintro; exact Hnn
    iexists ph'
    isplitr
    · iexact F1
    isplitr
    · iapply (optHdr_hdrFull ph' c.header hs)
      iexact Hh
    isplitr
    · iexact F3
    iexact F4
  · iexists ss', ps, ds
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
    change rangeRespDecC l c' ⊢
      |={⊤}=> rangeRespRecvU l (rangeRespToM c') ∗ rangeRespRecvOwnU l (rangeRespToM c')
    iintro H
    ihave H := rangeRespDecC_own l c' $$ H
    icases rangeRespOwnC_nn l c' $$ H with ⟨H, %Hnn⟩
    imodintro
    unfold rangeRespRecvU rangeRespRecvOwnU
    simp only [pbRangeRespO_ownC_eq]
    isplitr
    · ipureintro; exact Hnn
    · iexists c'
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, hs'⟩

end defs

end EtcdGrove
end Perennial
