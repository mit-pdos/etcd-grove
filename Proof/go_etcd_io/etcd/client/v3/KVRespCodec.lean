/-
**The KV service's frozen replies as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2; survey rows 10, 12, 14, blockers C/C'): `pbPutResponse`, `pbDeleteRangeResponse`,
`pbCompactionResponse` (`InvKVConn.lean`) restated over their instances (`PbPutResponse.lean`,
`PbDeleteRangeResponse.lean`, `PbCompactionResponse.lean`), with the bridge `CodecAtE` to each, read through
`xToM` (the old model read off the content: `RespCodecBase.lean`'s `optHdrM`, `kvOfC`).

As `StringValueCodec.lean` (the template), but a **frozen reply** (`send = recv`, persistent, as the old
models): `xMsgU l m := ∃ c, (pbXC).data.roC l c ∗ ⌜xToM c = m ∧ c.header.isSome⌝`. The header's presence is
a fact of the content the old `recv` promises (`hdrFull` holds `h ≠ null`), so it is in the encodings'
`ok` too (and the receive clause gets it from the decoded content's uniqueness). The receive clause freezes
the decoded (owned) message by the instance's freeze law (#37's, a hypothesis). The old `send` (fields
`↦□`) does not give the new one (it lacks protobuf's runtime, `pbMsg`); the producer's route is
`xMsgU_of_lit`: the handler's struct literal with frozen sub-messages is an owned message by the instance's
intro law, frozen by the freeze law. `xMsgU_msg`: the new message gives the old one (the consumers keep
their proofs). `blank`, `own`, `wireLen` (the default `grpcMsgMax`) stay the old models'.

(#81 S6R, 2026-12-05, ledger of that date) The registered models' `send` is now this file's frozen message (`putRespSend`, `delRespSend`, `compactRespSend` in
`InvKVConn.lean`: the same text as `…U`'s with `roC` unfolded; the `…ToM` maps moved there); their `recv` stays the
field-wise form, which `…_msg` gives. The handlers reach the registered `send` from the server's runtime cells
(`client/v3/ReplySend.lean`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.RespCodecBase
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ### `PutResponse` (its header and its `PrevKv`) -/

/-- **The encodings of a `*pb.PutResponse` holding `m`** (heap-free). -/
def putRespRepEnc : PutRespM → List w8 → Prop :=
  wireEncRel putRespToM (fun c => putRespUfValid c ∧ c.header.isSome = true) putRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- A frozen (or nil) `PrevKv` holds the old model's previous key-value. -/
theorem optKv_prevIs (pk : Loc) (o : Option KvC) :
    optKv (GF := GF) pk o ⊢
      match o.map kvOfC with
      | none => iprop(⌜pk = null⌝)
      | some v => iprop(⌜pk ≠ null⌝ ∗ txn.kvIs pk v) := by
  cases o with
  | none => simp only [optKv, Option.map]; iintro H; iexact H
  | some k =>
    simp only [optKv, Option.map]
    iintro #H
    isplitr
    · unfold kvRoC
      icases H with ⟨%Hn, -⟩
      ipureintro; exact Hn
    · iapply kvRoC_kvIs
      iexact H

open Iris.ProofMode in
/-- **A decoded `KeyValue`, its `Key` field kept or frozen whole** (the receiver's choice, `recvOwn` of the KV
replies): what the caller of a KV method owns of a reply's key-value (`client.kvIsK`), or its frozen object. -/
theorem kvDecSt_keep (p : Loc) (k : KvC) (hu : ufWire kvSchema k.uf) :
    kvDecSt (GF := GF) p k ⊢ |={⊤}=> (client.kvIsK p (kvOfC k) ∧ (|={⊤}=> kvRoC p k)) := by
  unfold kvDecSt
  iintro ⟨%v, Hl, Hk, Hv, %Hvs, HUs, -, Hkc⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  obtain ⟨h2, h3, h4, h6⟩ := Hvs
  simp only at h2 h3 h4 h6 ⊢
  subst h2 h3 h4 h6
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CreateRevision with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ModRevision with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Version with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #H5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Lease with #H6
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imodintro
  isplit
  · unfold client.kvIsK kvOfC
    iexists ks, vs
    iframe Key Hk Hkc H2 H3 H4 H5 Hv H6
    ipureintro; exact Hl0
  · imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
    imod pbMsg_alloc mvccpb.KeyValue p st sc us k.uf ⊤
      (by show ufWire (pbSchemaOf mvccpb.KeyValue.ty) k.uf
          rw [pbSchemaOf_keyValue]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold kvRoC kvCells kvFields
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ks, vs
      iframe H1 H2 H3 H4 H5 H6 Hk Hv
    iframe Hpb
    ipureintro; exact hu

open Iris.ProofMode in
/-- `kvDecSt_keep` of a present or absent `KeyValue`. -/
theorem optKvDec_keep (p : Loc) (o : Option KvC) (hu : ∀ k, o = some k → ufWire kvSchema k.uf) :
    optKvDec (GF := GF) p o ⊢ |={⊤}=>
      ((match o.map kvOfC with
        | none => iprop(⌜p = null⌝)
        | some v => iprop(⌜p ≠ null⌝ ∗ client.kvIsK p v)) ∧ (|={⊤}=> optKv p o)) := by
  cases o with
  | none =>
    simp only [optKvDec, optKv, Option.map]
    iintro %H
    imodintro
    isplit
    · ipureintro; exact H
    · imodintro; ipureintro; exact H
  | some k =>
    simp only [optKvDec, optKv, Option.map]
    iintro H
    imod (kvDecSt_keep p k (hu k rfl)) $$ H with H
    imodintro
    isplit
    · ihave Hk := (and_elim_l (PROP := IProp GF)) $$ H
      iunfold client.kvIsK at Hk
      icases Hk with ⟨%ks, %vs, HK, #H1, Hcap, #H2, #H3, #H4, #H5, #H6, #H7, %hn⟩
      isplitr
      · ipureintro; exact hn
      unfold client.kvIsK
      iexists ks, vs
      iframe HK H1 Hcap H2 H3 H4 H5 H6 H7
      ipureintro; exact hn
    · iapply (and_elim_r (PROP := IProp GF)) $$ H

open Iris.ProofMode in
/-- **A decoded `PutResponse` is the caller's copy of the registered model** (`pbPutResponse`'s `recvOwn`):
field by field with its previous key-value's `Key` owned, or frozen whole, for sending on. -/
theorem putRespDecC_recvOwn (l : Loc) (c : PutRespC) (hs : c.header.isSome = true) :
    putRespDecC (GF := GF) l c ⊢ |={⊤}=> (⌜l ≠ null⌝ ∗
      (client.putRespMsgK l (putRespToM c) ∧ (|={⊤}=> putRespSend l (putRespToM c)))) := by
  unfold putRespDecC putRespDecSt
  iintro ⟨⟨%v, Hl, Hh, Hk, HUs, -⟩, %Hu⟩
  obtain ⟨hu0, hu1, hu2⟩ := Hu
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, pk, us, sc⟩
  simp only
  iStructNamed Hl
  ihave Hh' : |={⊤}=> optHdr (GF := GF) ph c.header $$ [Hh]
  · cases hh : c.header with
    | none => rw [hh] at hs; cases hs
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) ⊤)
      iexact Hh
  imod Hh' with #Hh
  imod (optKvDec_keep pk c.prevKv hu2) $$ Hk with Hk
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F2
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplit
  · unfold client.putRespMsgK
    isplitr
    · ipureintro; exact Hl0
    iexists ph, pk
    simp only [putRespToM]
    isplitr
    · iexact F1
    isplitr
    · iapply (optHdr_hdrFull ph c.header hs)
      iexact Hh
    isplitr
    · iexact F2
    iapply (and_elim_l (PROP := IProp GF)) $$ Hk
  · imod (and_elim_r (PROP := IProp GF)) $$ Hk with #Hk
    imod pbMsg_alloc etcdserverpb.PutResponse l st sc us c.uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.PutResponse.ty) c.uf
          rw [pbSchemaOf_putResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold putRespSend
    iexists c
    isplitr
    · unfold putRespRoC putRespSubs
      isplitr
      · ipureintro; exact Hl0
      isplitr
      · iexists ph, pk
        iframe F1 F2 Hh Hk
      iframe Hpb
      ipureintro; exact hu0
    · ipureintro; exact ⟨rfl, hs⟩

open Iris.ProofMode in
/-- **The registered `pbPutResponse` is protobuf's codec at `pbPutRespC`** (no hypothesis: its `send` is the
frozen object, and the caller's `recvOwn` comes of the decoder's own, `putRespDecC_recvOwn`). -/
theorem pbPutResponse_codecAt :
    (pbPutResponse (GF := GF)).CodecAtE putRespRepEnc pbPutRespC pbPutRespO putRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbPutRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    change putRespSend l m ⊢ _
    unfold putRespSend
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := putRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbPutRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨Hu, hs⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      simp only [pbPutResponse]
      unfold putRespSend
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.PutResponse)) ⊢ putRespAny l
    unfold putRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbPutRespC_ufValid c').2 hu') heq.symm
    exact putRespDecC_recvOwn l c (by rw [← hcc]; exact hs')

end defs

/-! ### `DeleteRangeResponse` (its header, `Deleted` and `PrevKvs`) -/

/-- **The encodings of a `*pb.DeleteRangeResponse` holding `m`** (heap-free). -/
def delRespRepEnc : DelRespM → List w8 → Prop :=
  wireEncRel delRespToM (fun c => delRangeRespUfValid c ∧ c.header.isSome = true) delRangeRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.DeleteRangeResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply). -/
def delRespMsgU (l : Loc) (m : DelRespM) : IProp GF :=
  iprop(∃ c : DelRangeRespC, (pbDelRangeRespC (GF := GF)).data.roC l c ∗
    ⌜delRespToM c = m ∧ c.header.isSome = true⌝)

instance delRespMsgU_persistent (l : Loc) (m : DelRespM) : Persistent (delRespMsgU (GF := GF) l m) := by
  unfold delRespMsgU; rw [pbDelRangeRespC_roC]; infer_instance

/-- **`pbDeleteRangeResponse` restated over the instance** (`delRespMsgU` its `send` and `recv`; its `recvOwn`
`True`, not yet the registered model's owned `Key` fields of #100: that needs the instance's `decC` to hand the
key-values out owned). -/
def pbDeleteRangeResponseU : ProtoMsg GF :=
  { pbDeleteRangeResponse with send := delRespMsgU, recv := delRespMsgU,
                               recv_persistent := fun l m => delRespMsgU_persistent l m,
                               recvOwn := fun _ _ => iprop(True) }

theorem pbDeleteRangeResponseU_send : (pbDeleteRangeResponseU (GF := GF)).send = delRespMsgU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `DeleteRangeResponse` can be frozen. -/
abbrev delRangeRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : DelRangeRespC),
    (pbDelRangeRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbDelRangeRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The restated message gives the old one** (a consumer's proof is kept at the switch). -/
theorem delRespMsgU_msg (l : Loc) (m : DelRespM) : delRespMsgU (GF := GF) l m ⊢ delRespMsg l m := by
  unfold delRespMsgU
  rw [pbDelRangeRespC_roC]
  unfold delRangeRespRoC delRangeRespSubs delRespMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #Hps, #Hh, #Hks⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  simp only [delRespToM]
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
  · iexact Hps
  iapply (kvsRoC_kvsIs ps c.prevKvs)
  iexact Hks

open Iris.ProofMode in
/-- **The producer's route to the restated message**: a struct literal with a frozen header and frozen
`PrevKvs` elements is an owned message (the instance's intro law), frozen by the instance's freeze law. -/
theorem delRespMsgU_of_lit (hfz : delRangeRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.DeleteRangeResponse) (h : HdrC) (ps : List Loc) (ks : List KvC) (ds du : DFrac)
    (uf : List w8) (hu : ufWire delRangeRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.PrevKvs' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, kvRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> delRespMsgU (GF := GF) l ⟨hdrMOfC h, v.Deleted', ks.map kvOfC⟩ := by
  have hfz' : delRangeRespOwnC l ⟨some h, v.Deleted', ks, uf⟩ ⊢
      |={⊤}=> delRangeRespRoC (GF := GF) l ⟨some h, v.Deleted', ks, uf⟩ := hfz l _
  iintro H
  ihave Ho := delRangeRespOwnC_intro l v (some h) ps ks ds du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold delRespMsgU
  rw [pbDelRangeRespC_roC]
  iexists (⟨some h, v.Deleted', ks, uf⟩ : DelRangeRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbDeleteRangeResponse` is protobuf's codec at `pbDelRangeRespC`** (given the instance's
freeze law). -/
theorem pbDeleteRangeResponseU_codecAt (hfz : delRangeRespFreezeLaw (GF := GF)) :
    (pbDeleteRangeResponseU (GF := GF)).CodecAtE delRespRepEnc pbDelRangeRespC pbDelRangeRespO
      delRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbDelRangeRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbDeleteRangeResponseU_send]
    unfold delRespMsgU
    rw [pbDelRangeRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := delRangeRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbDelRangeRespC_roC]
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
    change iprop(l ↦ (zero_val etcdserverpb.DeleteRangeResponse)) ⊢ delRangeRespAny l
    unfold delRangeRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbDelRangeRespC_ufValid c').2 hu') heq.symm
    have hs : c.header.isSome = true := by rw [← hcc]; exact hs'
    have hfz' : delRangeRespOwnC l c ⊢ |={⊤}=> delRangeRespRoC (GF := GF) l c := hfz l c
    change delRangeRespOwnC l c ⊢ |={⊤}=> iprop(delRespMsgU l (delRespToM c) ∗ True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold delRespMsgU
      rw [pbDelRangeRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hs⟩
    · ipureintro; trivial

end defs

/-! ### `CompactionResponse` (its header only) -/

/-- **The encodings of a `*pb.CompactionResponse` holding `m`** (heap-free): `compactRespEnc` of a content whose model is
`m`, with valid unknown fields and a header. -/
def compactRespRepEnc : CompactRespM → List w8 → Prop :=
  wireEncRel compactRespToM (fun c => compactRespUfValid c ∧ c.header.isSome = true) compactRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.CompactionResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply): the instance's
frozen message at a content whose model is `m`, with a header. -/
def compactRespMsgU (l : Loc) (m : CompactRespM) : IProp GF :=
  iprop(∃ c : CompactRespC, (pbCompactRespC (GF := GF)).data.roC l c ∗ ⌜compactRespToM c = m ∧ c.header.isSome = true⌝)

instance compactRespMsgU_persistent (l : Loc) (m : CompactRespM) : Persistent (compactRespMsgU (GF := GF) l m) := by
  unfold compactRespMsgU; rw [pbCompactRespC_roC]; infer_instance

/-- **`pbCompactionResponse` restated over the instance** (`compactRespMsgU` its `send` and `recv`). -/
def pbCompactionResponseU : ProtoMsg GF :=
  { pbCompactionResponse with
    send := compactRespMsgU, recv := compactRespMsgU, recv_persistent := fun l m => compactRespMsgU_persistent l m }

theorem pbCompactionResponseU_send : (pbCompactionResponseU (GF := GF)).send = compactRespMsgU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `CompactionResponse` can be frozen. -/
abbrev compactRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : CompactRespC),
    (pbCompactRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbCompactRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The restated message gives the old one** (a consumer's proof is kept at the switch): the frozen
message's `Header` cell and its frozen header's fields. -/
theorem compactRespMsgU_msg (l : Loc) (m : CompactRespM) : compactRespMsgU (GF := GF) l m ⊢ compactRespMsg l m := by
  unfold compactRespMsgU
  rw [pbCompactRespC_roC]
  unfold compactRespRoC compactRespSubs compactRespMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ph, #Hph, #Hh⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  simp only [compactRespToM]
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
theorem compactRespMsgU_of_lit (hfz : compactRespFreezeLaw (GF := GF)) (l : Loc) (v : etcdserverpb.CompactionResponse)
    (h : HdrC) (du : DFrac) (uf : List w8) (hu : ufWire compactRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> compactRespMsgU (GF := GF) l ⟨hdrMOfC h⟩ := by
  have hfz' : compactRespOwnC l ⟨some h, uf⟩ ⊢ |={⊤}=> compactRespRoC (GF := GF) l ⟨some h, uf⟩ := hfz l _
  iintro H
  ihave Ho := compactRespOwnC_intro l v (some h) du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold compactRespMsgU
  rw [pbCompactRespC_roC]
  iexists (⟨some h, uf⟩ : CompactRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbCompactionResponse` is protobuf's codec at `pbCompactRespC`** (given the instance's freeze law). -/
theorem pbCompactionResponseU_codecAt (hfz : compactRespFreezeLaw (GF := GF)) :
    (pbCompactionResponseU (GF := GF)).CodecAtE compactRespRepEnc pbCompactRespC pbCompactRespO compactRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbCompactRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbCompactionResponseU_send]
    unfold compactRespMsgU
    rw [pbCompactRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := compactRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbCompactRespC_roC]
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
    change iprop(l ↦ (zero_val etcdserverpb.CompactionResponse)) ⊢ compactRespAny l
    unfold compactRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbCompactRespC_ufValid c').2 hu') heq.symm
    have hs : c.header.isSome = true := by rw [← hcc]; exact hs'
    have hfz' : compactRespOwnC l c ⊢ |={⊤}=> compactRespRoC (GF := GF) l c := hfz l c
    change compactRespOwnC l c ⊢ |={⊤}=> iprop(compactRespMsgU l (compactRespToM c) ∗ True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold compactRespMsgU
      rw [pbCompactRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hs⟩
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial
