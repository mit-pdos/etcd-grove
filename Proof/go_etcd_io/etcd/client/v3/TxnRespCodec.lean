/-
**`TxnResponse`'s grpc reply model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2, §2.5; survey row 13, blockers C/C'/H): `pbTxnResponse` (`InvKVConn.lean`) restated
over its instance (`etcdserverpb/PbTxnResponse.lean`, `PbTxnResponseOwn.lean`: `TxnResponse` and `ResponseOp`
one nested inductive, `TxnRespC`), with the bridge `CodecAtE`, read through `txnRespToM`.

The model is read off the content by structural recursion, as the instance's own functions
(`txnRespToM`/`respOpToM`/`respOpsToM`, mutual): the outer header's model, `Succeeded`, and each operation's
response by its member (a nested response's header by its revision only, as the old `OpRespM`). The old
model has no `ResponseOp` without a member and holds every header (outer and nested) non-nil: those are
facts of the content (`txnRespOkM`, recursive), in the encodings' `ok` and in the restated message.

`send = recv` is the instance's frozen message at a content whose model is `m` and which meets `txnRespOkM`
(as `KVRespCodec.lean`'s frozen replies). The decoded message is frozen by #37's landed freeze law
(`txnRespOwnC_freeze`). The restated message gives the old one (`txnRespMsgU_msg`, by structural recursion,
`respOpRoC_msg`/`txnRespRoC_inner`/`respOpsRoC_msg`).

**Not here: the producer's route.** The instance has no intro law for `txnRespOwnC` (a struct literal with
a frozen header and frozen `ResponseOp` elements is an owned `TxnResponse`, as `rangeRespOwnC_intro`), nor
for `respOpOwnC`; the handler's literal cannot reach the restated `send` through the instance's exported
laws. An ask for #37: `txnRespOwnC_intro`, `respOpOwnC_intro` (one per member), and `respOpOwnC`'s freeze law.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ## The model read off the content, and the content facts the old model holds (heap-free) -/

mutual
/-- **A `*pb.TxnResponse`'s model, read off its content.** -/
def txnRespToM : TxnRespC → TxnRespM
  | .mk h s rs _ => ⟨optHdrM h, s, respOpsToM rs⟩
/-- **A `*pb.ResponseOp`'s model, read off its content** (a nested header by its revision; a `ResponseOp`
without a member, which the old model has no case for, read as an empty range: `respOpOkM` rules it out). -/
def respOpToM : RespOpC → OpRespM
  | ⟨none, _⟩ => .range 0 [] false 0
  | ⟨some (.range r), _⟩ => .range (optHdrM r.header).revision (r.kvs.map kvOfC) r.more r.count
  | ⟨some (.put r), _⟩ => .put (optHdrM r.header).revision (r.prevKv.map kvOfC)
  | ⟨some (.delRange r), _⟩ => .delete (optHdrM r.header).revision r.deleted (r.prevKvs.map kvOfC)
  | ⟨some (.txn t), _⟩ => .txn (txnRespToM t).hdr.revision (txnRespToM t).succeeded (txnRespToM t).resps
/-- Each operation's response's model. -/
def respOpsToM : List RespOpC → List OpRespM
  | [] => []
  | c :: cs => respOpToM c :: respOpsToM cs
end

mutual
/-- **The content facts the old model holds**: every header present (outer and nested), every
`ResponseOp` with a member. -/
def txnRespOkM : TxnRespC → Prop
  | .mk h _ rs _ => h.isSome = true ∧ respOpsOkM rs
def respOpOkM : RespOpC → Prop
  | ⟨none, _⟩ => False
  | ⟨some (.range r), _⟩ => r.header.isSome = true
  | ⟨some (.put r), _⟩ => r.header.isSome = true
  | ⟨some (.delRange r), _⟩ => r.header.isSome = true
  | ⟨some (.txn t), _⟩ => txnRespOkM t
def respOpsOkM : List RespOpC → Prop
  | [] => True
  | c :: cs => respOpOkM c ∧ respOpsOkM cs
end

/-- **The encodings of a `*pb.TxnResponse` holding `m`** (heap-free): `txnRespEnc` of a content whose model
is `m`, within protobuf's recursion limit (it marshals), with valid unknown fields at every level and the
old model's facts (`txnRespOkM`). -/
def txnRespRepEnc : TxnRespM → List w8 → Prop :=
  wireEncRel txnRespToM
    (fun t => txnRespDepth t ≤ pbRecursionLimit ∧ txnRespUfOk t ∧ txnRespOkM t) txnRespEnc

/-! ## The nesting of a reply's model -/

mutual
/-- **An operation's response's nesting** in a `*pb.TxnResponse` (its `ResponseOp` included), as the old model
holds it (every header present): a range's, put's or delete's `3` (the `ResponseOp`, its member, the
member's header and key-values), a nested transaction's one above its `TxnResponse`'s. -/
def opRespMDepth : OpRespM → Nat
  | .txn _ _ ms => 2 + max 1 (opRespsMDepth ms)
  | _ => 3
/-- The responses' deepest nesting (`0` for none). -/
def opRespsMDepth : List OpRespM → Nat
  | [] => 0
  | m :: ms => max (opRespMDepth m) (opRespsMDepth ms)
end

/-- **A reply's nesting as a `*pb.TxnResponse`** (`txnRespDepth` on the model: the response, its header, its
operations' responses). -/
def txnRespMDepth (m : TxnRespM) : Nat := 1 + max 1 (opRespsMDepth m.resps)

theorem rangeRespDepth_le_two (r : RangeRespC) : rangeRespDepth r ≤ 2 := by
  unfold rangeRespDepth; split <;> omega
theorem putRespDepth_le_two (r : PutRespC) : putRespDepth r ≤ 2 := by
  unfold putRespDepth; split <;> omega
theorem delRangeRespDepth_le_two (r : DelRangeRespC) : delRangeRespDepth r ≤ 2 := by
  unfold delRangeRespDepth; split <;> omega

mutual
theorem respOpDepth_le_model : ∀ c : RespOpC, respOpDepth c ≤ opRespMDepth (respOpToM c)
  | ⟨none, _⟩ => by simp only [respOpDepth, respOpToM, opRespMDepth]; omega
  | ⟨some (.range r), _⟩ => by
    have := rangeRespDepth_le_two r
    simp only [respOpDepth, respOpToM, opRespMDepth]; omega
  | ⟨some (.put r), _⟩ => by
    have := putRespDepth_le_two r
    simp only [respOpDepth, respOpToM, opRespMDepth]; omega
  | ⟨some (.delRange r), _⟩ => by
    have := delRangeRespDepth_le_two r
    simp only [respOpDepth, respOpToM, opRespMDepth]; omega
  | ⟨some (.txn t), _⟩ => by
    have h := txnRespDepth_le_model t
    simp only [respOpDepth, respOpToM, opRespMDepth]
    simp only [txnRespMDepth] at h
    omega
/-- **A `TxnResponse`'s nesting is at most its model's.** -/
theorem txnRespDepth_le_model : ∀ t : TxnRespC, txnRespDepth t ≤ txnRespMDepth (txnRespToM t)
  | .mk h _ rs _ => by
    have h1 := respOpsDepth_le_model rs
    simp only [txnRespDepth, txnRespToM, txnRespMDepth]
    split <;> omega
theorem respOpsDepth_le_model : ∀ cs : List RespOpC, respOpsDepth cs ≤ opRespsMDepth (respOpsToM cs)
  | [] => by simp [respOpsDepth, respOpsToM, opRespsMDepth]
  | c :: cs => by
    have h1 := respOpDepth_le_model c
    have h2 := respOpsDepth_le_model cs
    simp only [respOpsDepth, respOpsToM, opRespsMDepth]; omega
end

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

/-! ## The restated model -/

/-- **A `*pb.TxnResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply), nested within
protobuf-go's recursion limit. At this type the instance's `marshals` means "encodes and round-trips": its
depth part is decode-only (protobuf-go's `Marshal` does not check the recursion limit), so a content nested
too deep does not make `Marshal` refuse, and the sender proves its content marshals
(`pbTxnResponseU_sendMarshals`, the strict send clause; coordinator-E, #81 7427255871). A reply answering a
request is at most one level deeper than it (`txnRespDepth_le_of_answer`). -/
def txnRespMsgU (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(∃ t : TxnRespC, (pbTxnRespC (GF := GF)).data.roC l t ∗
    ⌜txnRespToM t = m ∧ txnRespOkM t ∧ txnRespDepth t ≤ pbRecursionLimit⌝)

instance txnRespMsgU_persistent (l : Loc) (m : TxnRespM) : Persistent (txnRespMsgU (GF := GF) l m) := by
  unfold txnRespMsgU; rw [pbTxnRespC_roC]; infer_instance

/-- **`pbTxnResponse` restated over the instance** (`txnRespMsgU` its `send` and `recv`). -/
def pbTxnResponseU : ProtoMsg GF :=
  { pbTxnResponse with send := txnRespMsgU, recv := txnRespMsgU,
                       recv_persistent := fun l m => txnRespMsgU_persistent l m }

theorem pbTxnResponseU_send : (pbTxnResponseU (GF := GF)).send = txnRespMsgU := rfl

/-! ## The restated message gives the old one -/

/-- A present frozen header: non-nil, its revision. -/
theorem optHdr_rev (ph : Loc) (o : Option HdrC) (hs : o.isSome = true) :
    optHdr (GF := GF) ph o ⊢
      ⌜ph ≠ null⌝ ∗ structFieldRef etcdserverpb.ResponseHeader go!"Revision" ph ↦□ (optHdrM o).revision := by
  iintro #H
  ihave #F := optHdr_hdrFull ph o hs $$ H
  iunfold hdrFull at F
  icases F with ⟨%Hn, -, -, #Hr, -, -⟩
  isplitr
  · ipureintro; exact Hn
  iexact Hr

theorem rangeRespRoC_is (q : Loc) (r : RangeRespC) (hs : r.header.isSome = true) :
    rangeRespRoC (GF := GF) q r ⊢
      txn.rangeResponseIs q (optHdrM r.header).revision (r.kvs.map kvOfC) r.more r.count := by
  unfold rangeRespRoC rangeRespSubs txn.rangeResponseIs
  iintro ⟨%Hn, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #Hh, #Hk⟩, -, -⟩
  ihave #R := optHdr_rev ph r.header hs $$ Hh
  icases R with ⟨%Hph, #Hrev⟩
  isplitr
  · ipureintro; exact Hn
  iexists ph, ss, ps
  isplitr
  · iexact H1
  isplitr
  · ipureintro; exact Hph
  isplitr
  · iexact Hrev
  isplitr
  · iexact H2
  isplitr
  · iexact H3
  isplitr
  · iapply (kvsRoC_kvsIs ps r.kvs)
    iexact Hk
  isplitr
  · iexact H4
  iexact H5

theorem putRespRoC_is (q : Loc) (r : PutRespC) (hs : r.header.isSome = true) :
    putRespRoC (GF := GF) q r ⊢ txn.putResponseIs q (optHdrM r.header).revision (r.prevKv.map kvOfC) := by
  unfold putRespRoC putRespSubs txn.putResponseIs
  iintro ⟨%Hn, ⟨%ph, %pk, #H1, #H2, #Hh, #Hk⟩, -, -⟩
  ihave #R := optHdr_rev ph r.header hs $$ Hh
  icases R with ⟨%Hph, #Hrev⟩
  isplitr
  · ipureintro; exact Hn
  iexists ph, pk
  isplitr
  · iexact H1
  isplitr
  · ipureintro; exact Hph
  isplitr
  · iexact Hrev
  isplitr
  · iexact H2
  iapply (optKv_prevIs pk r.prevKv)
  iexact Hk

theorem delRangeRespRoC_is (q : Loc) (r : DelRangeRespC) (hs : r.header.isSome = true) :
    delRangeRespRoC (GF := GF) q r ⊢
      ⌜q ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
        structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" q ↦□ h ∗ ⌜h ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (optHdrM r.header).revision ∗
        structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" q ↦□ r.deleted ∗
        structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" q ↦□ sl ∗ sl ↦*□ ps ∗
        txn.kvsIs ps (r.prevKvs.map kvOfC) := by
  unfold delRangeRespRoC delRangeRespSubs
  iintro ⟨%Hn, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  ihave #R := optHdr_rev ph r.header hs $$ Hh
  icases R with ⟨%Hph, #Hrev⟩
  isplitr
  · ipureintro; exact Hn
  iexists ph, ss, ps
  isplitr
  · iexact H1
  isplitr
  · ipureintro; exact Hph
  isplitr
  · iexact Hrev
  isplitr
  · iexact H2
  isplitr
  · iexact H3
  isplitr
  · iexact H4
  iapply (kvsRoC_kvsIs ps r.prevKvs)
  iexact Hk

/-- **A nested `*pb.TxnResponse` `r`, as the old `opRespMsg`'s `txn` case holds it**: non-nil, its header's
revision, `Succeeded`, its responses. -/
def txnRespInner (r : Loc) (rev : w64) (ok : Bool) (resps : List OpRespM) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ ok ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
    opRespsMsg ps resps)

instance txnRespInner_persistent (r : Loc) (rev : w64) (ok : Bool) (resps : List OpRespM) :
    Persistent (txnRespInner (GF := GF) r rev ok resps) := by
  unfold txnRespInner; infer_instance

mutual
/-- **A frozen `ResponseOp` holds its model** (the old `opRespMsg`; by structural recursion). -/
theorem respOpRoC_msg (p : Loc) : ∀ c : RespOpC, respOpOkM c →
    respOpRoC (GF := GF) p c ⊢ opRespMsg p (respOpToM c)
  | ⟨none, _⟩, hok => by simp only [respOpOkM] at hok
  | ⟨some (.range r), uf⟩, hok => by
    simp only [respOpRoC, respOpURo, respOpToM, opRespMsg]
    simp only [respOpOkM] at hok
    iintro ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    obtain ⟨rfl, -⟩ := Hw
    isplitr
    · ipureintro; exact Hn
    iexists w, q
    isplitr
    · iexact Hf
    isplitr
    · iexact Hq
    iapply (rangeRespRoC_is q r hok)
    iexact Hr
  | ⟨some (.put r), uf⟩, hok => by
    simp only [respOpRoC, respOpURo, respOpToM, opRespMsg]
    simp only [respOpOkM] at hok
    iintro ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    obtain ⟨rfl, -⟩ := Hw
    isplitr
    · ipureintro; exact Hn
    iexists w, q
    isplitr
    · iexact Hf
    isplitr
    · iexact Hq
    iapply (putRespRoC_is q r hok)
    iexact Hr
  | ⟨some (.delRange r), uf⟩, hok => by
    simp only [respOpRoC, respOpURo, respOpToM, opRespMsg]
    simp only [respOpOkM] at hok
    iintro ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    obtain ⟨rfl, -⟩ := Hw
    ihave #D := delRangeRespRoC_is q r hok $$ Hr
    icases D with ⟨%Hq0, %ph, %ss, %ps, #D1, %Hph, #Hrev, #D2, #D3, #D4, #Dk⟩
    isplitr
    · ipureintro; exact Hn
    iexists w, q
    isplitr
    · iexact Hf
    isplitr
    · iexact Hq
    isplitr
    · ipureintro; exact Hq0
    iexists ph, ss, ps
    isplitr
    · iexact D1
    isplitr
    · ipureintro; exact Hph
    isplitr
    · iexact Hrev
    isplitr
    · iexact D2
    isplitr
    · iexact D3
    isplitr
    · iexact D4
    iexact Dk
  | ⟨some (.txn t), uf⟩, hok => by
    simp only [respOpRoC, respOpURo, respOpToM, opRespMsg]
    simp only [respOpOkM] at hok
    iintro ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    obtain ⟨rfl, -⟩ := Hw
    ihave #I := txnRespRoC_inner q t hok $$ Hr
    iunfold txnRespInner at I
    icases I with ⟨%Hq0, %h, %sl, %ps, #T1, %Th, #T2, #T3, #T4, #T5, #T6⟩
    isplitr
    · ipureintro; exact Hn
    iexists w, q, h, sl, ps
    isplitr
    · iexact Hf
    isplitr
    · iexact Hq
    isplitr
    · ipureintro; exact Hq0
    isplitr
    · iexact T1
    isplitr
    · ipureintro; exact Th
    isplitr
    · iexact T2
    isplitr
    · iexact T3
    isplitr
    · iexact T4
    isplitr
    · iexact T5
    iexact T6
/-- **A frozen nested `TxnResponse` holds its model** (the old `opRespMsg`'s `txn` case). -/
theorem txnRespRoC_inner (q : Loc) : ∀ t : TxnRespC, txnRespOkM t →
    txnRespRoC (GF := GF) q t ⊢
      txnRespInner q (txnRespToM t).hdr.revision (txnRespToM t).succeeded (txnRespToM t).resps
  | .mk h s rs uf, hok => by
    simp only [txnRespOkM] at hok
    simp only [txnRespRoC, txnRespToM, txnRespInner]
    iintro ⟨%Hn, ⟨%ph, %s3, %ps3, #A1, #A2, #A3, #A4, #A5, #A6⟩, -, -⟩
    ihave #R := optHdr_rev ph h hok.1 $$ A2
    icases R with ⟨%Hph, #Hrev⟩
    ihave #Rs := respOpsRoC_msg ps3 rs hok.2 $$ A6
    isplitr
    · ipureintro; exact Hn
    iexists ph, s3, ps3
    isplitr
    · iexact A1
    isplitr
    · ipureintro; exact Hph
    isplitr
    · iexact Hrev
    isplitr
    · iexact A3
    isplitr
    · iexact A4
    isplitr
    · iexact A5
    iexact Rs
/-- **Frozen `ResponseOp`s hold their models, in order** (the old `opRespsMsg`). -/
theorem respOpsRoC_msg : ∀ (ps : List Loc) (cs : List RespOpC), respOpsOkM cs →
    respOpsRoC (GF := GF) ps cs ⊢ opRespsMsg ps (respOpsToM cs)
  | [], [], _ => by
    simp only [respOpsRoC, respOpsToM, opRespsMsg]
    iintro -; itrivial
  | q :: qs, c :: cs, hok => by
    simp only [respOpsOkM] at hok
    simp only [respOpsRoC, respOpsToM, opRespsMsg]
    iintro ⟨#A, #B⟩
    isplitr
    · iapply (respOpRoC_msg q c hok.1); iexact A
    iapply (respOpsRoC_msg qs cs hok.2); iexact B
  | [], _ :: _, _ => by simp only [respOpsRoC]; iintro %h; exact h.elim
  | _ :: _, [], _ => by simp only [respOpsRoC]; iintro %h; exact h.elim
end

/-- **A frozen `TxnResponse` holds its model** (the old `txnRespMsg`: its header in full). -/
theorem txnRespRoC_msg (l : Loc) : ∀ t : TxnRespC, txnRespOkM t →
    txnRespRoC (GF := GF) l t ⊢ txnRespMsg l (txnRespToM t)
  | .mk h s rs uf, hok => by
    simp only [txnRespOkM] at hok
    simp only [txnRespRoC, txnRespToM]
    unfold txnRespMsg
    iintro ⟨%Hn, ⟨%ph, %s3, %ps3, #A1, #A2, #A3, #A4, #A5, #A6⟩, -, -⟩
    ihave #Rs := respOpsRoC_msg ps3 rs hok.2 $$ A6
    isplitr
    · ipureintro; exact Hn
    iexists ph, s3, ps3
    isplitr
    · iexact A1
    isplitr
    · iapply (optHdr_hdrFull ph h hok.1)
      iexact A2
    isplitr
    · iexact A3
    isplitr
    · iexact A4
    isplitr
    · iexact A5
    iexact Rs

/-- **The restated message gives the old one** (a consumer's proof is kept at the switch). -/
theorem txnRespMsgU_msg (l : Loc) (m : TxnRespM) : txnRespMsgU (GF := GF) l m ⊢ txnRespMsg l m := by
  unfold txnRespMsgU
  rw [pbTxnRespC_roC]
  iintro ⟨%t, #Ht, %Hm⟩
  obtain ⟨rfl, hok, -⟩ := Hm
  iapply (txnRespRoC_msg l t hok)
  iexact Ht

/-! ## The bridge -/

/-- **The restated `pbTxnResponse`'s sends marshal** (the strict send clause, `SendMarshalsW`, at the
identity projection): a sender's content is within the recursion limit (`txnRespMsgU`), which `Marshal` does
not check (no `PbMarshalFailOk` at this instance). -/
theorem pbTxnResponseU_sendMarshals :
    (pbTxnResponseU (GF := GF)).SendMarshalsW (fun m => m) txnRespRepEnc pbTxnRespC pbTxnRespO txnRespToM := by
  intro l m
  rw [pbTxnResponseU_send]
  unfold txnRespMsgU
  rw [pbTxnRespC_roC]
  iintro ⟨%t, #Ht, %Hm⟩
  obtain ⟨rfl, hok, hd⟩ := Hm
  ihave %Hu := txnRespRoC_valid l t $$ Ht
  iexists PbHold.frozen, t
  simp only [pbHeld, pbTxnRespC_roC]
  isplitr
  · ipureintro
    exact ⟨rfl, hd, ⟨t, rfl, ⟨hd, Hu, hok⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
  isplitr
  · iexact Ht
  · iintro -
    iexists t
    isplitr
    · iexact Ht
    · ipureintro; exact ⟨rfl, hok, hd⟩

/-- **The restated `pbTxnResponse` is protobuf's codec at `pbTxnRespC`** (closed: the instance's freeze law
is #37's). -/
theorem pbTxnResponseU_codecAt :
    (pbTxnResponseU (GF := GF)).CodecAtE txnRespRepEnc pbTxnRespC pbTxnRespO txnRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨t, rfl, ⟨hm, hu, -⟩, rfl⟩
    exact ⟨t, rfl, hm, (pbTxnRespC_ufValid t).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back; its content marshals
    exact ProtoMsg.sendMarshalsW_send pbTxnResponseU_sendMarshals
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.TxnResponse)) ⊢ txnRespAny l
    unfold txnRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by #37's law
    intro l t _ huniq henc
    obtain ⟨t', ht', ⟨hm', hu', hok'⟩, heq⟩ := henc
    have htt : t' = t := huniq t' hm' ((pbTxnRespC_ufValid t').2 hu') heq.symm
    subst htt
    have hf : txnRespOwnC (GF := GF) l t' ⊢ |={⊤}=> txnRespRoC l t' := txnRespOwnC_freeze l t' ⊤
    change txnRespOwnC l t' ⊢ |={⊤}=> iprop(txnRespMsgU l (txnRespToM t') ∗ True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold txnRespMsgU
      rw [pbTxnRespC_roC]
      iexists t'
      iframe Hr
      ipureintro; exact ⟨rfl, hok', hm'⟩
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial
