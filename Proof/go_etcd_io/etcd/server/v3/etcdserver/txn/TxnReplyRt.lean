/-
**A transaction reply's runtime cells** (#81 route R-W, D6'; F1's fix, coordinator-E #81 7431743772): as
`ReplyRt.lean` for the put, delete and range replies, what the server's own posts carry of a fresh
`*pb.TxnResponse` beside the shared read-only view (`txn.txnResponseIs`), never inside it: both levels'
hidden cells in protobuf's invariant and every element frozen as protobuf's `ResponseOp` (`respOpsRoC`,
recursive over the response tree: a nested reply frozen with its header, whose ids nothing fills, F3).
With the header's owned ids (`txn.respHdrOwn`), they make the reply the lent view `dispatch`'s deferred
`proto.Size` takes (`txn.txnRespRt_lent`: `txnRespLent`, `PbTxnResponseLent.lean`).

`executeTxn` builds `respsRt` element by element from `newTxnResp`'s skeleton (`opSkel`: every level's
`pbMsg`, a nested header's ids read-only) and the replies of `put`, `deleteRange` and `executeRange`
(their runtime cells, `ReplyRt.lean`), with the lemmas below.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ReplyRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvTxn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseLent
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*pb.TxnResponse`'s elements, frozen** (persistent): its `Responses` slice read-only, each element
frozen as protobuf's `ResponseOp` (at some contents: the shared view gives the model's) with no unknown fields at
any level (`respOpsUfNil`; #81 FIT (A) step 3a, ledger 2026-12-06: what bounds the reply's size). -/
def txn.respsRt (resp : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc) (cs : List RespOpC),
    resp.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ sl ∗ sl ↦*□ ps ∗ respOpsRoC ps cs ∗
    ⌜respOpsUfNil cs⌝)

instance txn.respsRt_persistent (resp : Loc) : Persistent (txn.respsRt (GF := GF) resp) := by
  unfold txn.respsRt
  have : ∀ ps cs, Persistent (respOpsRoC (GF := GF) ps cs) := respOpsRoC_pers
  infer_instance

/-- **A fresh `*pb.TxnResponse`'s runtime cells** (persistent; beside `txn.txnResponseIs`): both levels'
hidden cells in protobuf's invariant, unknown fields nil, and its elements frozen (`txn.respsRt`). -/
def txn.txnRespRt (resp : Loc) : IProp GF :=
  iprop(pbMsg etcdserverpb.TxnResponse resp [] ∗ ∃ h : Loc,
    resp.[etcdserverpb.TxnResponse, go!"Header"] ↦□ h ∗ pbMsg etcdserverpb.ResponseHeader h [] ∗
    txn.respsRt resp)

instance txn.txnRespRt_persistent (resp : Loc) : Persistent (txn.txnRespRt (GF := GF) resp) := by
  unfold txn.txnRespRt; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem txn.respOpsRoC_nil : ⊢ respOpsRoC (GF := GF) [] [] := by
  simp only [respOpsRoC]; itrivial

/-- One more frozen element. -/
theorem txn.respOpsRoC_snoc (p : Loc) (c : RespOpC) : ∀ (ps : List Loc) (cs : List RespOpC),
    respOpsRoC (GF := GF) ps cs ∗ respOpRoC p c ⊢ respOpsRoC (ps ++ [p]) (cs ++ [c])
  | [], [] => by
    simp only [List.nil_append, respOpsRoC]
    iintro ⟨-, H⟩
    iframe H
  | q :: qs, d :: ds => by
    have ih := txn.respOpsRoC_snoc p c qs ds
    simp only [List.cons_append, respOpsRoC]
    iintro ⟨⟨Hq, H⟩, Hp⟩
    iframe Hq
    iapply ih $$ [H Hp]
    iframe
  | [], _ :: _ => by simp only [respOpsRoC]; iintro ⟨H, -⟩; iexfalso; iexact H
  | _ :: _, [] => by simp only [respOpsRoC]; iintro ⟨H, -⟩; iexfalso; iexact H

/-- **An answered element, frozen** (a range's: its skeleton's cells, the wrapper's field made read-only,
the reply frozen). -/
theorem txn.respOpRoC_range (p w q : Loc) (c : RangeRespC) :
    ⌜p ≠ null⌝ -∗ pbMsg (GF := GF) etcdserverpb.ResponseOp p [] -∗ ⌜w ≠ null⌝ -∗
      p.[etcdserverpb.ResponseOp, go!"Response"] ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w : GoInterface) -∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ q -∗ rangeRespRoC q c -∗
    respOpRoC p ⟨some (.range c), []⟩ := by
  iintro %Hp #Hpb %Hw #Hu #Hq #Hc
  simp only [respOpRoC, respOpURo]
  iframe Hpb
  isplitl []; · ipureintro; exact Hp
  isplitl
  · iexists _
    iframe Hu
    iexists w, q
    iframe Hq Hc
    ipureintro; exact ⟨rfl, Hw⟩
  ipureintro; exact ufWire_nil _

/-- **An answered element, frozen** (a put's). -/
theorem txn.respOpRoC_put (p w q : Loc) (c : PutRespC) :
    ⌜p ≠ null⌝ -∗ pbMsg (GF := GF) etcdserverpb.ResponseOp p [] -∗ ⌜w ≠ null⌝ -∗
      p.[etcdserverpb.ResponseOp, go!"Response"] ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w : GoInterface) -∗
      w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦□ q -∗ putRespRoC q c -∗
    respOpRoC p ⟨some (.put c), []⟩ := by
  iintro %Hp #Hpb %Hw #Hu #Hq #Hc
  simp only [respOpRoC, respOpURo]
  iframe Hpb
  isplitl []; · ipureintro; exact Hp
  isplitl
  · iexists _
    iframe Hu
    iexists w, q
    iframe Hq Hc
    ipureintro; exact ⟨rfl, Hw⟩
  ipureintro; exact ufWire_nil _

/-- **An answered element, frozen** (a delete's). -/
theorem txn.respOpRoC_delRange (p w q : Loc) (c : DelRangeRespC) :
    ⌜p ≠ null⌝ -∗ pbMsg (GF := GF) etcdserverpb.ResponseOp p [] -∗ ⌜w ≠ null⌝ -∗
      p.[etcdserverpb.ResponseOp, go!"Response"] ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w :
          GoInterface) -∗
      w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦□ q -∗
      delRangeRespRoC q c -∗
    respOpRoC p ⟨some (.delRange c), []⟩ := by
  iintro %Hp #Hpb %Hw #Hu #Hq #Hc
  simp only [respOpRoC, respOpURo]
  iframe Hpb
  isplitl []; · ipureintro; exact Hp
  isplitl
  · iexists _
    iframe Hu
    iexists w, q
    iframe Hq Hc
    ipureintro; exact ⟨rfl, Hw⟩
  ipureintro; exact ufWire_nil _

/-- **An answered element, frozen** (a nested transaction's). -/
theorem txn.respOpRoC_txn (p w q : Loc) (t : TxnRespC) :
    ⌜p ≠ null⌝ -∗ pbMsg (GF := GF) etcdserverpb.ResponseOp p [] -∗ ⌜w ≠ null⌝ -∗
      p.[etcdserverpb.ResponseOp, go!"Response"] ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w : GoInterface) -∗
      w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦□ q -∗ txnRespRoC q t -∗
    respOpRoC p ⟨some (.txn t), []⟩ := by
  iintro %Hp #Hpb %Hw #Hu #Hq #Hc
  simp only [respOpRoC, respOpURo]
  iframe Hpb
  isplitl []; · ipureintro; exact Hp
  isplitl
  · iexists _
    iframe Hu
    iexists w, q
    iframe Hq Hc
    ipureintro; exact ⟨rfl, Hw⟩
  ipureintro; exact ufWire_nil _

/-- **A put's reply, frozen** (its header's ids made read-only: a nested reply's header is never filled). -/
theorem txn.putRespRoC_of (resp : Loc) (rev : w64) (prev : Option EtcdKv) :
    txn.putResponseIs (GF := GF) resp rev prev ∗ txn.putRespRt resp prev ∗
      txn.respHdrOwn (resp.[etcdserverpb.PutResponse, go!"Header"]) ⊢
    |==> ∃ c : PutRespC, putRespRoC resp c ∗ ⌜respOpUfNil ⟨some (.put c), []⟩⌝ := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.putResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %pk, #HH, %Hhn, #HR, #HP, -⟩
  iunfold txn.putRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %pk2, #HH2, #Hpbh, #HP2, #Hok⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP2
  subst e1 e2
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  ipersist H1
  ipersist H2
  ipersist H3
  ipersist H4
  imodintro
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, prev.map mvcc.kvCOf, []⟩
  isplitr
  rotate_left
  · ipureintro
    refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
    · intro hc hh; cases hh; rfl
    · intro k hk; cases prev <;> simp at hk; subst hk; rfl
  iunfold putRespRoC
  isplitr
  · ipureintro; exact Hn
  isplitl
  · iunfold putRespSubs
    iexists h, pk
    iframe HH HP Hok
    simp only [optHdr, hdrRoC, hdrCells, hdrFields]
    iframe Hpbh H1 H2 H3 H4 HR
    ipureintro; exact ⟨Hhn, ufWire_nil _⟩
  isplitr
  · iexact Hpb
  · ipureintro; exact ufWire_nil _

/-- **A delete's reply, frozen** (as `txn.putRespRoC_of`). -/
theorem txn.delRangeRespRoC_of (resp : Loc) (rev : w64) (n : Nat) (prevs : List EtcdKv) :
    txn.deleteRangeResponseIs (GF := GF) resp rev n prevs ∗ txn.delRangeRespRt resp prevs ∗
      txn.respHdrOwn (resp.[etcdserverpb.DeleteRangeResponse, go!"Header"]) ⊢
    |==> ∃ c : DelRangeRespC, delRangeRespRoC resp c ∗ ⌜respOpUfNil ⟨some (.delRange c), []⟩⌝ := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.deleteRangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %sl, %ps, #HH, %Hhn, #HR, #HD, #HS, #HL, -⟩
  iunfold txn.delRangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %sl2, %ps2, #HH2, #Hpbh, #HS2, #HL2, #Hok⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS2
  subst e1 e2
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL2
  subst e4
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  ipersist H1
  ipersist H2
  ipersist H3
  ipersist H4
  imodintro
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, W64 (n : Int), prevs.map mvcc.kvCOf, []⟩
  isplitr
  rotate_left
  · ipureintro
    refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
    · intro hc hh; cases hh; rfl
    · intro k hk; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hk; rfl
  iunfold delRangeRespRoC
  isplitr
  · ipureintro; exact Hn
  isplitl
  · iunfold delRangeRespSubs
    iexists h, sl, ps
    iframe HH HD HS HL Hok
    simp only [optHdr, hdrRoC, hdrCells, hdrFields]
    iframe Hpbh H1 H2 H3 H4 HR
    ipureintro; exact ⟨Hhn, ufWire_nil _⟩
  isplitr
  · iexact Hpb
  · ipureintro; exact ufWire_nil _

/-- **A range's reply, frozen** (`txn.rangeRespFz`: its header's ids already read-only). -/
theorem txn.rangeRespRoC_of (resp : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64) :
    txn.rangeResponseIs (GF := GF) resp rev kvs more count ∗ txn.rangeRespFz resp GoInterface.nil ⊢
    ∃ c : RangeRespC, rangeRespRoC resp c ∗ ⌜respOpUfNil ⟨some (.range c), []⟩⌝ := by
  iintro ⟨#Hv, #Hfz⟩
  iunfold txn.rangeRespFz at Hfz
  icases Hfz with (%He | ⟨#Hrt, %h4, %c0, %m0, %t0, %l0, #HH4, #H1, #H2, #H3, #H4⟩)
  · exact absurd rfl He
  iunfold txn.rangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %sl, %ps, #HH, %Hhn, #HR, #HS, #HL, -, #HM, #HC⟩
  iunfold txn.rangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %sl2, %ps2, %cs, #HH2, #Hpbh, #HS2, #HL2, #Hok, %Hcu⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS2
  subst e1 e2
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL2
  subst e4
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH4
  subst e3
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, cs, more, count, []⟩
  isplitr
  rotate_left
  · ipureintro
    refine ⟨rfl, ⟨rfl, ?_⟩, Hcu⟩
    intro hc hh; cases hh; rfl
  iunfold rangeRespRoC
  isplitr
  · ipureintro; exact Hn
  isplitl
  · iunfold rangeRespSubs
    iexists h, sl, ps
    iframe HH HS HL HM HC Hok
    simp only [optHdr, hdrRoC, hdrCells, hdrFields]
    iframe Hpbh H1 H2 H3 H4 HR
    ipureintro; exact ⟨Hhn, ufWire_nil _⟩
  isplitr
  · iexact Hpb
  · ipureintro; exact ufWire_nil _

/-- **A nested transaction's reply, frozen**: its skeleton's cells (`opSkel`'s: both levels' `pbMsg`, its
header's revision `0` and ids read-only) and its elements frozen (`txn.respsRt`, from the nested
`executeTxn`). -/
theorem txn.txnRespRoC_nested (r h : Loc) (b : Bool) :
    ⌜r ≠ null⌝ -∗ pbMsg (GF := GF) etcdserverpb.TxnResponse r [] -∗
      r.[etcdserverpb.TxnResponse, go!"Header"] ↦□ h -∗ ⌜h ≠ null⌝ -∗
      h.[etcdserverpb.ResponseHeader, go!"Revision"] ↦□ (W64 0 : w64) -∗
      pbMsg etcdserverpb.ResponseHeader h [] -∗ txn.hdrIdsRo h -∗
      r.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ b -∗ txn.respsRt r -∗
    ∃ t : TxnRespC, txnRespRoC r t ∗ ⌜respOpUfNil ⟨some (.txn t), []⟩⌝ := by
  iintro %Hrn #Hpb #HH %Hhn #HR #Hpbh #Hids #HS #Hrs
  iunfold txn.hdrIdsRo at Hids
  icases Hids with ⟨%c0, %m0, %t0, %l0, #H1, #H2, #H3, #H4⟩
  iunfold txn.respsRt at Hrs
  icases Hrs with ⟨%sl, %ps, %cs, #Hsl, #Hps, #Hcs, %Hcu⟩
  iexists TxnRespC.mk (some ⟨c0, m0, W64 0, t0, l0, []⟩) b cs []
  isplitr
  rotate_left
  · ipureintro
    refine ⟨rfl, rfl, ?_, Hcu⟩
    intro hc hh; cases hh; rfl
  rw [txnRespRoC_eq]
  simp only [TxnRespC.uf_mk]
  isplitr
  · ipureintro; exact Hrn
  isplitl
  · iunfold txnRespSubs
    iexists h, sl, ps
    simp only [optHdr, hdrRoC, hdrCells, hdrFields, TxnRespC.header_mk, TxnRespC.succeeded_mk,
      TxnRespC.responses_mk]
    iframe HH HS Hsl Hps Hcs
    iframe Hpbh H1 H2 H3 H4 HR
    ipureintro; exact ⟨Hhn, ufWire_nil _⟩
  isplitr
  · iexact Hpb
  · ipureintro; exact ufWire_nil _

/-- **A transaction's reply, lent** (the shared view, the runtime cells, the header's owned ids, as
`txnRespLent` at full fractions for the ids, the revision read-only), with the way back to the ids. -/
theorem txn.txnRespRt_lent (skip : Bool) (rv : w64) (s : List EtcdKv) (resp : Loc) (rev : w64) (t : TxnModel)
    (ok : Bool) (rs : List TxnOpResult) :
    txn.txnResponseIs (GF := GF) skip rv s resp rev t ok rs ∗ txn.txnRespRt resp ∗
      txn.respHdrOwn (resp.[etcdserverpb.TxnResponse, go!"Header"]) ⊢
    ∃ c : TxnRespC, txnRespLent resp (DFrac.own 1) DFrac.discard c ∗
      (txnRespLent resp (DFrac.own 1) DFrac.discard c -∗
        txn.respHdrOwn (resp.[etcdserverpb.TxnResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.txnResponseIs at Hv
  icases Hv with ⟨%Hn, #Hf⟩
  iunfold txn.txnRespFieldsIs at Hf
  icases Hf with ⟨%h, #HH, %Hhn, #HR, #HS, -⟩
  iunfold txn.txnRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, #HH2, #Hpbh, #Hrs⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  subst e1
  iunfold txn.respsRt at Hrs
  icases Hrs with ⟨%sl, %ps, %cs, #Hsl, #Hps, #Hcs, -⟩
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  iexists TxnRespC.mk (some ⟨c0, m0, rev, t0, l0, []⟩) ok cs []
  isplitl [H1 H2 H3 H4]
  · iunfold txnRespLent
    simp only [TxnRespC.uf_mk]
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iunfold txnRespSubsLent
      iexists h, sl, ps
      simp only [optHdrLent, hdrLent, hdrFieldsQ, TxnRespC.header_mk, TxnRespC.succeeded_mk,
        TxnRespC.responses_mk]
      iframe HH HS Hsl Hps Hcs
      iframe Hpbh H1 H2 H3 H4 HR
      ipureintro; exact ⟨Hhn, ufWire_nil _⟩
    isplitr
    · iexact Hpb
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold txnRespLent at Hl
    icases Hl with ⟨-, Hl, -, -⟩
    iunfold txnRespSubsLent at Hl
    icases Hl with ⟨%ph, %s3, %ps3, #HH', -, -, -, Hh, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [optHdrLent, hdrLent, hdrFieldsQ, TxnRespC.header_mk]
    icases Hh with ⟨-, ⟨H1, H2, -, H4, H5⟩, -, -⟩
    iunfold txn.respHdrOwn
    iexists h
    iframe HH
    isplitr
    · ipureintro; exact Hhn
    iexists _, _, _, _
    iframe H1 H2 H4 H5

end lemmas

end EtcdGrove
end Perennial
