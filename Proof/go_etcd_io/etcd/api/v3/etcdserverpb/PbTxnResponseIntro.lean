/-
**`TxnResponse` and `ResponseOp` literals, owned and frozen** (#37 for grpc's #81 K-a S6, 7423546228 (D);
2026-12-04, pb37-h-frz): a server builds a transaction's reply bottom up: each member reply frozen (`putRespOwnC_freeze`
&c., `PbOwnFreeze.lean`), its oneof wrapper (`respOpURo_<member>_intro`), the `ResponseOp` (`respOpOwnC_intro`, frozen by
`respOpOwnC_freeze`: `respOpRoC_intro`), the `TxnResponse` (`txnRespOwnC_intro`; `txnRespRoC_intro`). Over the
instances' exported predicates (`ownC`, `roC`) and the vocabulary their owned forms are written in (`respOpURo`,
`respOpsRoC`, `optHdr`). In a module of its own.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section intro
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A `ResponseOp_ResponseRange` wrapper literal, its member frozen, is the oneof frozen at `range`** (`respOpURo`). -/
theorem respOpURo_range_intro (w : Loc) (wv : etcdserverpb.ResponseOp_ResponseRange) (r : RangeRespC) :
    w ↦ wv ∗ rangeRespRoC (GF := GF) wv.ResponseRange' r ⊢
      |==> respOpURo (interface.mkOk respOpTyR #w) (some (.range r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ResponseRange with #F
  imodintro
  simp only [respOpURo]
  iexists w, wv.ResponseRange'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `ResponseOp_ResponsePut` wrapper literal, its member frozen, is the oneof frozen at `put`** (`respOpURo`). -/
theorem respOpURo_put_intro (w : Loc) (wv : etcdserverpb.ResponseOp_ResponsePut) (r : PutRespC) :
    w ↦ wv ∗ putRespRoC (GF := GF) wv.ResponsePut' r ⊢
      |==> respOpURo (interface.mkOk respOpTyP #w) (some (.put r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ResponsePut with #F
  imodintro
  simp only [respOpURo]
  iexists w, wv.ResponsePut'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `ResponseOp_ResponseDeleteRange` wrapper literal, its member frozen, is the oneof frozen at `delRange`** (`respOpURo`). -/
theorem respOpURo_delRange_intro (w : Loc) (wv : etcdserverpb.ResponseOp_ResponseDeleteRange) (r : DelRangeRespC) :
    w ↦ wv ∗ delRangeRespRoC (GF := GF) wv.ResponseDeleteRange' r ⊢
      |==> respOpURo (interface.mkOk respOpTyD #w) (some (.delRange r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ResponseDeleteRange with #F
  imodintro
  simp only [respOpURo]
  iexists w, wv.ResponseDeleteRange'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `ResponseOp_ResponseTxn` wrapper literal, its member frozen, is the oneof frozen at `txn`** (`respOpURo`). -/
theorem respOpURo_txn_intro (w : Loc) (wv : etcdserverpb.ResponseOp_ResponseTxn) (r : TxnRespC) :
    w ↦ wv ∗ txnRespRoC (GF := GF) wv.ResponseTxn' r ⊢
      |==> respOpURo (interface.mkOk respOpTyT #w) (some (.txn r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ResponseTxn with #F
  imodintro
  simp only [respOpURo]
  iexists w, wv.ResponseTxn'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `ResponseOp` literal is owned** (`PbOwned`'s `ownC`): its member frozen (`respOpURo`, e.g. by
`respOpURo_<member>_intro`), its unknown fields at any fraction and valid. -/
theorem respOpOwnC_intro (l : Loc) (v : etcdserverpb.ResponseOp) (c : RespOpC) (du : DFrac)
    (hu : ufWire respOpSchema c.uf) :
    l ↦ v ∗ respOpURo (GF := GF) v.Response' c.resp ∗ v.unknownFields' ↦*{du} c.uf ⊢
      (pbRespOpO (GF := GF)).ownC l c := by
  show _ ⊢ respOpOwnC l c
  unfold respOpOwnC respOpOwnP
  iintro ⟨Hl, Hr, HUs⟩
  iexists v.sizeCache', v.Response', v
  iframe Hl Hr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact HUs

open Iris.ProofMode in
/-- **A `ResponseOp` literal, frozen** (`respOpOwnC_intro`, then `respOpOwnC_freeze`). -/
theorem respOpRoC_intro (l : Loc) (v : etcdserverpb.ResponseOp) (c : RespOpC) (du : DFrac)
    (hu : ufWire respOpSchema c.uf) (E : CoPset) :
    l ↦ v ∗ respOpURo (GF := GF) v.Response' c.resp ∗ v.unknownFields' ↦*{du} c.uf ⊢
      |={E}=> (pbRespOpC (GF := GF)).data.roC l c := by
  iintro H
  iapply (respOpOwnC_freeze l c E)
  iapply (respOpOwnC_intro l v c du hu)
  iexact H

open Iris.ProofMode in
/-- **A `TxnResponse` literal is owned** (`PbOwned`'s `ownC`): its header frozen or nil (`optHdr`), its
`Responses` slice at any fraction holding frozen `ResponseOp`s (`respOpsRoC`, e.g. by `respOpRoC_intro`), its
`Succeeded` the content's, its unknown fields at any fraction and valid. -/
theorem txnRespOwnC_intro (l : Loc) (v : etcdserverpb.TxnResponse) (t : TxnRespC) (ps : List Loc)
    (d3 du : DFrac) (hs : v.Succeeded' = t.succeeded) (hu : ufWire txnRespSchema t.uf) :
    l ↦ v ∗ optHdr (GF := GF) v.Header' t.header ∗ v.Responses' ↦*{d3} ps ∗ respOpsRoC ps t.responses ∗
      v.unknownFields' ↦*{du} t.uf ⊢ (pbTxnRespO (GF := GF)).ownC l t := by
  show _ ⊢ txnRespOwnC l t
  unfold txnRespOwnC txnRespOwnP
  iintro ⟨Hl, Hh, Hs, Hrs, HUs⟩
  iexists v.sizeCache', v.Header', v.Responses', ps, v
  iframe Hl Hh Hrs
  isplitr
  · ipureintro; exact ⟨rfl, hs, rfl, rfl, hu⟩
  isplitl [Hs]
  · iexists d3; iexact Hs
  iexists du; iexact HUs

open Iris.ProofMode in
/-- **A `TxnResponse` literal, frozen** (`txnRespOwnC_intro`, then `txnRespOwnC_freeze`). -/
theorem txnRespRoC_intro (l : Loc) (v : etcdserverpb.TxnResponse) (t : TxnRespC) (ps : List Loc)
    (d3 du : DFrac) (hs : v.Succeeded' = t.succeeded) (hu : ufWire txnRespSchema t.uf) (E : CoPset) :
    l ↦ v ∗ optHdr (GF := GF) v.Header' t.header ∗ v.Responses' ↦*{d3} ps ∗ respOpsRoC ps t.responses ∗
      v.unknownFields' ↦*{du} t.uf ⊢ |={E}=> (pbTxnRespC (GF := GF)).data.roC l t := by
  iintro H
  iapply (txnRespOwnC_freeze l t E)
  iapply (txnRespOwnC_intro l v t ps d3 du hs hu)
  iexact H

end intro

end EtcdPb
end EtcdGrove
end Perennial
