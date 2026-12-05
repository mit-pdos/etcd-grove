/-
**`TxnRequest`, `RequestOp` and `Compare` literals, owned and frozen** (#37 for grpc's #81 K-a S6, 7424210101 and
7424970976; 2026-12-04, pb37-h-intro; as `PbTxnResponseIntro.lean` for the reply). A client builds a transaction
bottom up: each `Compare` from a literal, its `TargetUnion` member's wrapper first (`PbCompare.lean`'s
`cmpTUAt_<member>_intro`, or `cmpTUAt_value_intro_frac`/`cmpTUAt_none_intro` here; then `cmpOwnC_intro`), frozen (`cmpRoC_intro`); each `RequestOp`'s member frozen (`rangeReqOwnC_intro` &c., then
`rangeReqOwnC_freeze` &c., `PbOwnFreezeReq.lean`, or `txnReqRoC_intro` for a nested transaction), its oneof wrapper
(`reqOpURo_<member>_intro`), the `RequestOp` (`reqOpOwnC_intro`; frozen: `reqOpRoC_intro`); the `TxnRequest`
(`txnReqOwnC_intro`; frozen: `txnReqRoC_intro`). Over the instances' exported predicates (`ownC`, `roC`) and the
vocabulary their owned forms are written in (`cmpTUAt`, `reqOpURo`, `reqOpsRoC`, `cmpRoC`). In a module of its own,
so that the instances' importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn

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

/-! ## `Compare` -/

open Iris.ProofMode in
/-- **A nil `TargetUnion` holds no member** (`cmpTUAt`, any fractions). -/
theorem cmpTUAt_none_intro (dq db : DFrac) : ⊢ cmpTUAt (GF := GF) interface.nil dq db none := by
  simp only [cmpTUAt]
  ipureintro; trivial

open Iris.ProofMode in
/-- **A `Compare_Value` wrapper literal, its bytes at any `db`, is the oneof at `value`** (`cmpTUAt`;
`PbCompare.lean`'s `cmpTUAt_value_intro` takes them at `1`; its other members' wrapper intros are there). -/
theorem cmpTUAt_value_intro_frac (p : Loc) (wv : etcdserverpb.Compare_Value) (db : DFrac) (bs : List w8) :
    p ↦ wv ∗ wv.Value' ↦*{db} bs ⊢
      cmpTUAt (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #p)
        (DFrac.own 1) db (some (.value bs)) := by
  iintro ⟨Hp, Hb⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨Hp, %Hp0⟩
  iStructNamed Hp
  simp only [cmpTUAt]
  iexists p, wv.Value'
  iframe Value Hb
  ipureintro; exact ⟨rfl, Hp0⟩

open Iris.ProofMode in
/-- **A `Compare` literal, frozen** (`cmpOwnC_intro`, then `cmpOwnC_freeze`). -/
theorem cmpRoC_intro (l : Loc) (v : etcdserverpb.Compare) (d3 d4 du dt db : DFrac) (b3 b4 : List w8)
    (t : Option CmpTU) (uf : List w8) (hu : ufWire cmpSchema uf) (E : CoPset) :
    l ↦ v ∗ v.Key' ↦*{d3} b3 ∗ v.RangeEnd' ↦*{d4} b4 ∗ cmpTUAt v.TargetUnion' dt db t ∗
      v.unknownFields' ↦*{du} uf ⊢
      |={E}=> (pbCmpC (GF := GF)).data.roC l ⟨v.Result', v.Target', b3, b4, t, uf⟩ := by
  exact (cmpOwnC_intro l v d3 d4 du dt db b3 b4 t uf hu).trans (cmpOwnC_freeze l _ E)

/-! ## `RequestOp` -/

open Iris.ProofMode in
/-- **A nil `Request` is the oneof holding no member** (`reqOpURo`). -/
theorem reqOpURo_none_intro : ⊢ reqOpURo (GF := GF) interface.nil none := by
  simp only [reqOpURo]
  ipureintro; trivial

open Iris.ProofMode in
/-- **A `RequestOp_RequestRange` wrapper literal, its member frozen, is the oneof frozen at `range`** (`reqOpURo`). -/
theorem reqOpURo_range_intro (w : Loc) (wv : etcdserverpb.RequestOp_RequestRange) (r : RangeReqC) :
    w ↦ wv ∗ rangeReqRoC (GF := GF) wv.RequestRange' r ⊢
      |==> reqOpURo (interface.mkOk reqOpTyR #w) (some (.range r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestRange with #F
  imodintro
  simp only [reqOpURo]
  iexists w, wv.RequestRange'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `RequestOp_RequestPut` wrapper literal, its member frozen, is the oneof frozen at `put`** (`reqOpURo`). -/
theorem reqOpURo_put_intro (w : Loc) (wv : etcdserverpb.RequestOp_RequestPut) (r : PutReqC) :
    w ↦ wv ∗ putReqRoC (GF := GF) wv.RequestPut' r ⊢
      |==> reqOpURo (interface.mkOk reqOpTyP #w) (some (.put r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestPut with #F
  imodintro
  simp only [reqOpURo]
  iexists w, wv.RequestPut'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `RequestOp_RequestDeleteRange` wrapper literal, its member frozen, is the oneof frozen at `delRange`**
(`reqOpURo`). -/
theorem reqOpURo_delRange_intro (w : Loc) (wv : etcdserverpb.RequestOp_RequestDeleteRange) (r : DelRangeReqC) :
    w ↦ wv ∗ delRangeReqRoC (GF := GF) wv.RequestDeleteRange' r ⊢
      |==> reqOpURo (interface.mkOk reqOpTyD #w) (some (.delRange r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestDeleteRange with #F
  imodintro
  simp only [reqOpURo]
  iexists w, wv.RequestDeleteRange'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `RequestOp_RequestTxn` wrapper literal, its member frozen, is the oneof frozen at `txn`** (`reqOpURo`). -/
theorem reqOpURo_txn_intro (w : Loc) (wv : etcdserverpb.RequestOp_RequestTxn) (t : TxnReqC) :
    w ↦ wv ∗ txnReqRoC (GF := GF) wv.RequestTxn' t ⊢
      |==> reqOpURo (interface.mkOk reqOpTyT #w) (some (.txn t)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestTxn with #F
  imodintro
  simp only [reqOpURo]
  iexists w, wv.RequestTxn'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `RequestOp` literal is owned** (`PbOwned`'s `ownC`): its member frozen (`reqOpURo`, e.g. by
`reqOpURo_<member>_intro`), its unknown fields at any fraction and valid. -/
theorem reqOpOwnC_intro (l : Loc) (v : etcdserverpb.RequestOp) (c : ReqOpC) (du : DFrac)
    (hu : ufWire reqOpSchema c.uf) :
    l ↦ v ∗ reqOpURo (GF := GF) v.Request' c.req ∗ v.unknownFields' ↦*{du} c.uf ⊢
      (pbReqOpO (GF := GF)).ownC l c := by
  show _ ⊢ reqOpOwnC l c
  unfold reqOpOwnC reqOpOwnP
  iintro ⟨Hl, Hr, HUs⟩
  iexists v.sizeCache', v.Request', v
  iframe Hl Hr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact HUs

open Iris.ProofMode in
/-- **A `RequestOp` literal, frozen** (`reqOpOwnC_intro`, then `reqOpOwnC_freeze`). -/
theorem reqOpRoC_intro (l : Loc) (v : etcdserverpb.RequestOp) (c : ReqOpC) (du : DFrac)
    (hu : ufWire reqOpSchema c.uf) (E : CoPset) :
    l ↦ v ∗ reqOpURo (GF := GF) v.Request' c.req ∗ v.unknownFields' ↦*{du} c.uf ⊢
      |={E}=> (pbReqOpC (GF := GF)).data.roC l c := by
  iintro H
  iapply (reqOpOwnC_freeze l c E)
  iapply (reqOpOwnC_intro l v c du hu)
  iexact H

/-! ## `TxnRequest` -/

open Iris.ProofMode in
/-- **A `TxnRequest` literal is owned** (`PbOwned`'s `ownC`): its three slices at any fractions holding frozen
elements (each `Compare` by `cmpRoC_intro`, each `RequestOp` by `reqOpRoC_intro`), its unknown fields at any
fraction and valid. -/
theorem txnReqOwnC_intro (l : Loc) (v : etcdserverpb.TxnRequest) (t : TxnReqC) (ps1 ps2 ps3 : List Loc)
    (d1 d2 d3 du : DFrac) (hu : ufWire txnReqSchema t.uf) :
    l ↦ v ∗ v.Compare' ↦*{d1} ps1 ∗ ([∗list] q;c ∈ ps1;t.compare, cmpRoC (GF := GF) q c) ∗
      v.Success' ↦*{d2} ps2 ∗ reqOpsRoC ps2 t.success ∗ v.Failure' ↦*{d3} ps3 ∗ reqOpsRoC ps3 t.failure ∗
      v.unknownFields' ↦*{du} t.uf ⊢ (pbTxnReqO (GF := GF)).ownC l t := by
  show _ ⊢ txnReqOwnC l t
  unfold txnReqOwnC txnReqOwnP
  iintro ⟨Hl, H1, Hc, H2, Hs, H3, Hf, HUs⟩
  iexists v.sizeCache', v.Compare', v.Success', v.Failure', ps1, ps2, ps3, v
  iframe Hl Hc Hs Hf
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  isplitl [H1]
  · iexists d1; iexact H1
  isplitl [H2]
  · iexists d2; iexact H2
  isplitl [H3]
  · iexists d3; iexact H3
  iexists du; iexact HUs

open Iris.ProofMode in
/-- **A `TxnRequest` literal, frozen** (`txnReqOwnC_intro`, then `txnReqOwnC_freeze`). -/
theorem txnReqRoC_intro (l : Loc) (v : etcdserverpb.TxnRequest) (t : TxnReqC) (ps1 ps2 ps3 : List Loc)
    (d1 d2 d3 du : DFrac) (hu : ufWire txnReqSchema t.uf) (E : CoPset) :
    l ↦ v ∗ v.Compare' ↦*{d1} ps1 ∗ ([∗list] q;c ∈ ps1;t.compare, cmpRoC (GF := GF) q c) ∗
      v.Success' ↦*{d2} ps2 ∗ reqOpsRoC ps2 t.success ∗ v.Failure' ↦*{d3} ps3 ∗ reqOpsRoC ps3 t.failure ∗
      v.unknownFields' ↦*{du} t.uf ⊢ |={E}=> (pbTxnReqC (GF := GF)).data.roC l t := by
  iintro H
  iapply (txnReqOwnC_freeze l t E)
  iapply (txnReqOwnC_intro l v t ps1 ps2 ps3 d1 d2 d3 du hu)
  iexact H

end intro

end EtcdPb
end EtcdGrove
end Perennial
