/-
**The introduction laws of the txn package's request predicates** (#37 IRR step 2a-ii, laws first, 2026-12-05,
pb37-h-irrlaws): what a client building `rangeRequestIs`, `putRequestIs`, `deleteRangeRequestIs`, `compareIs`,
`comparesIs`, `requestOpIsW`, `requestOpsIsW` or `txnRequestIsW` gives, so that it unfolds none of them. The
`<p>_intro` laws of the plain predicates are generated (pb37-h-irrlaws's `py/gen_intro.py`: the definition's body
gives the predicate), `putRequestIs_alloc` (the size cache into the predicate's invariant); a `RequestOp`'s are
stated over its wrapper's fields and the request's own predicate. In a module of its own, so that the predicates'
importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace txn

open Iris Iris.BI go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **`rangeRequestIs`'s introduction** (generated: its definition's body gives it). -/
theorem rangeRequestIs_intro (r : Loc) (o : OpFull) :
    iprop(⌜r ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (k e : GoString) (rev limit : w64)
        (order target : w32) (ser ko co : Bool) (minM maxM minC maxC : w64),
      structFieldRef etcdserverpb.RangeRequest go!"Key" r ↦□ ksl ∗ ksl ↦*□ k ∗
      structFieldRef etcdserverpb.RangeRequest go!"RangeEnd" r ↦□ esl ∗ esl ↦*□ e ∗
      structFieldRef etcdserverpb.RangeRequest go!"Limit" r ↦□ limit ∗
      structFieldRef etcdserverpb.RangeRequest go!"Revision" r ↦□ rev ∗
      structFieldRef etcdserverpb.RangeRequest go!"SortOrder" r ↦□ order ∗
      structFieldRef etcdserverpb.RangeRequest go!"SortTarget" r ↦□ target ∗
      structFieldRef etcdserverpb.RangeRequest go!"Serializable" r ↦□ ser ∗
      structFieldRef etcdserverpb.RangeRequest go!"KeysOnly" r ↦□ ko ∗
      structFieldRef etcdserverpb.RangeRequest go!"CountOnly" r ↦□ co ∗
      structFieldRef etcdserverpb.RangeRequest go!"MinModRevision" r ↦□ minM ∗
      structFieldRef etcdserverpb.RangeRequest go!"MaxModRevision" r ↦□ maxM ∗
      structFieldRef etcdserverpb.RangeRequest go!"MinCreateRevision" r ↦□ minC ∗
      structFieldRef etcdserverpb.RangeRequest go!"MaxCreateRevision" r ↦□ maxC ∗
      ⌜o = rangeOpOf k (rangeEndOf esl e) rev limit order target ser ko co minM maxM minC maxC⌝ ∗
      ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝ ∗ ⌜esl = slice.nil ∨ e ≠ []⌝) ⊢ rangeRequestIs (GF := GF) r o := by
  unfold rangeRequestIs; iintro H; iexact H

open Iris.ProofMode in
/-- **`putRequestIs`'s introduction** (generated: its definition's body gives it). -/
theorem putRequestIs_intro (p : Loc) (o : OpFull) :
    iprop(⌜p ≠ null⌝ ∗ ∃ (ksl vsl : GoSlice) (k v : GoString) (lease : w64) (pk iv il : Bool),
      structFieldRef etcdserverpb.PutRequest go!"Key" p ↦□ ksl ∗ ksl ↦*□ k ∗
      structFieldRef etcdserverpb.PutRequest go!"Value" p ↦□ vsl ∗ vsl ↦*□ v ∗
      structFieldRef etcdserverpb.PutRequest go!"Lease" p ↦□ lease ∗
      structFieldRef etcdserverpb.PutRequest go!"PrevKv" p ↦□ pk ∗
      structFieldRef etcdserverpb.PutRequest go!"IgnoreValue" p ↦□ iv ∗
      structFieldRef etcdserverpb.PutRequest go!"IgnoreLease" p ↦□ il ∗
      (∃ uf : List w8, (∃ γ : GName, pbCacheInv etcdserverpb.PutRequest p uf γ) ∗
        EtcdPb.pbUfRo etcdserverpb.PutRequest p uf) ∗
      ⌜o = putOpOf k v lease pk iv il⌝ ∗ ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝) ⊢ putRequestIs (GF := GF) p o := by
  unfold putRequestIs; iintro H; iexact H

open Iris.ProofMode in
/-- **`deleteRangeRequestIs`'s introduction** (generated: its definition's body gives it). -/
theorem deleteRangeRequestIs_intro (d : Loc) (o : OpFull) :
    iprop(⌜d ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (k e : GoString) (pk : Bool),
      structFieldRef etcdserverpb.DeleteRangeRequest go!"Key" d ↦□ ksl ∗ ksl ↦*□ k ∗
      structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" d ↦□ esl ∗ esl ↦*□ e ∗
      structFieldRef etcdserverpb.DeleteRangeRequest go!"PrevKv" d ↦□ pk ∗
      ⌜o = deleteOpOf k (rangeEndOf esl e) pk⌝ ∗ ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝ ∗
      ⌜esl = slice.nil ∨ e ≠ []⌝) ⊢ deleteRangeRequestIs (GF := GF) d o := by
  unfold deleteRangeRequestIs; iintro H; iexact H

open Iris.ProofMode in
/-- **`compareIs`'s introduction** (generated: its definition's body gives it). -/
theorem compareIs_intro (c : Loc) (cm : CmpModel) :
    iprop(⌜c ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (e : GoString) (u : GoInterface),
      structFieldRef etcdserverpb.Compare go!"Result" c ↦□ cm.op.code ∗
      structFieldRef etcdserverpb.Compare go!"Target" c ↦□ cm.target.code ∗
      structFieldRef etcdserverpb.Compare go!"Key" c ↦□ ksl ∗ ksl ↦*□ cm.key ∗
      structFieldRef etcdserverpb.Compare go!"RangeEnd" c ↦□ esl ∗ esl ↦*□ e ∗
      ⌜cm.rangeEnd = rangeEndOf esl e⌝ ∗
      structFieldRef etcdserverpb.Compare go!"TargetUnion" c ↦□ u ∗ compareUnionAt u cm ∗
      ⌜∀ (t : go.GoType) (w : Loc), u = interface.mkOk t #w → w ≠ null⌝ ∗
      ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝ ∗ ⌜esl = slice.nil ∨ e ≠ []⌝) ⊢ compareIs (GF := GF) c cm := by
  unfold compareIs; iintro H; iexact H

open Iris.ProofMode in
/-- **`txnRequestIsW`'s introduction** (generated: its definition's body gives it). -/
theorem txnRequestIsW_intro (rt : Loc) (t : TxnModelW) :
    iprop(⌜rt ≠ null⌝ ∗ ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
      structFieldRef etcdserverpb.TxnRequest go!"Compare" rt ↦□ csl ∗ csl ↦*□ cps ∗
      comparesIs cps t.cmps ∗
      structFieldRef etcdserverpb.TxnRequest go!"Success" rt ↦□ ssl ∗ ssl ↦*□ sps ∗
      requestOpsIsW sps t.thenOps ∗
      structFieldRef etcdserverpb.TxnRequest go!"Failure" rt ↦□ fsl ∗ fsl ↦*□ fps ∗
      requestOpsIsW fps t.elseOps) ⊢ txnRequestIsW (GF := GF) rt t := by
  unfold txnRequestIsW; iintro H; iexact H

open Iris.ProofMode in
/-- **A `PutRequest`'s fields and its owned hidden cells give its put** (the hidden cells go into protobuf's
invariant, `pbCacheInv`). -/
theorem putRequestIs_alloc (E : CoPset) (p : Loc) (o : OpFull) (ksl vsl : GoSlice) (k v : GoString) (lease : w64)
    (pk iv il : Bool) (uf : List w8) (hp : p ≠ null) (ho : o = putOpOf k v lease pk iv il) (hk : sint.Z ksl.len < 2 ^ 63 - 1) :
    structFieldRef etcdserverpb.PutRequest go!"Key" p ↦□ ksl ∗ ksl ↦*□ k ∗
      structFieldRef etcdserverpb.PutRequest go!"Value" p ↦□ vsl ∗ vsl ↦*□ v ∗
      structFieldRef etcdserverpb.PutRequest go!"Lease" p ↦□ lease ∗
      structFieldRef etcdserverpb.PutRequest go!"PrevKv" p ↦□ pk ∗
      structFieldRef etcdserverpb.PutRequest go!"IgnoreValue" p ↦□ iv ∗
      structFieldRef etcdserverpb.PutRequest go!"IgnoreLease" p ↦□ il ∗
      (∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32),
        structFieldRef etcdserverpb.PutRequest go!"state" p ↦ st ∗
        structFieldRef etcdserverpb.PutRequest go!"sizeCache" p ↦ sc) ∗
      EtcdPb.pbUfRo etcdserverpb.PutRequest p uf ⊢
      |={E}=> putRequestIs (GF := GF) p o := by
  iintro ⟨#A, #B, #C, #D, #F, #G, #H, #I, ⟨%st, %sc, Hst, Hsc⟩, #U⟩
  imod pbCacheInv_alloc etcdserverpb.PutRequest p uf st sc E $$ Hst Hsc with ⟨%γ, #Hi⟩
  imodintro
  unfold putRequestIs
  isplitr
  · ipureintro; exact hp
  iexists ksl, vsl, k, v, lease, pk, iv, il
  iframe A B C D F G H I
  isplitr
  · iexists uf; iframe U; iexists γ; iexact Hi
  ipureintro; exact ⟨ho, hk⟩

open Iris.ProofMode EtcdPb in
/-- **A frozen `PutRequest` denotes its put**, its key below Go's length bound (which the wire's bound on a
received request gives). -/
theorem putRequestIs_of_roC (p : Loc) (c : PutReqC) (hk : (c.key.length : Int) < 2 ^ 63 - 1) :
    putReqRoC (GF := GF) p c ⊢
      putRequestIs p (putOpOf c.key c.value c.lease c.prevKv c.ignoreValue c.ignoreLease) := by
  unfold putReqRoC putReqCells putReqFields putRequestIs pbMsg
  iintro ⟨%Hnn, ⟨%ks, %vs, ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩, #Hk, #Hv⟩, ⟨⟨%γ, #Hinv⟩, #HU, -⟩, -⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  isplitr
  · ipureintro; exact Hnn
  iexists ks, vs, c.key, c.value, c.lease, c.prevKv, c.ignoreValue, c.ignoreLease
  iframe H1 Hk H2 Hv H3 H4 H5 H6
  isplitr
  · iexists c.uf
    isplitr
    · iexists γ; unfold pbCacheInv; iexact Hinv
    · unfold pbUfRo; iexact HU
  ipureintro
  refine ⟨rfl, ?_⟩
  have h1 := Hkl.1
  have h2 := Hkl.2
  have e : sint.nat ks.len = (sint.Z ks.len).toNat := rfl
  omega

open Iris.ProofMode in
/-- **Comparisons held in order**, from each one held. -/
theorem comparesIs_of_sepL2 (cs : List CmpModel) (ps : List Loc) :
    ([∗list] c;p ∈ cs;ps, compareIs (GF := GF) p c) ⊢ comparesIs ps cs := by
  iintro #H
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  unfold comparesIs
  isplitr
  · ipureintro; exact Hl.symm
  imodintro
  iintro %i %p %c %Hp %Hc
  iapply (BigSepL2.bigSepL2_lookup Hc Hp) $$ H

open Iris.ProofMode in
/-- **A `RequestOp` wrapping a range request holds its get.** -/
theorem requestOpIsW_get_intro (p w r : Loc) (o : OpFull) (hp : p ≠ null) :
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗ rangeRequestIs r o ⊢
      requestOpIsW (GF := GF) p (.get o) := by
  iintro ⟨#HR, #HW, #HQ⟩
  simp only [requestOpIsW]
  imodintro
  isplitr
  · ipureintro; exact hp
  iexists w, r
  iframe HR HW HQ

open Iris.ProofMode in
/-- **A `RequestOp` wrapping a put request holds its put.** -/
theorem requestOpIsW_put_intro (p w r : Loc) (o : OpFull) (hp : p ≠ null) :
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗ putRequestIs r o ⊢
      requestOpIsW (GF := GF) p (.put o) := by
  iintro ⟨#HR, #HW, #HQ⟩
  simp only [requestOpIsW]
  imodintro
  isplitr
  · ipureintro; exact hp
  iexists w, r
  iframe HR HW HQ

open Iris.ProofMode in
/-- **A `RequestOp` wrapping a delete request holds its delete.** -/
theorem requestOpIsW_delete_intro (p w r : Loc) (o : OpFull) (hp : p ≠ null) :
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
      deleteRangeRequestIs r o ⊢
      requestOpIsW (GF := GF) p (.delete o) := by
  iintro ⟨#HR, #HW, #HQ⟩
  simp only [requestOpIsW]
  imodintro
  isplitr
  · ipureintro; exact hp
  iexists w, r
  iframe HR HW HQ

open Iris.ProofMode in
/-- **A `RequestOp` wrapping a transaction holds it** (`txnRequestIsW` of the wrapped request). -/
theorem requestOpIsW_txn_intro (p w r : Loc) (t : TxnModelW) (hp : p ≠ null) :
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ txnRequestIsW r t ⊢
      requestOpIsW (GF := GF) p (.txn t.cmps t.thenOps t.elseOps) := by
  iintro ⟨#HR, #HW, #HT⟩
  iunfold txnRequestIsW at HT
  icases HT with ⟨%hr, #HB⟩
  simp only [requestOpIsW]
  imodintro
  isplitr
  · ipureintro; exact hp
  iexists w, r
  iframe HR HW
  isplitr
  · ipureintro; exact hr
  iexact HB

open Iris.ProofMode in
theorem requestOpsIsW_nil_intro : ⊢ requestOpsIsW (GF := GF) [] [] := by
  simp only [requestOpsIsW]
  itrivial

open Iris.ProofMode in
theorem requestOpsIsW_cons_intro (p : Loc) (ps : List Loc) (op : TxnOpW) (ops : List TxnOpW) :
    requestOpIsW (GF := GF) p op ∗ requestOpsIsW ps ops ⊢ requestOpsIsW (p :: ps) (op :: ops) := by
  simp only [requestOpsIsW]
  exact .rfl

end laws

end txn
end EtcdGrove
end Perennial
