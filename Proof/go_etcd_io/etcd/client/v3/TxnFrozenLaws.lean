/-
**Laws of the client's frozen-at-birth Txn forms** (`TxnFrozen.lean`; #81, worker-b57933be, 2026-12-05): the
empty and one-more lists (`cmpsFrozenAt`, `reqOpsFrozenAt`), and each form from the client's struct literals
(`Op.toRequestOp`'s `RequestOp`s, `Op.toTxnRequest`'s `TxnRequest`, the `txn`'s request value), by protobuf's
intro and freeze laws (`PbTxnRequestIntro`, `PbOwnFreezeReq`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnFrozen
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## Lists -/

theorem cmpsFrozenAt_nil : ⊢ cmpsFrozenAt (GF := GF) [] [] := by
  unfold cmpsFrozenAt
  iexists []
  isplitl []
  · iapply BigSepL2.bigSepL2_nil.2; itrivial
  ipureintro; simp

theorem cmpsFrozenAt_snoc (ps : List Loc) (ms : List CmpModel) (p : Loc) (m : CmpModel) :
    cmpsFrozenAt (GF := GF) ps ms ∗ compareFrozenAt p m ⊢ cmpsFrozenAt (ps ++ [p]) (ms ++ [m]) := by
  unfold cmpsFrozenAt compareFrozenAt
  iintro ⟨⟨%cs, Hcs, %hcs⟩, ⟨%c, Hc, %hc⟩⟩
  iexists cs ++ [c]
  isplitl
  · iapply BigSepL2.bigSepL2_snoc.2
    iframe Hcs Hc
  ipureintro
  obtain ⟨h1, h2⟩ := hcs
  obtain ⟨h3, h4, h5⟩ := hc
  refine ⟨by simp [h1, h3], ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h2 x h
  · simp only [List.mem_singleton] at h; subst h; exact ⟨h4, h5⟩

theorem reqOpsToM_append : ∀ (a b : List ReqOpC), reqOpsToM (a ++ b) = reqOpsToM a ++ reqOpsToM b
  | [], _ => rfl
  | c :: cs, b => by simp only [List.cons_append, reqOpsToM, reqOpsToM_append cs b]

theorem reqOpsOkM_append : ∀ (a b : List ReqOpC), reqOpsOkM a → reqOpsOkM b → reqOpsOkM (a ++ b)
  | [], _, _, hb => hb
  | c :: cs, b, ha, hb => by
    simp only [List.cons_append, reqOpsOkM] at ha ⊢
    exact ⟨ha.1, reqOpsOkM_append cs b ha.2 hb⟩

theorem reqOpsRoC_snoc : ∀ (ps : List Loc) (rs : List ReqOpC) (p : Loc) (r : ReqOpC),
    reqOpsRoC (GF := GF) ps rs ∗ reqOpRoC p r ⊢ reqOpsRoC (ps ++ [p]) (rs ++ [r])
  | [], [], p, r => by
    simp only [List.nil_append, reqOpsRoC]
    iintro ⟨-, H⟩
    iframe H
  | q :: ps, c :: rs, p, r => by
    simp only [List.cons_append, reqOpsRoC]
    iintro ⟨⟨H1, H2⟩, H3⟩
    iframe H1
    iapply reqOpsRoC_snoc ps rs p r
    iframe
  | [], _ :: _, _, _ => by
    simp only [reqOpsRoC]
    iintro ⟨H, -⟩
    iexfalso
    iexact H
  | _ :: _, [], _, _ => by
    simp only [reqOpsRoC]
    iintro ⟨H, -⟩
    iexfalso
    iexact H

theorem reqOpsFrozenAt_nil : ⊢ reqOpsFrozenAt (GF := GF) [] [] := by
  unfold reqOpsFrozenAt
  iexists []
  isplitl []
  · simp only [reqOpsRoC]; itrivial
  ipureintro; simp [reqOpsToM, reqOpsOkM]

theorem reqOpsFrozenAt_snoc (ps : List Loc) (ops : List TxnOp) (p : Loc) (op : TxnOp) :
    reqOpsFrozenAt (GF := GF) ps ops ∗ reqOpFrozenAt p op ⊢ reqOpsFrozenAt (ps ++ [p]) (ops ++ [op]) := by
  unfold reqOpsFrozenAt reqOpFrozenAt
  iintro ⟨⟨%rs, Hrs, %hrs⟩, ⟨%r, Hr, %hr⟩⟩
  iexists rs ++ [r]
  isplitl
  · iapply reqOpsRoC_snoc
    iframe Hrs Hr
  ipureintro
  obtain ⟨h1, h2, h3⟩ := hrs
  obtain ⟨h4, h5, h6⟩ := hr
  refine ⟨?_, ?_, ?_⟩
  · rw [reqOpsToM_append, h1]; simp [reqOpsToM, h4]
  · exact reqOpsOkM_append _ _ h2 (by simp only [reqOpsOkM]; exact ⟨h5, trivial⟩)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact h3 x h
    · simp only [List.mem_singleton] at h; subst h; exact h6

theorem reqOpsLevels_nil_of : ∀ (rs : List ReqOpC), (∀ r ∈ rs, ∀ q ∈ reqOpLevels r, q.2 = []) →
    ∀ q ∈ reqOpsLevels rs, q.2 = []
  | [], _ => by simp [reqOpsLevels]
  | r :: rs, h => by
    intro q hq
    simp only [reqOpsLevels, List.mem_append] at hq
    rcases hq with hq | hq
    · exact h r (by simp) q hq
    · exact reqOpsLevels_nil_of rs (fun x hx => h x (by simp [hx])) q hq

/-! ## Requests -/

/-- **A `TxnRequest` value's three slices, their elements frozen, hold the transaction** (`txnReqFrozenAt`:
`txn.Commit`'s request value, from the builder's `txnObjAt`). -/
theorem txnReqFrozenAt_intro (req : etcdserverpb.TxnRequest) (cps sps fps : List Loc) (cs : List CmpModel)
    (ts es : List TxnOp) :
    req.Compare' ↦*□ cps ∗ cmpsFrozenAt (GF := GF) cps cs ∗ req.Success' ↦*□ sps ∗ reqOpsFrozenAt sps ts ∗
      req.Failure' ↦*□ fps ∗ reqOpsFrozenAt fps es ⊢ txnReqFrozenAt req ⟨cs, ts, es⟩ := by
  unfold cmpsFrozenAt reqOpsFrozenAt txnReqFrozenAt
  iintro ⟨#H1, ⟨%xs, #Hx, %hx⟩, #H2, ⟨%ss, #Hs, %hs⟩, #H3, ⟨%fs, #Hf, %hf⟩⟩
  iexists ⟨xs, ss, fs, []⟩, cps, sps, fps
  simp only [TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk]
  isplitl []
  · iexact H1
  isplitl []
  · iexact Hx
  isplitl []
  · iexact H2
  isplitl []
  · iexact Hs
  isplitl []
  · iexact H3
  isplitl []
  · iexact Hf
  ipureintro
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨hf1, hf2, hf3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · simp only [txnReqToM, hx1, hs1, hf1]
  · intro q hq
    simp only [txnReqLevels, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with ((rfl | ⟨x, hxm, rfl⟩) | hq) | hq
    · rfl
    · exact (hx2 x hxm).2
    · exact reqOpsLevels_nil_of ss hs3 q hq
    · exact reqOpsLevels_nil_of fs hf3 q hq
  · simp only [txnReqOkM]
    exact ⟨fun x hxm => (hx2 x hxm).1, hs2, hf2⟩

/-- **A `TxnRequest` literal, its elements frozen, is a frozen nested request** (`Op.toTxnRequest`'s result). -/
theorem txnReqFrozenFieldsAt_intro (l : Loc) (v : etcdserverpb.TxnRequest) (cps sps fps : List Loc)
    (cs : List CmpModel) (ts es : List TxnOp) (d1 d2 d3 : DFrac) (E : CoPset) :
    l ↦ v ∗ v.Compare' ↦*{d1} cps ∗ cmpsFrozenAt (GF := GF) cps cs ∗ v.Success' ↦*{d2} sps ∗
      reqOpsFrozenAt sps ts ∗ v.Failure' ↦*{d3} fps ∗ reqOpsFrozenAt fps es ∗ ⌜v.unknownFields' = slice.nil⌝ ⊢
      |={E}=> txnReqFrozenFieldsAt l cs ts es := by
  unfold cmpsFrozenAt reqOpsFrozenAt txnReqFrozenFieldsAt
  iintro ⟨Hl, H1, ⟨%xs, #Hx, %hx⟩, H2, ⟨%ss, #Hs, %hs⟩, H3, ⟨%fs, #Hf, %hf⟩, %huf⟩
  have hU : ⊢ (ownSlice (GF := GF) v.unknownFields' ([] : List w8) (DFrac.own 1)) := by
    rw [huf]; exact ownSlice_nil _
  ihave Hu := hU
  have hI := txnReqRoC_intro (GF := GF) l v ⟨xs, ss, fs, []⟩ cps sps fps d1 d2 d3 (DFrac.own 1) (ufWire_nil _) E
  have hI' : l ↦ v ∗ v.Compare' ↦*{d1} cps ∗ ([∗list] q;c ∈ cps;xs, cmpRoC (GF := GF) q c) ∗
      v.Success' ↦*{d2} sps ∗ reqOpsRoC sps ss ∗ v.Failure' ↦*{d3} fps ∗ reqOpsRoC fps fs ∗
      v.unknownFields' ↦*{DFrac.own 1} ([] : List w8) ⊢ |={E}=> txnReqRoC (GF := GF) l ⟨xs, ss, fs, []⟩ := hI
  imod hI' $$ [Hl H1 H2 H3 Hu] with #Hr
  · iframe Hl H1 H2 H3 Hu
    iframe #
  imodintro
  iexists ⟨xs, ss, fs, []⟩
  iframe Hr
  ipureintro
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨hf1, hf2, hf3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · simp only [txnReqToM, hx1, hs1, hf1]
  · simp only [txnReqOkM]
    exact ⟨fun x hxm => (hx2 x hxm).1, hs2, hf2⟩
  · intro q hq
    simp only [txnReqLevels, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with ((rfl | ⟨x, hxm, rfl⟩) | hq) | hq
    · rfl
    · exact (hx2 x hxm).2
    · exact reqOpsLevels_nil_of ss hs3 q hq
    · exact reqOpsLevels_nil_of fs hf3 q hq

/-- **A `RequestOp` literal wrapping a member frozen at `u`, frozen** (`reqOpRoC_intro`, no unknown fields). -/
theorem reqOpRoC_lit (p : Loc) (pv : etcdserverpb.RequestOp) (u : ReqOpU) (E : CoPset) :
    p ↦ pv ∗ reqOpURo (GF := GF) pv.Request' (some u) ∗ ⌜pv.unknownFields' = slice.nil⌝ ⊢
      |={E}=> reqOpRoC p ⟨some u, []⟩ := by
  iintro ⟨Hp, Hu, %huf⟩
  have hU : ⊢ (ownSlice (GF := GF) pv.unknownFields' ([] : List w8) (DFrac.own 1)) := by
    rw [huf]; exact ownSlice_nil _
  ihave Huf := hU
  have hI := reqOpRoC_intro (GF := GF) p pv ⟨some u, []⟩ (DFrac.own 1) (ufWire_nil _) E
  have hI' : p ↦ pv ∗ reqOpURo (GF := GF) pv.Request' (some u) ∗
      pv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) ⊢ |={E}=> reqOpRoC (GF := GF) p ⟨some u, []⟩ := hI
  iapply hI'
  iframe Hp Hu Huf

/-- **`Op.toRequestOp`'s get: a `RequestOp` wrapping a `RangeRequest` literal, frozen.** -/
theorem reqOpFrozenAt_range (p w r : Loc) (pv : etcdserverpb.RequestOp) (wv : etcdserverpb.RequestOp_RequestRange)
    (rv : etcdserverpb.RangeRequest) (k e : List w8) (dk de : DFrac) (E : CoPset) :
    p ↦ pv ∗ w ↦ wv ∗ r ↦ rv ∗ rv.Key' ↦*{dk} k ∗ rv.RangeEnd' ↦*{de} e ∗
      ⌜pv.Request' = interface.mkOk reqOpTyR #w ∧ wv.RequestRange' = r ∧ rv.unknownFields' = slice.nil ∧
        pv.unknownFields' = slice.nil⌝ ⊢
      |={E}=> reqOpFrozenAt (GF := GF) p (.get (rangeReqOp rv k e)) := by
  iintro ⟨Hp, Hw, Hr, Hk, He, %h⟩
  obtain ⟨hreq, hrr, hruf, hpuf⟩ := h
  have hU : ⊢ (ownSlice (GF := GF) rv.unknownFields' ([] : List w8) (DFrac.own 1)) := by
    rw [hruf]; exact ownSlice_nil _
  ihave Hu := hU
  have hO : r ↦ rv ∗ rv.Key' ↦*{dk} k ∗ rv.RangeEnd' ↦*{de} e ∗
      rv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) ⊢ rangeReqOwnC (GF := GF) r
      ⟨k, e, rv.Limit', rv.Revision', rv.SortOrder', rv.SortTarget', rv.Serializable', rv.KeysOnly',
        rv.CountOnly', rv.MinModRevision', rv.MaxModRevision', rv.MinCreateRevision', rv.MaxCreateRevision', []⟩ :=
    rangeReqOwnC_intro (GF := GF) r rv dk de (DFrac.own 1) k e [] (ufWire_nil _)
  ihave Ho := hO $$ [Hr Hk He Hu]
  · iframe Hr Hk He Hu
  have hF : rangeReqOwnC (GF := GF) r ⟨k, e, rv.Limit', rv.Revision', rv.SortOrder', rv.SortTarget', rv.Serializable', rv.KeysOnly',
      rv.CountOnly', rv.MinModRevision', rv.MaxModRevision', rv.MinCreateRevision', rv.MaxCreateRevision', []⟩ ⊢ |={E}=> rangeReqRoC (GF := GF) r ⟨k, e, rv.Limit', rv.Revision', rv.SortOrder', rv.SortTarget', rv.Serializable', rv.KeysOnly',
      rv.CountOnly', rv.MinModRevision', rv.MaxModRevision', rv.MinCreateRevision', rv.MaxCreateRevision', []⟩ :=
    rangeReqOwnC_freeze (GF := GF) r _ E
  imod hF $$ Ho with #Hf
  have hW : w ↦ wv ∗ rangeReqRoC (GF := GF) wv.RequestRange'
      ⟨k, e, rv.Limit', rv.Revision', rv.SortOrder', rv.SortTarget', rv.Serializable', rv.KeysOnly',
        rv.CountOnly', rv.MinModRevision', rv.MaxModRevision', rv.MinCreateRevision', rv.MaxCreateRevision', []⟩ ⊢
      |==> reqOpURo (interface.mkOk reqOpTyR #w) (some (.range
        ⟨k, e, rv.Limit', rv.Revision', rv.SortOrder', rv.SortTarget', rv.Serializable', rv.KeysOnly',
          rv.CountOnly', rv.MinModRevision', rv.MaxModRevision', rv.MinCreateRevision', rv.MaxCreateRevision', []⟩)) :=
    reqOpURo_range_intro w wv _
  rw [hrr, ← hreq] at hW
  imod hW $$ [Hw] with Hu
  · iframe Hw; iexact Hf
  imod reqOpRoC_lit p pv _ E $$ [Hp Hu] with #Hr
  · iframe Hp Hu; ipureintro; exact hpuf
  imodintro
  unfold reqOpFrozenAt
  iexists _
  iframe Hr
  ipureintro
  refine ⟨rfl, trivial, ?_⟩
  intro q hq
  simp only [reqOpLevels, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

/-- **`Op.toRequestOp`'s put: a `RequestOp` wrapping a `PutRequest` literal, frozen** (a put that ignores the
value carries none: `reqOpOkM`). -/
theorem reqOpFrozenAt_put (p w r : Loc) (pv : etcdserverpb.RequestOp) (wv : etcdserverpb.RequestOp_RequestPut)
    (rv : etcdserverpb.PutRequest) (k val : List w8) (o : OpFull) (dk dv : DFrac) (E : CoPset) :
    p ↦ pv ∗ w ↦ wv ∗ r ↦ rv ∗ rv.Key' ↦*{dk} k ∗ rv.Value' ↦*{dv} val ∗
      ⌜pv.Request' = interface.mkOk reqOpTyP #w ∧ wv.RequestPut' = r ∧ rv.unknownFields' = slice.nil ∧
        pv.unknownFields' = slice.nil ∧
        o = txn.putOpOf k val rv.Lease' rv.PrevKv' rv.IgnoreValue' rv.IgnoreLease' ∧
        (o.ignoreValue = true → o.val = [])⌝ ⊢
      |={E}=> reqOpFrozenAt (GF := GF) p (txn.putTxnOp o) := by
  iintro ⟨Hp, Hw, Hr, Hk, Hv, %h⟩
  obtain ⟨hreq, hrr, hruf, hpuf, ho, hov⟩ := h
  have hiv : rv.IgnoreValue' = true → val = [] := by subst ho; simpa [txn.putOpOf] using hov
  have hU : ⊢ (ownSlice (GF := GF) rv.unknownFields' ([] : List w8) (DFrac.own 1)) := by
    rw [hruf]; exact ownSlice_nil _
  ihave Hu := hU
  have hO : r ↦ rv ∗ rv.Key' ↦*{dk} k ∗ rv.Value' ↦*{dv} val ∗
      rv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) ⊢ putReqOwnC (GF := GF) r
      ⟨k, val, rv.Lease', rv.PrevKv', rv.IgnoreValue', rv.IgnoreLease', []⟩ :=
    putReqOwnC_intro (GF := GF) r rv dk dv (DFrac.own 1) k val [] (ufWire_nil _)
  ihave Ho := hO $$ [Hr Hk Hv Hu]
  · iframe Hr Hk Hv Hu
  have hF : putReqOwnC (GF := GF) r ⟨k, val, rv.Lease', rv.PrevKv', rv.IgnoreValue', rv.IgnoreLease', []⟩ ⊢ |={E}=> putReqRoC (GF := GF) r ⟨k, val, rv.Lease', rv.PrevKv', rv.IgnoreValue', rv.IgnoreLease', []⟩ :=
    putReqOwnC_freeze (GF := GF) r _ E
  imod hF $$ Ho with #Hf
  have hW : w ↦ wv ∗ putReqRoC (GF := GF) wv.RequestPut'
      ⟨k, val, rv.Lease', rv.PrevKv', rv.IgnoreValue', rv.IgnoreLease', []⟩ ⊢
      |==> reqOpURo (interface.mkOk reqOpTyP #w) (some (.put
        ⟨k, val, rv.Lease', rv.PrevKv', rv.IgnoreValue', rv.IgnoreLease', []⟩)) :=
    reqOpURo_put_intro w wv _
  rw [hrr, ← hreq] at hW
  imod hW $$ [Hw] with Hu
  · iframe Hw; iexact Hf
  imod reqOpRoC_lit p pv _ E $$ [Hp Hu] with #Hr
  · iframe Hp Hu; ipureintro; exact hpuf
  imodintro
  unfold reqOpFrozenAt
  iexists _
  iframe Hr
  ipureintro
  refine ⟨by rw [ho]; rfl, hiv, ?_⟩
  intro q hq
  simp only [reqOpLevels, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

/-- **`Op.toRequestOp`'s delete: a `RequestOp` wrapping a `DeleteRangeRequest` literal, frozen.** -/
theorem reqOpFrozenAt_delete (p w r : Loc) (pv : etcdserverpb.RequestOp)
    (wv : etcdserverpb.RequestOp_RequestDeleteRange) (rv : etcdserverpb.DeleteRangeRequest) (k e : List w8)
    (o : OpFull) (dk de : DFrac) (E : CoPset) :
    p ↦ pv ∗ w ↦ wv ∗ r ↦ rv ∗ rv.Key' ↦*{dk} k ∗ rv.RangeEnd' ↦*{de} e ∗
      ⌜pv.Request' = interface.mkOk reqOpTyD #w ∧ wv.RequestDeleteRange' = r ∧ rv.unknownFields' = slice.nil ∧
        pv.unknownFields' = slice.nil ∧ o = txn.deleteOpOf k e rv.PrevKv'⌝ ⊢
      |={E}=> reqOpFrozenAt (GF := GF) p (.delete o) := by
  iintro ⟨Hp, Hw, Hr, Hk, He, %h⟩
  obtain ⟨hreq, hrr, hruf, hpuf, ho⟩ := h
  have hU : ⊢ (ownSlice (GF := GF) rv.unknownFields' ([] : List w8) (DFrac.own 1)) := by
    rw [hruf]; exact ownSlice_nil _
  ihave Hu := hU
  have hO : r ↦ rv ∗ rv.Key' ↦*{dk} k ∗ rv.RangeEnd' ↦*{de} e ∗
      rv.unknownFields' ↦*{DFrac.own 1} ([] : List w8) ⊢ delRangeReqOwnC (GF := GF) r
      ⟨k, e, rv.PrevKv', []⟩ :=
    delRangeReqOwnC_intro (GF := GF) r rv dk de (DFrac.own 1) k e [] (ufWire_nil _)
  ihave Ho := hO $$ [Hr Hk He Hu]
  · iframe Hr Hk He Hu
  have hF : delRangeReqOwnC (GF := GF) r ⟨k, e, rv.PrevKv', []⟩ ⊢ |={E}=> delRangeReqRoC (GF := GF) r ⟨k, e, rv.PrevKv', []⟩ :=
    delRangeReqOwnC_freeze (GF := GF) r _ E
  imod hF $$ Ho with #Hf
  have hW : w ↦ wv ∗ delRangeReqRoC (GF := GF) wv.RequestDeleteRange' ⟨k, e, rv.PrevKv', []⟩ ⊢
      |==> reqOpURo (interface.mkOk reqOpTyD #w) (some (.delRange ⟨k, e, rv.PrevKv', []⟩)) :=
    reqOpURo_delRange_intro w wv _
  rw [hrr, ← hreq] at hW
  imod hW $$ [Hw] with Hu
  · iframe Hw; iexact Hf
  imod reqOpRoC_lit p pv _ E $$ [Hp Hu] with #Hr
  · iframe Hp Hu; ipureintro; exact hpuf
  imodintro
  unfold reqOpFrozenAt
  iexists _
  iframe Hr
  ipureintro
  refine ⟨by rw [ho]; rfl, trivial, ?_⟩
  intro q hq
  simp only [reqOpLevels, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

/-- **`Op.toRequestOp`'s nested transaction: a `RequestOp` wrapping `Op.toTxnRequest`'s frozen request,
frozen.** -/
theorem reqOpFrozenAt_txn (p w r : Loc) (pv : etcdserverpb.RequestOp) (wv : etcdserverpb.RequestOp_RequestTxn)
    (cs : List CmpModel) (ts es : List TxnOp) (E : CoPset) :
    p ↦ pv ∗ w ↦ wv ∗ txnReqFrozenFieldsAt (GF := GF) r cs ts es ∗
      ⌜pv.Request' = interface.mkOk reqOpTyT #w ∧ wv.RequestTxn' = r ∧ pv.unknownFields' = slice.nil⌝ ⊢
      |={E}=> reqOpFrozenAt (GF := GF) p (.txn cs ts es) := by
  unfold txnReqFrozenFieldsAt
  iintro ⟨Hp, Hw, ⟨%c, #Hc, %hc⟩, %h⟩
  obtain ⟨hreq, hrr, hpuf⟩ := h
  obtain ⟨hm, hok, hnil⟩ := hc
  have hW : w ↦ wv ∗ txnReqRoC (GF := GF) wv.RequestTxn' c ⊢
      |==> reqOpURo (interface.mkOk reqOpTyT #w) (some (.txn c)) :=
    reqOpURo_txn_intro w wv _
  rw [hrr, ← hreq] at hW
  imod hW $$ [Hw] with Hu
  · iframe Hw; iexact Hc
  imod reqOpRoC_lit p pv _ E $$ [Hp Hu] with #Hr
  · iframe Hp Hu; ipureintro; exact hpuf
  imodintro
  unfold reqOpFrozenAt
  iexists _
  iframe Hr
  ipureintro
  refine ⟨?_, hok, ?_⟩
  · simp only [reqOpToM, hm]
  · intro q hq
    simp only [reqOpLevels, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact hnil q hq

end laws

end EtcdGrove
end Perennial
