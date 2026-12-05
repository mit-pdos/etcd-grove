/-
**The interface of the KV service's `Txn` grpc message models on the client side** (#81 step S-B for Txn,
worker-b57933be, 2026-12-05; grpc lead 7444229990; `KVIface.lean`'s pattern): what the generated stub
`etcdserverpb/kVClient__Txn.lean` uses of `pbTxnRequest` and `pbTxnResponse` (`InvKVConn.lean`), so that no
client proof unfolds the models' `send`/`recv`/`recvOwn`/`blank`. Proved again over the models restated on
protobuf's instances in `TxnIfaceU.lean` (`pbTxnRequestU`, `TxnReqCodec.lean`; `pbTxnResponseU`,
`TxnRespCodec.lean`); at the switch S6 these proofs give way to those.

- **The producer law** (`pbTxnRequest_send_intro`) is over `txnReqFrozenAt`, not `txnReqAt`. The restated send
  owns the request with its comparisons and operations frozen as protobuf's messages and no unknown fields at
  any level; the old `txnReqAt` (read-only cells, nested unknown fields free and possibly shared: the F10 sweep,
  `notes/axiom-review/f10-sweep.md`) gives neither. `txnReqFrozenAt` is the literal form the restated send needs
  (`txnReqOwnC_intro`'s), and it gives the old one (`txnReqFrozenAt_txnReqAt`). Today's producer
  (`Op.toTxnRequest`) gives `txnReqAt` only: which client op model produces `txnReqFrozenAt` is S6's design.
- **Return law** (`pbTxnRequest_send_own`): what `Invoke` gives back of the request is an owned struct.
- **Blank law** (`pbTxnResponse_blank_intro`): the stub's zero reply is the model's `blank`.
- **Reader law** (`pbTxnResponse_recv_view`): the model's `recv` and `recvOwn` give the client's view of the
  reply, `txnRespMsg`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `pb.TxnRequest` value `req` holds the transaction `t`, its elements frozen as protobuf's messages**
(the literal form the restated `pbTxnRequestU`'s send needs, `txnReqOwnC_intro`): its three slices read-only
at frozen comparisons (`cmpRoC`) and operations (`reqOpsRoC`, nested transactions frozen too), a content `c`
with no unknown fields at any level (`txnReqUfNil`), the old model's content facts (`txnReqOkM`) and the
model `txnReqToM c = t`. The outer struct's own unknown fields are the caller's (`req.unknownFields'`). -/
def txnReqFrozenAt (req : etcdserverpb.TxnRequest) (t : TxnModel) : IProp GF :=
  iprop(∃ (c : TxnReqC) (ps1 ps2 ps3 : List Loc),
    req.Compare' ↦*□ ps1 ∗ ([∗list] q;x ∈ ps1;c.compare, cmpRoC q x) ∗
    req.Success' ↦*□ ps2 ∗ reqOpsRoC ps2 c.success ∗
    req.Failure' ↦*□ ps3 ∗ reqOpsRoC ps3 c.failure ∗
    ⌜txnReqToM c = t ∧ txnReqUfNil c ∧ txnReqOkM c⌝)

instance txnReqFrozenAt_persistent (req : etcdserverpb.TxnRequest) (t : TxnModel) :
    Persistent (txnReqFrozenAt (GF := GF) req t) := by
  unfold txnReqFrozenAt; infer_instance

/-! ## A frozen request's old view -/

/-- A frozen oneof whose member is its target's holds `compareUnionAt` of the operands read off it. -/
theorem cmpTUAt_compareUnionAt (iv : GoInterface) (T : CmpTarget) (tu : Option CmpTU)
    (key re : GoString) (op : CmpOp) (h : cmpTUFits T tu) :
    cmpTUAt (GF := GF) iv DFrac.discard DFrac.discard tu ⊢
      compareUnionAt iv ⟨key, re, T, op, cmpTUNum tu, cmpTUVal tu⟩ := by
  rcases tu with _ | (v | v | v | bs | v) <;> cases T <;> (try simp only [cmpTUFits] at h) <;>
    unfold cmpTUAt compareUnionAt <;> dsimp only [cmpTUNum, cmpTUVal]
  all_goals first
    | (iintro %Hiv
       isplitl []
       · ipureintro; rfl
       ileft; ipureintro; exact ⟨Hiv, rfl⟩)
    | (iintro ⟨%p, %Hiv, #Hf⟩
       isplitl []
       · ipureintro; rfl
       iright; iexists p; iframe Hf; ipureintro; exact Hiv.1)
    | (iintro ⟨%p, %s, %Hiv, #Hf, #Hs⟩
       isplitl []
       · ipureintro; rfl
       iright; iexists p, s; iframe Hf Hs; ipureintro; exact Hiv.1)

/-- **A frozen comparison holds its old view** (`cmpOkM`: its codes in the enumerations, its oneof's member
its target's). -/
theorem cmpRoC_compareAt (q : Loc) (x : CmpC) (h : cmpOkM x) :
    cmpRoC (GF := GF) q x ⊢ ⌜q ≠ null⌝ ∗ compareAt q (cmpToM x) := by
  obtain ⟨ht, hr, hf⟩ := h
  unfold cmpRoC cmpCells cmpFields compareAt
  dsimp only [cmpToM]
  rw [hr, ht]
  iintro ⟨%hq, ⟨%s3, %s4, %iv, ⟨#HR, #HT, #HK, #HE, #HU⟩, #Hk, #He, #Htu⟩, -, -⟩
  isplitl []
  · ipureintro; exact hq
  iexists s3, s4, iv
  iframe HR HT HK Hk HE He HU
  iapply cmpTUAt_compareUnionAt iv (cmpTargetOfCode x.target) x.targetUnion x.key x.rangeEnd
    (cmpOpOfCode x.result) hf
  iexact Htu

/-- **Frozen comparisons hold their old view.** -/
theorem cmpsRoC_comparesAt (ps : List Loc) (cs : List CmpC) (h : ∀ x ∈ cs, cmpOkM x) :
    ([∗list] q;x ∈ ps;cs, cmpRoC (GF := GF) q x) ⊢ comparesAt ps (cs.map cmpToM) := by
  unfold comparesAt
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  isplitl []
  · ipureintro; simpa using hl
  imodintro
  iintro %i %p %m %h1 %h2
  rw [List.getElem?_map] at h2
  cases hx : cs[i]? with
  | none => rw [hx] at h2; cases h2
  | some x =>
    rw [hx] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    subst h2
    iapply cmpRoC_compareAt p x (h x (List.mem_of_getElem? hx))
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ q x => cmpRoC (GF := GF) q x) h1 hx)
    iexact H

/-- A frozen range request holds its old view. -/
theorem rangeReqRoC_rangeReqAt (q : Loc) (r : RangeReqC) :
    rangeReqRoC (GF := GF) q r ⊢ rangeReqAt q (rangeReqToM r) := by
  unfold rangeReqRoC rangeReqCells rangeReqFields rangeReqAt
  iintro ⟨%hq, ⟨%s1, %s2, ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩,
    #Hk, #He⟩, -, -⟩
  isplitl []
  · ipureintro; exact hq
  iexists s1, s2, r.key, r.rangeEnd, r.revision, r.limit, r.sortOrder, r.sortTarget, r.serializable,
    r.keysOnly, r.countOnly, r.minModRevision, r.maxModRevision, r.minCreateRevision, r.maxCreateRevision
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 Hk He
  ipureintro; rfl

/-- A frozen put request holds its old view. -/
theorem putReqRoC_putReqAt (q : Loc) (r : PutReqC) :
    putReqRoC (GF := GF) q r ⊢ putReqAt q (putReqToM r) := by
  unfold putReqRoC putReqCells putReqFields putReqAt
  iintro ⟨%hq, ⟨%ks, %vs, ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩, #Hk, #Hv⟩, -, -⟩
  isplitl []
  · ipureintro; exact hq
  iexists ks, vs, r.key, r.value, r.lease, r.prevKv, r.ignoreValue, r.ignoreLease
  iframe H1 H2 H3 H4 H5 H6 Hk Hv
  ipureintro; rfl

/-- A frozen delete request holds its old view. -/
theorem delRangeReqRoC_deleteReqAt (q : Loc) (r : DelRangeReqC) :
    delRangeReqRoC (GF := GF) q r ⊢ deleteReqAt q (delRangeReqToM r) := by
  unfold delRangeReqRoC delRangeReqCells delRangeReqFields deleteReqAt
  iintro ⟨%hq, ⟨%s1, %s2, ⟨#H1, #H2, #H3⟩, #Hk, #He⟩, -, -⟩
  isplitl []
  · ipureintro; exact hq
  iexists s1, s2, r.key, r.rangeEnd, r.prevKv
  iframe H1 H2 H3 Hk He
  ipureintro; rfl

mutual
/-- **A frozen operation holds its old view** (by structural recursion, as `reqOpRoC_fz`). -/
theorem reqOpRoC_reqOpAt (p : Loc) : ∀ c : ReqOpC, reqOpOkM c →
    reqOpRoC (GF := GF) p c ⊢ reqOpAt p (reqOpToM c)
  | ⟨none, _⟩, h => by simp only [reqOpOkM] at h
  | ⟨some (.range r), _⟩, _ => by
    simp only [reqOpRoC, reqOpURo, reqOpToM, reqOpAt]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨hiv, -⟩ := hiv
    subst hiv
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    iapply rangeReqRoC_rangeReqAt; iexact HQ
  | ⟨some (.delRange r), _⟩, _ => by
    simp only [reqOpRoC, reqOpURo, reqOpToM, reqOpAt]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨hiv, -⟩ := hiv
    subst hiv
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    iapply delRangeReqRoC_deleteReqAt; iexact HQ
  | ⟨some (.put r), _⟩, h => by
    simp only [reqOpOkM] at h
    simp only [reqOpRoC, reqOpURo, reqOpToM]
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨hiv, -⟩ := hiv
    subst hiv
    iapply reqOpAt_put p w q (putReqToM r) (by simpa [putReqToM] using h)
    isplitl []
    · ipureintro; exact hp
    iframe HR HW
    iapply putReqRoC_putReqAt; iexact HQ
  | ⟨some (.txn t), _⟩, h => by
    simp only [reqOpOkM] at h
    simp only [reqOpRoC, reqOpURo, reqOpToM]
    refine .trans ?_ (reqOpAt_txn p _ _ _).2
    iintro ⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, -, -⟩
    obtain ⟨hiv, -⟩ := hiv
    subst hiv
    isplitl []
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    iapply txnReqRoC_fieldsAt q t h; iexact HQ
/-- **A frozen nested transaction holds the old view of its fields.** -/
theorem txnReqRoC_fieldsAt (q : Loc) : ∀ t : TxnReqC, txnReqOkM t →
    txnReqRoC (GF := GF) q t ⊢ ⌜q ≠ null⌝ ∗
      txnReqFieldsAt q (txnReqToM t).cmps (txnReqToM t).thenOps (txnReqToM t).elseOps
  | .mk cs ss fs _, h => by
    simp only [txnReqOkM] at h
    obtain ⟨hc, hs, hf⟩ := h
    simp only [txnReqRoC, txnReqFieldsAt, txnReqToM]
    iintro ⟨%hq, ⟨⟨%s1, %ps1, #A1, #A2, #A3⟩, ⟨%s2, %ps2, #B1, #B2, #B3⟩,
      ⟨%s3, %ps3, #C1, #C2, #C3⟩⟩, -, -⟩
    isplitl []
    · ipureintro; exact hq
    iexists s1, s2, s3, ps1, ps2, ps3
    iframe A1 A2 B1 B2 C1 C2
    isplitl []
    · iapply cmpsRoC_comparesAt ps1 cs hc; iexact A3
    isplitl []
    · iapply reqOpsRoC_reqOpsAt ps2 ss hs; iexact B3
    iapply reqOpsRoC_reqOpsAt ps3 fs hf; iexact C3
/-- **Frozen operations hold their old view.** -/
theorem reqOpsRoC_reqOpsAt : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsOkM cs →
    reqOpsRoC (GF := GF) ps cs ⊢ reqOpsAt ps (reqOpsToM cs)
  | [], [], _ => by simp only [reqOpsRoC, reqOpsToM, reqOpsAt]; exact .rfl
  | q :: qs, c :: cs, h => by
    simp only [reqOpsOkM] at h
    simp only [reqOpsRoC, reqOpsToM, reqOpsAt]
    iintro ⟨#A, #B⟩
    isplitl
    · iapply reqOpRoC_reqOpAt q c h.1; iexact A
    · iapply reqOpsRoC_reqOpsAt qs cs h.2; iexact B
  | [], _ :: _, _ => by simp only [reqOpsRoC, reqOpsToM, reqOpsAt]; exact .rfl
  | _ :: _, [], _ => by simp only [reqOpsRoC, reqOpsToM, reqOpsAt]; exact .rfl
end

/-- **A frozen request holds the old model's view** (each comparison's and operation's old view read off
its frozen cells, recursively). -/
theorem txnReqFrozenAt_txnReqAt (req : etcdserverpb.TxnRequest) (t : TxnModel) :
    txnReqFrozenAt (GF := GF) req t ⊢ txnReqAt req t := by
  unfold txnReqFrozenAt txnReqAt
  iintro ⟨%c, %ps1, %ps2, %ps3, #A1, #A2, #B1, #B2, #C1, #C2, %h⟩
  obtain ⟨rfl, -, hok⟩ := h
  rcases c with ⟨cs, ss, fs, uf⟩
  simp only [txnReqOkM] at hok
  obtain ⟨hc, hs, hf⟩ := hok
  simp only [TxnReqC.compare, TxnReqC.success, TxnReqC.failure, txnReqToM]
  iexists ps1, ps2, ps3
  iframe A1 B1 C1
  isplitl []
  · iapply cmpsRoC_comparesAt ps1 cs hc; iexact A2
  isplitl []
  · iapply reqOpsRoC_reqOpsAt ps2 ss hs; iexact B2
  iapply reqOpsRoC_reqOpsAt ps3 fs hf; iexact C2

/-! ## The request -/

theorem pbTxnRequest_send_intro (inp : Loc) (req : etcdserverpb.TxnRequest) (t : TxnModel)
    (hu : req.unknownFields' = slice.nil)
    (_hw : (pbTxnRequest (GF := GF)).wireLen t < grpcMsgMax)
    (_hd : txnModelDepth t ≤ pbRecursionLimit) :
    inp ↦ req ∗ txnReqFrozenAt req t ⊢ |={⊤}=> (pbTxnRequest (GF := GF)).send inp t := by
  simp only [pbTxnRequest]
  iintro ⟨Hl, #Hf⟩
  ihave #Ha := txnReqFrozenAt_txnReqAt req t $$ Hf
  imodintro
  iexists req
  iframe Hl Ha
  ipureintro; exact hu

theorem pbTxnRequest_send_own (inp : Loc) (t : TxnModel) :
    (pbTxnRequest (GF := GF)).send inp t ⊢ ∃ v : etcdserverpb.TxnRequest, inp ↦ v := by
  simp only [pbTxnRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-! ## The reply -/

theorem pbTxnResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.TxnResponse) ⊢ (pbTxnResponse (GF := GF)).blank l := .rfl

theorem pbTxnResponse_recv_view (l : Loc) (m : TxnRespM) :
    (pbTxnResponse (GF := GF)).recv l m ∗ (pbTxnResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> txnRespMsg l m := by
  simp only [pbTxnResponse]
  iintro ⟨H, -⟩; imodintro; iexact H

end defs

end EtcdGrove
end Perennial
