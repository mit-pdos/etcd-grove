/-
**A frozen Txn request's old view** (#81 S6T, helper s12u of grpc lead 12, 2026-12-05; ledger "S6T: the Txn
request model's `send` frozen"): the frozen comparisons, operations and request (`cmpRoC`, `reqOpsRoC`,
`txnReqFrozenAt`) give the old model's read-only views (`comparesAt`, `reqOpsAt`, `txnReqAt`). Moved here from
`TxnIface.lean` with their names, statements and proofs unchanged, below `PerTypeTxn`, whose `ReqSat` reads the
old view off the registered model's frozen `send`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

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

/-! ## A frozen request's old view -/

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

end defs

end EtcdGrove
end Perennial
