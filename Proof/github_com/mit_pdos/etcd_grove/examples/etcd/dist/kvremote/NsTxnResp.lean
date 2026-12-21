/- Lean-first (no Rocq counterpart).

# A reply to a prefixed transaction has `txnRes`'s kinds, keys stripped (etcd-grove#100, 2026-12-19)

`txn.Commit`'s reply through the namespace wrapper answers the prefixed request (`opRespsRel false` of the
prefixed branch), whatever the store; `txnRes` reads its responses with their keys stripped
(`OpRespM.unpfxL`). Each is of its operation's kind, nested ones too (`RespsOk`, what `txnRes.spec` takes):
the relation's shape (`opRespsShape`: the constructors and a nested transaction's branch) is all
`respsOk_of_rel` (`TxnRespOk.lean`) reads, and neither the prefix nor stripping the keys changes it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnRespOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-! ## The shape of a reply -/

mutual
/-- **A response of the operation's kind** (a nested transaction's: its branch's, by its verdict). -/
def nsRespShape : TxnOp → OpRespM → Prop
  | .get _, .range .. => True
  | .put .., .put .. => True
  | .putKeep .., .put .. => True
  | .putIgnVal .., .put .. => True
  | .delete _, .delete .. => True
  | .txn _ ts es, .txn _ ok ms => if ok then nsRespsShape ts ms else nsRespsShape es ms
  | _, _ => False
/-- `nsRespShape` of each operation, in order. -/
def nsRespsShape : List TxnOp → List OpRespM → Prop
  | [], [] => True
  | op :: ops, m :: ms => nsRespShape op m ∧ nsRespsShape ops ms
  | _, _ => False
end

mutual
theorem nsShape_of_rel : ∀ (op : TxnOp) (r : TxnOpResult) (m : OpRespM),
    opRespRel false op r m → nsRespShape op m
  | .get _, r, m, h => by cases r <;> cases m <;> simp_all [opRespRel, nsRespShape]
  | .put _ _ _, r, m, h => by cases r <;> cases m <;> simp_all [opRespRel, nsRespShape]
  | .putKeep _ _, r, m, h => by cases r <;> cases m <;> simp_all [opRespRel, nsRespShape]
  | .putIgnVal _ _, r, m, h => by cases r <;> cases m <;> simp_all [opRespRel, nsRespShape]
  | .delete _, r, m, h => by cases r <;> cases m <;> simp_all [opRespRel, nsRespShape]
  | .txn cs ts es, r, m, h => by
    cases r <;> cases m <;> first | (simp [opRespRel] at h; done) | skip
    rename_i ok rs rv ok' ms
    simp only [opRespRel] at h
    obtain ⟨hok, hr⟩ := h
    subst hok
    simp only [nsRespShape]
    cases ok'
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact nsShapes_of_rel es rs ms hr
    · simp only [↓reduceIte] at hr ⊢
      exact nsShapes_of_rel ts rs ms hr
theorem nsShapes_of_rel : ∀ (ops : List TxnOp) (rs : List TxnOpResult) (ms : List OpRespM),
    opRespsRel false ops rs ms → nsRespsShape ops ms
  | [], [], [], _ => trivial
  | op :: ops, r :: rs, m :: ms, h => by
    simp only [opRespsRel] at h
    simp only [nsRespsShape]
    exact ⟨nsShape_of_rel op r m h.1, nsShapes_of_rel ops rs ms h.2⟩
  | [], [], _ :: _, h => by simp [opRespsRel] at h
  | [], _ :: _, _, h => by simp [opRespsRel] at h
  | _ :: _, [], _, h => by simp [opRespsRel] at h
  | _ :: _, _ :: _, [], h => by simp [opRespsRel] at h
end

mutual
theorem nsShape_unpfx (p : GoString) (n : Nat) : ∀ (op : TxnOp) (m : OpRespM),
    nsRespShape (op.pfx p) m → nsRespShape op (m.unpfx n)
  | .get _, m, h => by cases m <;> simp_all [TxnOp.pfx, nsRespShape, OpRespM.unpfx]
  | .put _ _ _, m, h => by cases m <;> simp_all [TxnOp.pfx, nsRespShape, OpRespM.unpfx]
  | .putKeep _ _, m, h => by cases m <;> simp_all [TxnOp.pfx, nsRespShape, OpRespM.unpfx]
  | .putIgnVal _ _, m, h => by cases m <;> simp_all [TxnOp.pfx, nsRespShape, OpRespM.unpfx]
  | .delete _, m, h => by cases m <;> simp_all [TxnOp.pfx, nsRespShape, OpRespM.unpfx]
  | .txn cs ts es, m, h => by
    cases m <;> first | (simp [TxnOp.pfx, nsRespShape] at h; done) | skip
    rename_i rv ok ms
    simp only [TxnOp.pfx, nsRespShape] at h
    simp only [OpRespM.unpfx, nsRespShape]
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact nsShapes_unpfx p n es ms h
    · simp only [↓reduceIte] at h ⊢
      exact nsShapes_unpfx p n ts ms h
theorem nsShapes_unpfx (p : GoString) (n : Nat) : ∀ (ops : List TxnOp) (ms : List OpRespM),
    nsRespsShape (TxnOp.pfxL p ops) ms → nsRespsShape ops (OpRespM.unpfxL n ms)
  | [], [], _ => trivial
  | op :: ops, m :: ms, h => by
    simp only [TxnOp.pfxL, nsRespsShape] at h
    simp only [OpRespM.unpfxL, nsRespsShape]
    exact ⟨nsShape_unpfx p n op m h.1, nsShapes_unpfx p n ops ms h.2⟩
  | [], _ :: _, h => by simp [TxnOp.pfxL, nsRespsShape] at h
  | _ :: _, [], h => by simp [TxnOp.pfxL, nsRespsShape] at h
end

/-- **A reply of the request's shape has `txnRes`'s kinds** (`respsOk_of_rel`, over the shape). -/
theorem respsOk_of_shape (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) :
    ∀ (n : Nat) (fr : Int), msr x fr true = n → ∀ (ops : List TOp), (∀ op ∈ ops, op ∈ allOpsL x) →
      ∀ (ms : List OpRespM), nsRespsShape ((txnOpsL x fr ops).map opWire) ms → RespsOk x fr ops 0 ms := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr hn ops hops
  induction ops with
  | nil =>
    intro ms h
    have he : txnOpsL x fr [] = [] := by
      have := txnOpsL_eq x hok fr [] (by simp); simp [OpT.txnOps] at this; exact this.symm
    rw [he] at h
    cases ms <;> simp [nsRespsShape] at h
    simp [RespsOk]
  | cons op ops ih =>
    intro ms h
    obtain ⟨a, ha, hl⟩ := txnOpsL_cons x hok fr op ops hops
    rw [hl] at h
    have hops' : ∀ o ∈ ops, o ∈ allOpsL x := fun o h => hops o (List.mem_cons_of_mem _ h)
    cases ms with
    | nil => simp [nsRespsShape] at h
    | cons m ms =>
    simp only [List.map_cons, nsRespsShape] at h
    obtain ⟨hr, hrest⟩ := h
    refine ⟨?_, (respsOk_cons x fr op ops 0 ms).2 (ih hops' ms hrest)⟩
    simp only [List.getD_cons_zero]
    by_cases k1 : op.Kind' = W64 1
    · cases m <;> simp [RespOk, k1]
    by_cases k2 : op.Kind' = W64 2
    · rw [opTL_del x fr op k2] at ha
      simp only [OpT.txnOp] at ha
      unfold txnOpOf at ha
      rw [delModel_t] at ha
      simp only [show (W64 3 : w64) ≠ W64 1 by decide, show (W64 3 : w64) ≠ W64 2 by decide,
        ↓reduceIte, Option.some.injEq] at ha
      subst ha
      cases m <;> simp [opWire, nsRespShape] at hr
      simp [RespOk, k2]
    by_cases k0 : op.Kind' = W64 0
    · rw [opTL_get x fr op k0] at ha
      simp only [OpT.txnOp] at ha
      unfold txnOpOf at ha
      rw [getModel_t, getModel_rev] at ha
      simp only [↓reduceIte, Option.some.injEq] at ha
      subst ha
      cases m <;> simp [opWire, nsRespShape] at hr
      simp [RespOk, k0]
    -- a nested transaction
    rw [opTL_txn x fr op k1 k2 k0] at ha
    obtain ⟨t, ht⟩ : ∃ t, t = nodeTxL x fr (sint.Z op.Sub') := ⟨_, rfl⟩
    rw [← ht] at ha
    have hsub := nodeTx_ops_sub x fr (sint.Z op.Sub')
    rw [← ht] at hsub
    have hT : ∀ o ∈ t.thn, o ∈ allOpsL x := fun o h => hsub o (List.mem_append_left _ h)
    have hE : ∀ o ∈ t.els, o ∈ allOpsL x := fun o h => hsub o (List.mem_append_right _ h)
    have eT := txnOpsL_eq x hok t.idx t.thn hT
    have eE := txnOpsL_eq x hok t.idx t.els hE
    simp only [OpT.txnOp, eT, eE, Option.some.injEq] at ha
    subst ha
    simp only [opWire, attach_map_pat] at hr
    cases m with
    | txn rev ok' ms' =>
      simp only [nsRespShape] at hr
      have hbr := hr
      simp only [RespOk, ← ht]
      right
      refine ⟨k0, k2, ?_⟩
      by_cases he : t.thn = [] ∧ t.els = []
      · cases ok' <;> simp only [branchL, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
        · rw [he.2] at hbr ⊢
          have : txnOpsL x t.idx [] = [] := by
            have := txnOpsL_eq x hok t.idx [] (by simp); simp [OpT.txnOps] at this; exact this.symm
          rw [this] at hbr
          cases ms' <;> simp [nsRespsShape] at hbr
          simp [RespsOk]
        · rw [he.1] at hbr ⊢
          have : txnOpsL x t.idx [] = [] := by
            have := txnOpsL_eq x hok t.idx [] (by simp); simp [OpT.txnOps] at this; exact this.symm
          rw [this] at hbr
          cases ms' <;> simp [nsRespsShape] at hbr
          simp [RespsOk]
      have hlt : msr x t.idx true < n := by
        rw [← hn, ht]
        apply msr_nodeTx
        intro _
        rw [← ht]
        by_cases h1 : t.thn = []
        · right; intro h2; exact he ⟨h1, h2⟩
        · left; exact h1
      cases ok'
      · simp only [branchL, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
        exact IH _ hlt t.idx rfl t.els hE ms' hbr
      · simp only [branchL, ↓reduceIte] at hbr ⊢
        exact IH _ hlt t.idx rfl t.thn hT ms' hbr
    | _ => simp [nsRespShape] at hr

/-- **A reply to the prefixed branch, keys stripped, has `txnRes`'s kinds** (see the file header). -/
theorem respsOk_pfx (p : GoString) (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) (ops : List TOp)
    (hops : ∀ op ∈ ops, op ∈ allOpsL x) (rs : List TxnOpResult) (ms : List OpRespM)
    (h : opRespsRel false (TxnOp.pfxL p ((txnOpsL x fr ops).map opWire)) rs ms) :
    RespsOk x fr ops 0 (OpRespM.unpfxL p.length ms) :=
  respsOk_of_shape x hok _ fr rfl ops hops _
    (nsShapes_unpfx p p.length _ _ (nsShapes_of_rel _ rs ms h))

end pure

end etcd_dist
end EtcdGrove
end Perennial
