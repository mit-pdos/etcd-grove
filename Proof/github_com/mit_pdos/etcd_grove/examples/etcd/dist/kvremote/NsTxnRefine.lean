/- Lean-first (no Rocq counterpart).

# A transaction through the namespace wrapper, read at the view (etcd-grove#100, 2026-12-19)

The transaction the wrapper sends is the caller's prefixed (`TxnModel.pfx`). Its comparisons hold at a
prefixed store as the caller's do at the store (`cmpHolds_pfx`), so the verdict is the same (`txnOk_pfx`).
The server's run of the prefixed transaction at a prefixed store is the run of the transaction, its
changes and results prefixed (`srvRunTxn_pfx`); its responses, keys stripped, answer the transaction
(`opRespsRel_unpfx`); a put's refusal at the apply is the same (`txnRefusedAt_pfx`). So the reply of the
prefixed transaction at a store under the prefix is, keys stripped, the transaction's at the view
(`txnOkAtW_view`), given that the handler's check refuses both alike (`NsTxnCheck.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnCallDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client

section pure
variable [GooseExts]

theorem cmpKv_pfx (p : GoString) (c : CmpModel) (v : EtcdKv) : cmpKv (c.pfx p) (v.pk p) = cmpKv c v := by
  cases c; rfl

theorem zeroKv_pk (p k : GoString) : zeroKv (p ++ k) = (zeroKv k).pk p := rfl

/-- **A prefixed comparison holds at a prefixed store as the comparison at the store.** -/
theorem cmpHolds_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (c : CmpModel) :
    cmpHolds (s.map (EtcdKv.pk p)) (c.pfx p) = cmpHolds s c := by
  have hsel : (s.map (EtcdKv.pk p)).filter (fun v => inRange (c.pfx p).key (c.pfx p).rangeEnd v.key) =
      (s.filter (fun v => inRange c.key c.rangeEnd v.key)).map (EtcdKv.pk p) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro v _
    simp only [Function.comp, CmpModel.pfx, EtcdKv.pk_key]
    exact inRange_pfx p hp c.key c.rangeEnd v.key
  unfold cmpHolds
  simp only
  rw [hsel]
  have ht : (c.pfx p).target = c.target := rfl
  by_cases h : s.filter (fun v => inRange c.key c.rangeEnd v.key) = []
  · rw [h, List.map_nil, if_pos rfl, if_pos rfl, ht]
    show (c.target != .value && cmpKv (c.pfx p) (zeroKv (p ++ c.key))) = _
    rw [zeroKv_pk, cmpKv_pfx]
  · have h' : (s.filter (fun v => inRange c.key c.rangeEnd v.key)).map (EtcdKv.pk p) ≠ [] := by
      simpa using h
    rw [if_neg h', if_neg h, List.all_map]
    congr 1

theorem cmpsAll_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (cs : List CmpModel) :
    (cs.map (CmpModel.pfx p)).all (cmpHolds (s.map (EtcdKv.pk p))) = cs.all (cmpHolds s) := by
  rw [List.all_map]
  congr 1
  funext c
  exact cmpHolds_pfx p hp s c

/-- **A prefixed transaction's verdict at a prefixed store is the transaction's at the store.** -/
theorem txnOk_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (t : TxnModel) :
    txn.txnOk (s.map (EtcdKv.pk p)) (t.pfx p) = txn.txnOk s t :=
  cmpsAll_pfx p hp s t.cmps

/-! ## The wire transaction -/

theorem TxnOp.pfxL_eq_map (p : GoString) : ∀ ts : List TxnOp, TxnOp.pfxL p ts = ts.map (TxnOp.pfx p)
  | [] => rfl
  | t :: ts => by simp only [TxnOp.pfxL, List.map_cons, TxnOp.pfxL_eq_map p ts]

mutual
theorem opWire_pfx (p : GoString) : ∀ op : TxnOp, opWire (op.pfx p) = (opWire op).pfx p
  | .get o => by simp only [TxnOp.pfx, opWire, rangeWireOf_pfx]
  | .delete o => by simp only [TxnOp.pfx, opWire, deleteWireOf_pfx]
  | .put _ _ _ => by simp [TxnOp.pfx, opWire]
  | .putKeep _ _ => by simp [TxnOp.pfx, opWire]
  | .putIgnVal _ _ => by simp [TxnOp.pfx, opWire]
  | .txn cs ts es => by
    simp only [TxnOp.pfx, opWire_txn]
    rw [opWireL_pfx p ts, opWireL_pfx p es]
theorem opWireL_pfx (p : GoString) :
    ∀ ts : List TxnOp, (TxnOp.pfxL p ts).map opWire = TxnOp.pfxL p (ts.map opWire)
  | [] => rfl
  | t :: ts => by simp only [TxnOp.pfxL, List.map_cons, opWire_pfx p t, opWireL_pfx p ts]
end

/-- **The wire model of a prefixed transaction is the prefixed wire model.** -/
theorem txnWireOf_pfx (p : GoString) (t : TxnModel) : txnWireOf (t.pfx p) = (txnWireOf t).pfx p := by
  simp only [txnWireOf, TxnModel.pfx, opWireL_pfx]

theorem branch_pfx (p : GoString) (t : TxnModel) (ok : Bool) :
    (t.pfx p).branch ok = TxnOp.pfxL p (t.branch ok) := by
  cases ok <;> rfl

theorem opIsGet_pfx (p : GoString) (op : TxnOp) : txn.opIsGet (op.pfx p) = txn.opIsGet op := by
  cases op <;> rfl

theorem opIsSerGet_pfx (p : GoString) (op : TxnOp) : txn.opIsSerGet (op.pfx p) = txn.opIsSerGet op := by
  cases op <;> rfl

theorem txnReadonly_pfx (p : GoString) (t : TxnModel) : txn.txnReadonly (t.pfx p) = txn.txnReadonly t := by
  simp only [txn.txnReadonly, TxnModel.pfx, TxnOp.pfxL_eq_map, ← List.map_append, List.all_map]
  congr 1; funext op; exact opIsGet_pfx p op

theorem txnServedLocally_pfx (p : GoString) (t : TxnModel) :
    txn.txnServedLocally (t.pfx p) = txn.txnServedLocally t := by
  simp only [txn.txnServedLocally, txn.txnSerializable, TxnModel.pfx, TxnOp.pfxL_eq_map, ← List.map_append,
    List.all_map, List.isEmpty_map]
  congr 2; funext op; exact opIsSerGet_pfx p op

mutual
theorem opPlainK_pfx (p : GoString) : ∀ op : TxnOp, txn.opPlainK (op.pfx p) ↔ txn.opPlainK op
  | .get _ => Iff.rfl
  | .put _ _ _ => Iff.rfl
  | .putKeep _ _ => Iff.rfl
  | .putIgnVal _ _ => Iff.rfl
  | .delete _ => Iff.rfl
  | .txn _ ts es => by
    simp only [TxnOp.pfx, txn.opPlainK]
    rw [opsPlainK_pfx p ts, opsPlainK_pfx p es]
theorem opsPlainK_pfx (p : GoString) : ∀ ops : List TxnOp, txn.opsPlainK (TxnOp.pfxL p ops) ↔ txn.opsPlainK ops
  | [] => Iff.rfl
  | op :: ops => by
    simp only [TxnOp.pfxL, txn.opsPlainK]
    rw [opPlainK_pfx p op, opsPlainK_pfx p ops]
end

theorem txnPlainK_pfx (p : GoString) (t : TxnModel) : txn.txnPlainK (t.pfx p) ↔ txn.txnPlainK t := by
  simp only [txn.txnPlainK, TxnModel.pfx, opsPlainK_pfx]

/-! ## Keys not empty (what makes the handler's check commute with the prefix) -/

mutual
/-- Every key of the operation (a nested transaction's comparisons' and operations', at every depth) is
not empty. -/
def _root_.Perennial.EtcdGrove.TxnOp.keysNe : TxnOp → Prop
  | .get o => o.key ≠ []
  | .delete o => o.key ≠ []
  | .put k _ _ => k ≠ []
  | .putKeep k _ => k ≠ []
  | .putIgnVal k _ => k ≠ []
  | .txn cs ts es => (∀ c ∈ cs, c.key ≠ []) ∧ TxnOp.keysNeL ts ∧ TxnOp.keysNeL es
/-- `TxnOp.keysNe` of each operation. -/
def _root_.Perennial.EtcdGrove.TxnOp.keysNeL : List TxnOp → Prop
  | [] => True
  | op :: ops => TxnOp.keysNe op ∧ TxnOp.keysNeL ops
end

/-- **Every key of the transaction is not empty** (its comparisons' and operations', at every depth). -/
def _root_.Perennial.EtcdGrove.TxnModel.keysNe (t : TxnModel) : Prop :=
  (∀ c ∈ t.cmps, c.key ≠ []) ∧ TxnOp.keysNeL t.thenOps ∧ TxnOp.keysNeL t.elseOps

/-! ## The server's run of a prefixed transaction -/

mutual
/-- A transaction operation's result with its key-values prefixed. -/
def _root_.Perennial.EtcdGrove.TxnOpResult.pk (p : GoString) : TxnOpResult → TxnOpResult
  | .range sel n => .range (sel.map (EtcdKv.pk p)) n
  | .put => .put
  | .delete n => .delete n
  | .txn ok rs => .txn ok (TxnOpResult.pkL p rs)
/-- `TxnOpResult.pk` of each result. -/
def _root_.Perennial.EtcdGrove.TxnOpResult.pkL (p : GoString) : List TxnOpResult → List TxnOpResult
  | [] => []
  | r :: rs => TxnOpResult.pk p r :: TxnOpResult.pkL p rs
end

theorem rangeSel_pfx (p : GoString) (hp : PfxGood p) (s : List EtcdKv) (o : OpFull) :
    rangeSel (s.map (EtcdKv.pk p)) (o.pfx p) = (rangeSel s o).map (EtcdKv.pk p) := by
  unfold rangeSel
  rw [rangeIn_pfx p hp, List.filter_map]
  rfl

mutual
theorem srvOp_pfx (p : GoString) (hp : PfxGood p) (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp),
      txn.srvOp (s0.map (EtcdKv.pk p)) r (s.map (EtcdKv.pk p)) (op.pfx p) =
        ((txn.srvOp s0 r s op).1.map (Change.pk p), (txn.srvOp s0 r s op).2.pk p)
  | s, .get o => by
    simp only [TxnOp.pfx, txn.srvOp, List.map_nil, TxnOpResult.pk, rangeSel_pfx p hp,
      rangeIn_pfx p hp, List.length_map]
  | s, .put k v l => rfl
  | s, .putKeep k v => by
    simp only [TxnOp.pfx, txn.srvOp, findKey_pk, Option.map_map, List.map_cons, List.map_nil,
      TxnOpResult.pk, Change.pk]
    rfl
  | s, .putIgnVal k l => by
    simp only [TxnOp.pfx, txn.srvOp, findKey_pk, Option.map_map, List.map_cons, List.map_nil,
      TxnOpResult.pk, Change.pk]
    rfl
  | s, .delete o => by
    simp only [TxnOp.pfx, txn.srvOp, rangeIn_pfx p hp, List.map_map, List.length_map, TxnOpResult.pk]
    rfl
  | s, .txn cs ts es => by
    simp only [TxnOp.pfx, txn.srvOp]
    rw [cmpsAll_pfx p hp s0 cs]
    cases cs.all (cmpHolds s0) with
    | true => simp only [srvOps_pfx p hp s0 r s ts, TxnOpResult.pk]
    | false => simp only [srvOps_pfx p hp s0 r s es, TxnOpResult.pk]
theorem srvOps_pfx (p : GoString) (hp : PfxGood p) (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp),
      txn.srvOps (s0.map (EtcdKv.pk p)) r (s.map (EtcdKv.pk p)) (TxnOp.pfxL p ops) =
        ((txn.srvOps s0 r s ops).1.map (Change.pk p), TxnOpResult.pkL p (txn.srvOps s0 r s ops).2)
  | s, [] => rfl
  | s, op :: ops => by
    simp only [TxnOp.pfxL, txn.srvOps_cons, srvOp_pfx p hp s0 r s op, applyChanges_pk,
      srvOps_pfx p hp s0 r _ ops, List.map_append, TxnOpResult.pkL]
end

/-- **The server's run of a prefixed transaction at a prefixed store**: the same verdict, the changes and
results prefixed. -/
theorem srvRunTxn_pfx (p : GoString) (hp : PfxGood p) (r : w64) (s : List EtcdKv) (t : TxnModel) :
    txn.srvRunTxn r (s.map (EtcdKv.pk p)) (t.pfx p) =
      ((txn.srvRunTxn r s t).1, (txn.srvRunTxn r s t).2.1.map (Change.pk p),
        TxnOpResult.pkL p (txn.srvRunTxn r s t).2.2) := by
  unfold txn.srvRunTxn
  rw [txnOk_pfx p hp, branch_pfx, srvOps_pfx p hp]

/-! ## The responses, keys stripped -/

theorem leaseZ_unpfx (fast : Bool) (n : Nat) (v : EtcdKv) :
    txn.leaseZ fast (v.unpfx n) = (txn.leaseZ fast v).unpfx n := by
  unfold txn.leaseZ; cases fast <;> rfl

theorem kvRec_unpfx (b : Bool) (n : Nat) (v : EtcdKv) :
    (fun v : EtcdKv => if b = true then { v with value := [] } else v) (v.unpfx n) =
      (EtcdKv.unpfx n ∘ fun v : EtcdKv => if b = true then { v with value := [] } else v) v := by
  cases b <;> rfl

theorem rangeKvsOk_pfx (p : GoString) (o : OpFull) (sel kvs : List EtcdKv)
    (h : rangeKvsOk (o.pfx p) (sel.map (EtcdKv.pk p)) kvs) :
    rangeKvsOk o sel (kvs.map (EtcdKv.unpfx p.length)) := by
  obtain ⟨l, hperm, h0, hasc, hdesc, heq⟩ := h
  have hmem : ∀ v ∈ l, p <+: v.key := by
    intro v hv
    exact keys_pk p _ v (hperm.mem_iff.1 hv)
  have hpw : ∀ (R : EtcdKv → EtcdKv → Prop),
      (∀ a b, R (a.pk p) (b.pk p) ↔ R a b) → l.Pairwise R →
      (l.map (EtcdKv.unpfx p.length)).Pairwise R := by
    intro R hR hl'
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hl'
    intro a b ha hb hab
    rw [← hR, EtcdKv.pk_unpfx p a (hmem a ha), EtcdKv.pk_unpfx p b (hmem b hb)]
    exact hab
  have he : (o.pfx p).effSortOrder = o.effSortOrder := rfl
  refine ⟨l.map (EtcdKv.unpfx p.length), ?_, ?_, ?_, ?_, ?_⟩
  · have := hperm.map (EtcdKv.unpfx p.length)
    rwa [map_unpfx_pk] at this
  · intro h1
    rw [h0 (by rw [he]; exact h1), map_unpfx_pk]
  · intro h1
    exact hpw _ (fun a b => kvLeBy_pk p _ a b) (hasc (by rw [he]; exact h1))
  · intro h1
    exact hpw (fun a b => kvLeBy o.sortTarget b a) (fun a b => kvLeBy_pk p _ b a) (hdesc (by rw [he]; exact h1))
  · rw [heq]
    simp only [show (o.pfx p).base.countOnly = o.base.countOnly from rfl,
      show (o.pfx p).base.limit = o.base.limit from rfl, show (o.pfx p).keysOnly = o.keysOnly from rfl]
    have hT : (if 0 < sint.Z o.base.limit then List.take (sint.Z o.base.limit).toNat
          (l.map (EtcdKv.unpfx p.length)) else l.map (EtcdKv.unpfx p.length)) =
        (if 0 < sint.Z o.base.limit then List.take (sint.Z o.base.limit).toNat l else l).map
          (EtcdKv.unpfx p.length) := by
      split <;> simp [List.map_take]
    rw [hT]
    split
    · rfl
    · rw [List.map_map, List.map_map]
      congr 1; funext v
      exact (kvRec_unpfx o.keysOnly p.length v).symm

/-- A prefixed request's range holds no key outside the prefix. -/
theorem inRange_out (p : GoString) (hp : PfxGood p) (key e k : GoString) (hk : ¬ p <+: k) :
    EtcdGrove.inRange (p ++ key) (pfxEnd p e) k = false := by
  obtain ⟨hp0, hpe⟩ := hp
  have hR : prefixRangeEnd p ≠ [] := concurrency.prefixRangeEnd_ne_nil p
  have hin : ∀ x, p <+: x → ¬ go.GoStringLt x p ∧ go.GoStringLt x (prefixRangeEnd p) := by
    intro x hx
    have := (concurrency.inRange_prefix p x hp0).2 hx
    unfold EtcdGrove.inRange at this
    rw [if_neg hR, if_neg hpe] at this
    simpa using this
  have back : ∀ x, ¬ go.GoStringLt x p → go.GoStringLt x (prefixRangeEnd p) → p <+: x := by
    intro x h1 h2
    apply (concurrency.inRange_prefix p x hp0).1
    unfold EtcdGrove.inRange
    rw [if_neg hR, if_neg hpe]
    simp [h1, h2]
  have hpk := hin (p ++ key) (List.prefix_append _ _)
  have hle : go.GoStringLe p (p ++ key) := (go.goStringLe_iff_not_lt _ _).2 hpk.1
  have notlt : ∀ x, ¬ go.GoStringLt x (p ++ key) → ¬ go.GoStringLt x p :=
    fun x h hlt => h (go.goStringLt_of_lt_of_le hlt hle)
  unfold pfxEnd
  by_cases he : e = []
  · rw [if_pos he]
    unfold EtcdGrove.inRange
    simp only [↓reduceIte, decide_eq_false_iff_not]
    intro h
    subst h
    exact hk (List.prefix_append _ _)
  by_cases he0 : e = [W8 0]
  · rw [if_neg he, if_pos he0]
    unfold EtcdGrove.inRange
    rw [Bool.eq_false_iff]
    intro h
    rw [if_neg hR, if_neg hpe] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    exact hk (back k (notlt k h.1) h.2)
  · rw [if_neg he, if_neg he0]
    have hne : p ++ e ≠ [] := by simp [hp0]
    have hne0 : p ++ e ≠ [W8 0] := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      have : 0 < p.length := List.length_pos_iff.2 hp0
      have : 0 < e.length := List.length_pos_iff.2 he
      omega
    have hpe' := hin (p ++ e) (List.prefix_append _ _)
    unfold EtcdGrove.inRange
    rw [Bool.eq_false_iff]
    intro h
    rw [if_neg hne, if_neg hne0] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    exact hk (back k (notlt k h.1) (go.goStringLt_trans h.2 hpe'.2))

/-- A put's previous key-value under the prefix, stripped, is of the put's key. -/
theorem putPrev_unpfx (p k : GoString) (prev : Option EtcdKv) (h : ∀ kv ∈ prev, kv.key = p ++ k) :
    ∀ kv ∈ prev.map (EtcdKv.unpfx p.length), kv.key = k := by
  cases prev with
  | none => intro kv hkv; simp at hkv
  | some v =>
    intro kv hkv
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hkv
    subst hkv
    simp only [EtcdKv.unpfx, h v (by simp), List.drop_left]

/-- A prefixed delete's previous key-values, stripped, lie in the delete's range. -/
theorem delPrevs_unpfx (p : GoString) (hp : PfxGood p) (o : OpFull) (prevs : List EtcdKv)
    (h : ∀ kv ∈ prevs, EtcdGrove.inRange (o.pfx p).key (o.pfx p).base.rangeEnd kv.key = true) :
    ∀ kv ∈ prevs.map (EtcdKv.unpfx p.length), EtcdGrove.inRange o.key o.base.rangeEnd kv.key = true := by
  intro kv hkv
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hkv
  have hin := h v hv
  simp only [OpFull.pfx] at hin
  have hpk : p <+: v.key := by
    by_cases hk : p <+: v.key
    · exact hk
    · rw [inRange_out p hp _ _ _ hk] at hin
      cases hin
  obtain ⟨k', hk'⟩ := hpk
  rw [← hk', inRange_pfx p hp] at hin
  simp only [EtcdKv.unpfx, ← hk', List.drop_left]
  exact hin

mutual
theorem opRespRel_unpfx (p : GoString) (hp : PfxGood p) :
    ∀ (op : TxnOp) (res : TxnOpResult) (m : OpRespM),
      opRespRel false (op.pfx p) (res.pk p) m → opRespRel false op res (m.unpfx p.length)
  | .get o, res, m, h => by
    cases res <;> cases m <;>
      first | (simp [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h; done) | skip
    rename_i sel n rv kvs more count
    simp only [TxnOp.pfx, TxnOpResult.pk, opRespRel, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hc, ⟨kvs', hk, hkv⟩, hm⟩ := h
    simp only [OpRespM.unpfx, opRespRel, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hc, ⟨kvs'.map (EtcdKv.unpfx p.length), rangeKvsOk_pfx p o sel kvs' hk, ?_⟩, ?_⟩
    · rw [hkv, List.map_map, List.map_map]
      congr 1; funext v
      exact (leaseZ_unpfx _ _ v).symm
    · intro hl
      rw [hm hl]
      simp only [txn.srvMore, OpFull.pfx, List.length_map]
  | .put k _ _, res, m, h => by
    cases res <;> cases m <;>
      first | (simp [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h; done) | skip
    simp only [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h
    simp only [OpRespM.unpfx, opRespRel]
    exact putPrev_unpfx p k _ h
  | .putKeep k _, res, m, h => by
    cases res <;> cases m <;>
      first | (simp [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h; done) | skip
    simp only [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h
    simp only [OpRespM.unpfx, opRespRel]
    exact putPrev_unpfx p k _ h
  | .putIgnVal k _, res, m, h => by
    cases res <;> cases m <;>
      first | (simp [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h; done) | skip
    simp only [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h
    simp only [OpRespM.unpfx, opRespRel]
    exact putPrev_unpfx p k _ h
  | .delete o, res, m, h => by
    cases res <;> cases m <;>
      first | (simp [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h; done) | skip
    simp only [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h
    simp only [OpRespM.unpfx, opRespRel]
    exact ⟨h.1, delPrevs_unpfx p hp o _ h.2⟩
  | .txn cs ts es, res, m, h => by
    cases res <;> cases m <;>
      first | (simp [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h; done) | skip
    rename_i ok rs rv ok' ms
    simp only [TxnOp.pfx, TxnOpResult.pk, opRespRel] at h
    obtain ⟨hok, hr⟩ := h
    simp only [OpRespM.unpfx, opRespRel]
    refine ⟨hok, ?_⟩
    cases ok
    · exact opRespsRel_unpfx p hp es rs ms hr
    · exact opRespsRel_unpfx p hp ts rs ms hr
theorem opRespsRel_unpfx (p : GoString) (hp : PfxGood p) :
    ∀ (ops : List TxnOp) (rs : List TxnOpResult) (ms : List OpRespM),
      opRespsRel false (TxnOp.pfxL p ops) (TxnOpResult.pkL p rs) ms →
        opRespsRel false ops rs (OpRespM.unpfxL p.length ms)
  | [], [], [], _ => trivial
  | op :: ops, r :: rs, m :: ms, h => by
    simp only [TxnOp.pfxL, TxnOpResult.pkL, opRespsRel] at h
    simp only [OpRespM.unpfxL, opRespsRel]
    exact ⟨opRespRel_unpfx p hp op r m h.1, opRespsRel_unpfx p hp ops rs ms h.2⟩
  | [], [], _ :: _, h => by simp [TxnOp.pfxL, TxnOpResult.pkL, opRespsRel] at h
  | [], _ :: _, _, h => by simp [TxnOp.pfxL, TxnOpResult.pkL, opRespsRel] at h
  | _ :: _, [], _, h => by simp [TxnOp.pfxL, TxnOpResult.pkL, opRespsRel] at h
  | _ :: _, _ :: _, [], h => by simp [TxnOp.pfxL, TxnOpResult.pkL, opRespsRel] at h
end

/-! ## A put's refusal at the apply -/

mutual
theorem pathIgnOk_pfx (p : GoString) (hp : PfxGood p) (s0 : List EtcdKv) :
    ∀ op : TxnOp, txn.PathIgnOk (s0.map (EtcdKv.pk p)) (op.pfx p) ↔ txn.PathIgnOk s0 op
  | .putKeep k _ => by simp only [TxnOp.pfx, txn.PathIgnOk, findKey_pk, Option.isSome_map]
  | .putIgnVal k _ => by simp only [TxnOp.pfx, txn.PathIgnOk, findKey_pk, Option.isSome_map]
  | .get _ => Iff.rfl
  | .put _ _ _ => Iff.rfl
  | .delete _ => Iff.rfl
  | .txn cs ts es => by
    simp only [TxnOp.pfx, txn.PathIgnOk]
    rw [cmpsAll_pfx p hp s0 cs]
    cases cs.all (cmpHolds s0)
    · exact pathsIgnOk_pfx p hp s0 es
    · exact pathsIgnOk_pfx p hp s0 ts
theorem pathsIgnOk_pfx (p : GoString) (hp : PfxGood p) (s0 : List EtcdKv) :
    ∀ ops : List TxnOp, txn.PathsIgnOk (s0.map (EtcdKv.pk p)) (TxnOp.pfxL p ops) ↔ txn.PathsIgnOk s0 ops
  | [] => Iff.rfl
  | op :: ops => by
    simp only [TxnOp.pfxL, txn.PathsIgnOk]
    rw [pathIgnOk_pfx p hp s0 op, pathsIgnOk_pfx p hp s0 ops]
end

theorem txnRefusedAt_pfx {p : GoString} (hp : PfxGood p) {σ σv : KVState} (h : ViewOf p σ σv) (t : TxnModel) :
    txnRefusedAt (t.pfx p) σ ↔ txnRefusedAt t σv := by
  unfold txnRefusedAt
  rw [txnReadonly_pfx, h.1, txnOk_pfx p hp, branch_pfx, pathsIgnOk_pfx p hp]

/-! ## The reply at the view -/

/-- **A prefixed transaction's reply at a store under the prefix, its keys stripped, is the transaction's
at the view** (`txnOkAtW`), when the handler refuses the prefixed transaction exactly when it refuses the
transaction (`hr`). -/
theorem txnOkAtW_view {p : GoString} (hp : PfxGood p) {σ σv : KVState} (h : ViewOf p σ σv) (t : TxnModel)
    (hr : txnRefusal (t.pfx p) = txnRefusal t) (ok : Bool) (ms : List OpRespM) (rv : w64)
    (hok : txnOkAtW (t.pfx p) σ ok ms rv) :
    txnOkAtW t σv ok (OpRespM.unpfxL p.length ms) rv := by
  obtain ⟨hv, hrel, hrv, hnr, hnone⟩ := hok
  have hrev : σ.rev = σv.rev := h.2.1
  have hrun := srvRunTxn_pfx p hp (W64 ((σv.rev + 1 : Nat) : Int)) σv.kvs t
  rw [h.1, hrev, hrun] at hv hrel hrv
  simp only at hv hrel hrv
  refine ⟨hv, ?_, ?_, fun hc => hnr ((txnRefusedAt_pfx hp h t).2 hc), hr ▸ hnone⟩
  · rw [branch_pfx] at hrel
    exact opRespsRel_unpfx p hp _ _ _ hrel
  · rw [hrv, txnReadonly_pfx]
    split
    · rfl
    · rw [(viewOf_commit h _).2.1]

end pure

end etcd_dist
end EtcdGrove
end Perennial
