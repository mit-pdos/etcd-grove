/- Lean-first (no Rocq counterpart).

# The handler's check of a prefixed transaction (etcd-grove#100, 2026-12-19)

etcd's handler check of a transaction (`txnRefusal`: `checkTxnRequest`, then `checkIntervals` of both
branches) refuses the transaction the namespace wrapper sends (`TxnModel.pfx p`) exactly as it refuses the
caller's, with the same error, when every key of the caller's is not empty (`TxnModel.keysNe`, which the
wrapper's own `ErrEmptyKey` check and the workload's keys give): the single-request checks read the
options, not the key's bytes; `checkIntervals`' items are the caller's under the prefix (`inRange_pfx`), and
its pairwise rule (`IvSeq.lean`'s `ivFinish_iff`) holds of the prefixed items exactly when of the caller's.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IvRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open etcd_txnlin client v3rpc

section pure
variable [GooseExts]

/-! ## The checks' requests under a prefix -/

mutual
/-- **A checked request under the prefix `p`** (what `txnReqOp` makes of a prefixed operation). -/
def rqPfx (p : GoString) : ReqOp → ReqOp
  | .range o => .range (o.pfx p)
  | .put o => .put { o with key := p ++ o.key }
  | .delete o => .delete (o.pfx p)
  | .txn cs ts es => .txn (cs.map (CmpModel.pfx p)) (rqPfxL p ts) (rqPfxL p es)
  | .empty => .empty
/-- `rqPfx` of each request. -/
def rqPfxL (p : GoString) : List ReqOp → List ReqOp
  | [] => []
  | u :: us => rqPfx p u :: rqPfxL p us
end

theorem rqPfxL_length (p : GoString) : ∀ us : List ReqOp, (rqPfxL p us).length = us.length
  | [] => rfl
  | _ :: us => by simp only [rqPfxL, List.length_cons, rqPfxL_length p us]

mutual
/-- Every key of the checked request is not empty. -/
def rqKeysNe : ReqOp → Prop
  | .range o => o.key ≠ []
  | .put o => o.key ≠ []
  | .delete o => o.key ≠ []
  | .txn cs ts es => (∀ c ∈ cs, c.key ≠ []) ∧ rqKeysNeL ts ∧ rqKeysNeL es
  | .empty => True
/-- `rqKeysNe` of each request. -/
def rqKeysNeL : List ReqOp → Prop
  | [] => True
  | u :: us => rqKeysNe u ∧ rqKeysNeL us
end

mutual
theorem txnReqOp_pfx (p : GoString) : ∀ op : TxnOp, txnReqOp (op.pfx p) = rqPfx p (txnReqOp op)
  | .get _ => by simp only [TxnOp.pfx, txnReqOp, rqPfx]
  | .delete _ => by simp only [TxnOp.pfx, txnReqOp, rqPfx]
  | .put _ _ _ => by simp [TxnOp.pfx, txnReqOp, rqPfx, putOfOp, txn.putOpOf]
  | .putKeep _ _ => by simp [TxnOp.pfx, txnReqOp, rqPfx, putOfOp, txn.putOpOf]
  | .putIgnVal _ l => by cases l <;> simp [TxnOp.pfx, txnReqOp, rqPfx, putOfOp, txn.putOpOf]
  | .txn cs ts es => by
    simp only [TxnOp.pfx, txnReqOp, rqPfx]
    rw [txnReqOps_pfx p ts, txnReqOps_pfx p es]
theorem txnReqOps_pfx (p : GoString) :
    ∀ ops : List TxnOp, txnReqOps (TxnOp.pfxL p ops) = rqPfxL p (txnReqOps ops)
  | [] => rfl
  | op :: ops => by simp only [TxnOp.pfxL, txnReqOps, rqPfxL, txnReqOp_pfx p op, txnReqOps_pfx p ops]
end

mutual
theorem rqKeysNe_of : ∀ op : TxnOp, op.keysNe → rqKeysNe (txnReqOp op)
  | .get _, h => by simpa [TxnOp.keysNe, txnReqOp, rqKeysNe] using h
  | .delete _, h => by simpa [TxnOp.keysNe, txnReqOp, rqKeysNe] using h
  | .put _ _ _, h => by simpa [TxnOp.keysNe, txnReqOp, rqKeysNe, putOfOp, txn.putOpOf] using h
  | .putKeep _ _, h => by simpa [TxnOp.keysNe, txnReqOp, rqKeysNe, putOfOp, txn.putOpOf] using h
  | .putIgnVal _ l, h => by
    cases l <;> simpa [TxnOp.keysNe, txnReqOp, rqKeysNe, putOfOp, txn.putOpOf] using h
  | .txn cs ts es, h => by
    simp only [TxnOp.keysNe] at h
    simp only [txnReqOp, rqKeysNe]
    exact ⟨h.1, rqKeysNeL_of ts h.2.1, rqKeysNeL_of es h.2.2⟩
theorem rqKeysNeL_of : ∀ ops : List TxnOp, TxnOp.keysNeL ops → rqKeysNeL (txnReqOps ops)
  | [], _ => trivial
  | op :: ops, h => by
    simp only [TxnOp.keysNeL] at h
    simp only [txnReqOps, rqKeysNeL]
    exact ⟨rqKeysNe_of op h.1, rqKeysNeL_of ops h.2⟩
end

mutual
theorem rqKeysNe_pfx (p : GoString) : ∀ u : ReqOp, rqKeysNe u → rqKeysNe (rqPfx p u)
  | .range _, h => by simp only [rqKeysNe, rqPfx, OpFull.pfx] at h ⊢; simp [h]
  | .put _, h => by simp only [rqKeysNe, rqPfx] at h ⊢; simp [h]
  | .delete _, h => by simp only [rqKeysNe, rqPfx, OpFull.pfx] at h ⊢; simp [h]
  | .txn cs ts es, h => by
    simp only [rqKeysNe, rqPfx] at h ⊢
    refine ⟨fun c hc => ?_, rqKeysNeL_pfx p ts h.2.1, rqKeysNeL_pfx p es h.2.2⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    simp [CmpModel.pfx, h.1 c' hc']
  | .empty, _ => trivial
theorem rqKeysNeL_pfx (p : GoString) : ∀ us : List ReqOp, rqKeysNeL us → rqKeysNeL (rqPfxL p us)
  | [], _ => trivial
  | u :: us, h => by
    simp only [rqKeysNeL, rqPfxL] at h ⊢
    exact ⟨rqKeysNe_pfx p u h.1, rqKeysNeL_pfx p us h.2⟩
end

/-! ## `checkTxnRequest` -/

mutual
theorem opCheck_pfx (p : GoString) : ∀ (n : Int) (u : ReqOp), rqKeysNe u → opCheck n (rqPfx p u) = opCheck n u
  | _, .range o, h => by
    simp only [rqKeysNe] at h
    simp [rqPfx, opCheck, rangeCheck, OpFull.pfx, h]
  | _, .put o, h => by
    simp only [rqKeysNe] at h
    simp [rqPfx, opCheck, putCheck, h]
  | _, .delete o, h => by
    simp only [rqKeysNe] at h
    simp [rqPfx, opCheck, deleteCheck, OpFull.pfx, h]
  | n, .txn cs ts es, h => by
    simp only [rqKeysNe] at h
    obtain ⟨hc, ht, he⟩ := h
    have hw : txnWidth (cs.map (CmpModel.pfx p)) (rqPfxL p ts) (rqPfxL p es) = txnWidth cs ts es := by
      simp [txnWidth, rqPfxL_length]
    have ha : (cs.map (CmpModel.pfx p)).any (fun c => decide (c.key = [])) = false := by
      rw [List.any_eq_false]
      intro c hcm
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hcm
      simp [CmpModel.pfx, hc c' hc']
    have ha' : cs.any (fun c => decide (c.key = [])) = false := by
      rw [List.any_eq_false]
      intro c hcm
      simp [hc c hcm]
    simp only [rqPfx, opCheck, hw, ha, ha', opsCheck_pfx p _ ts ht, opsCheck_pfx p _ es he]
  | _, .empty, _ => rfl
theorem opsCheck_pfx (p : GoString) :
    ∀ (n : Int) (us : List ReqOp), rqKeysNeL us → opsCheck n (rqPfxL p us) = opsCheck n us
  | _, [], _ => rfl
  | n, u :: us, h => by
    simp only [rqKeysNeL] at h
    simp only [rqPfxL, opsCheck, opCheck_pfx p n u h.1, opsCheck_pfx p n us h.2]
end

/-! ## `checkIntervals`: items under the prefix -/

/-- **An item under the prefix `p`**: what it puts and deletes, at the keys under `p`, stripped. -/
def ipf (p : GoString) (a : It) : It :=
  (fun k => p.isPrefixOf k && a.1 (k.drop p.length), fun k => p.isPrefixOf k && a.2 (k.drop p.length))

theorem isPrefixOf_append (p j : GoString) : p.isPrefixOf (p ++ j) = true :=
  List.isPrefixOf_iff_prefix.2 (List.prefix_append p j)

theorem isPrefixOf_false {p k : GoString} (h : ¬ p <+: k) : p.isPrefixOf k = false :=
  Bool.eq_false_iff.2 (fun h' => h (List.isPrefixOf_iff_prefix.1 h'))

theorem compat_ipf (p : GoString) (a b : It) :
    compat (ipf p (norm a)) (ipf p (norm b)) ↔ compat (norm a) (norm b) := by
  constructor
  · intro h k hk
    have := h (p ++ k) (by simp [hk])
    simpa [ipf, isPrefixOf_append, List.drop_left] using this
  · intro h k _
    by_cases hpk : p <+: k
    · obtain ⟨j, rfl⟩ := hpk
      by_cases hj : j = []
      · subst hj
        simp [ipf, norm]
      · have := h j hj
        simpa [ipf, isPrefixOf_append, List.drop_left] using this
    · simp [ipf, isPrefixOf_false hpk]

theorem pairwise_ipf (p : GoString) (L : List It) :
    (L.map (fun a => ipf p (norm a))).Pairwise compat ↔ L.Pairwise compat := by
  rw [List.pairwise_map, ← pairwise_norm, List.pairwise_map]
  constructor <;> intro h
  · exact h.imp (fun hab => (compat_ipf p _ _).1 hab)
  · exact h.imp (fun hab => (compat_ipf p _ _).2 hab)

/-- Two items together. -/
def itOr (a b : It) : It := (fun k => a.1 k || b.1 k, fun k => a.2 k || b.2 k)

/-- The items of a list together. -/
def itAny (L : List It) : It := (fun k => L.any (fun a => a.1 k), fun k => L.any (fun a => a.2 k))

/-- A `checkIntervals` result as an item: its puts, its deletes. -/
def resIt (P : List GoString) (D : List adt.IvlS) : It := (fun k => decide (k ∈ P), fun k => hits D k)

theorem nIt_eq (r : NestRes) :
    nIt r = itOr (resIt r.putsThen r.delsThen) (resIt r.putsElse r.delsElse) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · simp [nIt, itOr, resIt]
  · simp [nIt, itOr, resIt, hits_append]

theorem norm_itOr (a b : It) : norm (itOr a b) = itOr (norm a) (norm b) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp [norm, itOr, Bool.and_or_distrib_left]

theorem ipf_itOr (p : GoString) (a b : It) : ipf p (itOr a b) = itOr (ipf p a) (ipf p b) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp [ipf, itOr, Bool.and_or_distrib_left]

theorem and_any {α : Type} (d : Bool) (L : List α) (f : α → Bool) :
    (d && L.any f) = L.any (fun a => d && f a) := by
  cases d <;> simp

theorem norm_itAny (L : List It) : norm (itAny L) = itAny (L.map norm) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [norm, itAny, List.any_map, Function.comp_def, and_any]

theorem ipf_itAny (p : GoString) (L : List It) : ipf p (itAny L) = itAny (L.map (ipf p)) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [ipf, itAny, List.any_map, Function.comp_def, and_any]

/-! ### Ranges and intervals -/

theorem hits_eq (o : OpFull) (k : GoString) (hk : k ≠ []) (hkey : o.key ≠ []) :
    hits [delIvl o] k = EtcdGrove.inRange o.key o.base.rangeEnd k := by
  cases h : EtcdGrove.inRange o.key o.base.rangeEnd k
  · cases h' : hits [delIvl o] k
    · rfl
    · have := inRange_of_hits o k h'
      rw [h] at this; cases this
  · exact hits_of_inRange o k hk hkey h

theorem inRange_nil_right (key e : GoString) (hk : key ≠ []) : EtcdGrove.inRange key e [] = false := by
  have hlt : go.GoStringLt [] key := go.goStringLt_nil_of_ne hk
  unfold EtcdGrove.inRange
  split
  · simp only [decide_eq_false_iff_not]
    exact fun h => hk h.symm
  · split <;> simp [hlt]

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

/-- **A prefixed delete's item is the delete's under the prefix.** -/
theorem dIt_pfx (p : GoString) (hp : PfxGood p) (o : OpFull) (hk : o.key ≠ []) :
    norm (dIt (delIvl (o.pfx p))) = ipf p (norm (dIt (delIvl o))) := by
  have hkey' : (o.pfx p).key ≠ [] := by simp [OpFull.pfx, hk]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · simp [norm, dIt, ipf]
  · simp only [norm, dIt, ipf]
    by_cases hpk : p <+: k
    · obtain ⟨j, rfl⟩ := hpk
      rw [isPrefixOf_append, List.drop_left]
      have hpj : p ++ j ≠ [] := by simp [hp.1]
      rw [hits_eq (o.pfx p) _ hpj hkey']
      simp only [OpFull.pfx]
      rw [inRange_pfx p hp]
      by_cases hj : j = []
      · subst hj
        simp [inRange_nil_right _ _ hk]
      · rw [hits_eq o j hj hk]
        simp [hj, hp.1]
    · rw [isPrefixOf_false hpk]
      by_cases hk0 : k = []
      · simp [hk0]
      · rw [hits_eq (o.pfx p) _ hk0 hkey']
        simp only [OpFull.pfx]
        rw [inRange_out p hp _ _ _ hpk]
        simp

/-- **A prefixed put's item is the put's under the prefix.** -/
theorem pIt_pfx (p : GoString) (k : GoString) (hk : k ≠ []) :
    norm (pIt (p ++ k)) = ipf p (norm (pIt k)) := by
  refine Prod.ext (funext fun k' => ?_) (funext fun k' => ?_)
  · simp only [norm, pIt, ipf]
    by_cases hpk : p <+: k'
    · obtain ⟨j, rfl⟩ := hpk
      rw [isPrefixOf_append, List.drop_left]
      by_cases hj : j = k
      · subst hj
        simp [hk]
      · have : p ++ j ≠ p ++ k := fun h => hj (List.append_cancel_left h)
        simp [hj, this]
    · have h2 : k' ≠ p ++ k := fun h => hpk (h ▸ List.prefix_append p k)
      simp [isPrefixOf_false hpk, h2]
  · simp [norm, pIt, ipf]

theorem norm_ipf (p : GoString) (hp0 : p ≠ []) (a : It) : norm (ipf p a) = ipf p a := by
  have h0 : p.isPrefixOf [] = false := by cases p with | nil => exact absurd rfl hp0 | cons _ _ => rfl
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    (by_cases hk : k = [] <;> simp [norm, ipf, hk, h0])

/-! ### A level's deletes and puts -/

theorem levelPuts_pfx (p : GoString) : ∀ us : List ReqOp,
    levelPuts (rqPfxL p us) = (levelPuts us).map (p ++ ·)
  | [] => rfl
  | u :: us => by
    cases u <;> simp [rqPfxL, rqPfx, levelPuts, levelPuts_pfx p us]

theorem levelPuts_ne : ∀ us : List ReqOp, rqKeysNeL us → ∀ k ∈ levelPuts us, k ≠ []
  | [], _ => by simp [levelPuts]
  | u :: us, h => by
    simp only [rqKeysNeL] at h
    cases u <;> simp only [levelPuts] <;> try exact levelPuts_ne us h.2
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · simpa [rqKeysNe] using h.1
    · exact levelPuts_ne us h.2 k hk

theorem levelDels_prov : ∀ us : List ReqOp, rqKeysNeL us →
    ∀ d ∈ levelDels us, ∃ o : OpFull, o.key ≠ [] ∧ d = delIvl o
  | [], _ => by simp [levelDels]
  | u :: us, h => by
    simp only [rqKeysNeL] at h
    cases u <;> simp only [levelDels] <;> try exact levelDels_prov us h.2
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, by simpa [rqKeysNe] using h.1, rfl⟩
    · exact levelDels_prov us h.2 d hd

theorem levelDels_items (p : GoString) (hp : PfxGood p) : ∀ us : List ReqOp, rqKeysNeL us →
    ((levelDels (rqPfxL p us)).map dIt).map norm = ((levelDels us).map dIt).map (fun a => ipf p (norm a))
  | [], _ => rfl
  | u :: us, h => by
    simp only [rqKeysNeL] at h
    have ih := levelDels_items p hp us h.2
    cases u <;> simp only [rqPfxL, rqPfx, levelDels] <;> try exact ih
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    exact dIt_pfx p hp _ (by simpa [rqKeysNe] using h.1)

theorem levelPuts_items (p : GoString) (us : List ReqOp) (hk : rqKeysNeL us) :
    ((levelPuts (rqPfxL p us)).map pIt).map norm = ((levelPuts us).map pIt).map (fun a => ipf p (norm a)) := by
  rw [levelPuts_pfx]
  simp only [List.map_map]
  apply List.map_congr_left
  intro k hkm
  simp only [Function.comp_apply]
  exact pIt_pfx p k (levelPuts_ne us hk k hkm)

/-! ### The induction -/

/-- `ivNest` of a nested transaction followed by more operations. -/
def nestCons : Option (List GoString × List adt.IvlS) → Option (List GoString × List adt.IvlS) →
    Option (List NestRes) → Option (List NestRes)
  | some (pT, dT), some (pE, dE), some r => some (⟨pT, dT, pE, dE⟩ :: r)
  | _, _, _ => none

theorem ivNest_txn (cs : List CmpModel) (ts es rest : List ReqOp) :
    ivNest (.txn cs ts es :: rest) = nestCons (ivCheck ts) (ivCheck es) (ivNest rest) := by
  simp only [ivNest]
  change _ = nestCons ((ivNest ts).bind (ivFinish ts)) ((ivNest es).bind (ivFinish es)) (ivNest rest)
  rcases (ivNest ts).bind (ivFinish ts) with _ | ⟨pT, dT⟩ <;>
    rcases (ivNest es).bind (ivFinish es) with _ | ⟨pE, dE⟩ <;>
    rcases ivNest rest with _ | r <;> rfl

theorem nestCons_isSome (a b : Option (List GoString × List adt.IvlS)) (c : Option (List NestRes)) :
    (nestCons a b c).isSome = (a.isSome && b.isSome && c.isSome) := by
  rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩ <;> rcases c with _ | _ <;> rfl

theorem nestCons_some {a b : Option (List GoString × List adt.IvlS)} {c : Option (List NestRes)}
    {N : List NestRes} (h : nestCons a b c = some N) :
    ∃ pT dT pE dE r, a = some (pT, dT) ∧ b = some (pE, dE) ∧ c = some r ∧ N = ⟨pT, dT, pE, dE⟩ :: r := by
  rcases a with _ | ⟨pT, dT⟩ <;> rcases b with _ | ⟨pE, dE⟩ <;> rcases c with _ | r <;>
    simp only [nestCons, reduceCtorEq, Option.some.injEq] at h
  exact ⟨pT, dT, pE, dE, r, rfl, rfl, rfl, h.symm⟩

/-- What the nested transactions' results satisfy. -/
def ProvA (us : List ReqOp) : Prop :=
  ∀ N, ivNest us = some N → ∀ r ∈ N,
    NestOk r ∧ ∀ d ∈ r.delsThen ++ r.delsElse, ∃ o : OpFull, o.key ≠ [] ∧ d = delIvl o

/-- What a `checkIntervals` result satisfies. -/
def ProvB (us : List ReqOp) : Prop :=
  ∀ P D, ivCheck us = some (P, D) → (∀ k ∈ P, k ≠ []) ∧ ∀ d ∈ D, ∃ o : OpFull, o.key ≠ [] ∧ d = delIvl o

theorem provB_of_A (us : List ReqOp) (hk : rqKeysNeL us) (hA : ProvA us) : ProvB us := by
  intro P D h
  have e : ivCheck us = (ivNest us).bind (ivFinish us) := rfl
  rw [e] at h
  cases hN : ivNest us with
  | none => rw [hN] at h; cases h
  | some N =>
    rw [hN, Option.bind_some] at h
    have hn : ∀ r ∈ N, NestOk r := fun r hr => (hA N hN r hr).1
    obtain ⟨r1, -, r3⟩ := ivFinish_res us N hn P D h
    refine ⟨fun k hkP => ?_, fun d hd => ?_⟩
    · rcases (r1 k).1 hkP with h1 | h1
      · obtain ⟨r, hr, hk'⟩ := List.any_eq_true.1 h1
        exact (hn r hr).2.2 k (by simpa [nIt] using hk')
      · exact levelPuts_ne us hk k h1
    · rcases r3 d hd with h1 | ⟨r, hr, h1⟩
      · exact levelDels_prov us hk d h1
      · exact (hA N hN r hr).2 d (by rcases h1 with h1 | h1 <;> simp [h1])

theorem provA : ∀ us : List ReqOp, rqKeysNeL us → ProvA us
  | [], _ => by
    intro N hN r hr
    simp only [ivNest, Option.some.injEq] at hN
    subst hN; cases hr
  | .range _ :: rest, h => by
    have := provA rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold ProvA at this ⊢; simpa only [ivNest] using this
  | .put _ :: rest, h => by
    have := provA rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold ProvA at this ⊢; simpa only [ivNest] using this
  | .delete _ :: rest, h => by
    have := provA rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold ProvA at this ⊢; simpa only [ivNest] using this
  | .empty :: rest, h => by
    have := provA rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold ProvA at this ⊢; simpa only [ivNest] using this
  | .txn cs ts es :: rest, h => by
    simp only [rqKeysNeL, rqKeysNe] at h
    obtain ⟨⟨-, ht, he⟩, hr⟩ := h
    have BT := provB_of_A ts ht (provA ts ht)
    have BE := provB_of_A es he (provA es he)
    have AR := provA rest hr
    intro N hN r0 hr0
    rw [ivNest_txn] at hN
    obtain ⟨pT, dT, pE, dE, r, hT, hE, hR, rfl⟩ := nestCons_some hN
    rcases List.mem_cons.1 hr0 with rfl | hr0
    · obtain ⟨t1, t2⟩ := BT pT dT hT
      obtain ⟨e1, e2⟩ := BE pE dE hE
      refine ⟨⟨selOk_of _ t2, selOk_of _ e2, fun k hk => ?_⟩, fun d hd => ?_⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact t1 k hk
        · exact e1 k hk
      · rcases List.mem_append.1 hd with hd | hd
        · exact t2 d hd
        · exact e2 d hd
    · exact AR r hR r0 hr0

/-- The relation of the nested transactions' results, plain and prefixed. -/
def RelA (p : GoString) (us : List ReqOp) : Prop :=
  (ivNest (rqPfxL p us)).isSome = (ivNest us).isSome ∧
    ∀ N N', ivNest us = some N → ivNest (rqPfxL p us) = some N' →
      N'.map (fun r => norm (nIt r)) = N.map (fun r => ipf p (norm (nIt r)))

/-- The relation of the `checkIntervals` results, plain and prefixed. -/
def RelB (p : GoString) (us : List ReqOp) : Prop :=
  (ivCheck (rqPfxL p us)).isSome = (ivCheck us).isSome ∧
    ∀ P D P' D', ivCheck us = some (P, D) → ivCheck (rqPfxL p us) = some (P', D') →
      norm (resIt P' D') = ipf p (norm (resIt P D))

/-- A level's items (`ivFinish_iff`'s). -/
abbrev itemsOf (us : List ReqOp) (N : List NestRes) : List It :=
  (levelDels us).map dIt ++ N.map nIt ++ (levelPuts us).map pIt

theorem resIt_of_finish (us : List ReqOp) (N : List NestRes) (hn : ∀ r ∈ N, NestOk r)
    (P : List GoString) (D : List adt.IvlS) (h : ivFinish us N = some (P, D)) :
    resIt P D = itAny (itemsOf us N) := by
  obtain ⟨r1, r2, -⟩ := ivFinish_res us N hn P D h
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [Bool.eq_iff_iff]
    simp [resIt, itAny, itemsOf, r1 k, nIt, dIt, pIt, List.any_eq_true]
  · simp only [resIt, itAny, itemsOf, List.any_append, List.any_map, Function.comp_def, dIt, pIt]
    rw [r2 k, any_hits1]
    simp

theorem relB_of_A (p : GoString) (hp : PfxGood p) (us : List ReqOp) (hk : rqKeysNeL us) (hA : RelA p us) :
    RelB p us := by
  unfold RelB
  have hk' := rqKeysNeL_pfx p us hk
  have PA := provA us hk
  have PA' := provA (rqPfxL p us) hk'
  obtain ⟨A1, A2⟩ := hA
  have e1 : ivCheck us = (ivNest us).bind (ivFinish us) := rfl
  have e2 : ivCheck (rqPfxL p us) = (ivNest (rqPfxL p us)).bind (ivFinish (rqPfxL p us)) := rfl
  cases hN : ivNest us with
  | none =>
    have hN' : ivNest (rqPfxL p us) = none := by
      rw [hN] at A1
      cases h : ivNest (rqPfxL p us)
      · rfl
      · rw [h] at A1; cases A1
    refine ⟨by rw [e1, e2, hN, hN']; rfl, fun P D P' D' h _ => by rw [e1, hN] at h; cases h⟩
  | some N =>
    obtain ⟨N', hN'⟩ : ∃ N', ivNest (rqPfxL p us) = some N' :=
      Option.isSome_iff_exists.1 (by rw [A1, hN]; rfl)
    have hmap := A2 N N' hN hN'
    have hn : ∀ r ∈ N, NestOk r := fun r hr => (PA N hN r hr).1
    have hn' : ∀ r ∈ N', NestOk r := fun r hr => (PA' N' hN' r hr).1
    have hL : (itemsOf (rqPfxL p us) N').map norm = (itemsOf us N).map (fun a => ipf p (norm a)) := by
      have hm : (N'.map nIt).map norm = (N.map nIt).map (fun a => ipf p (norm a)) := by
        rw [List.map_map, List.map_map]; exact hmap
      simp only [itemsOf, List.map_append]
      rw [levelDels_items p hp us hk, levelPuts_items p us hk, hm]
    have i1 : (ivFinish us N).isSome = true ↔ (itemsOf us N).Pairwise compat :=
      ivFinish_iff us N hn (levelPuts_ne us hk)
    have i2 : (ivFinish (rqPfxL p us) N').isSome = true ↔ (itemsOf (rqPfxL p us) N').Pairwise compat :=
      ivFinish_iff _ N' hn' (levelPuts_ne _ hk')
    rw [e1, e2, hN, hN', Option.bind_some, Option.bind_some]
    refine ⟨?_, fun P D P' D' h h' => ?_⟩
    · rw [Bool.eq_iff_iff, i1, i2, ← pairwise_norm, hL, pairwise_ipf]
    · rw [resIt_of_finish _ N' hn' P' D' h', resIt_of_finish us N hn P D h, norm_itAny, hL, norm_itAny,
        ipf_itAny, List.map_map]
      rfl

theorem relA (p : GoString) (hp : PfxGood p) : ∀ us : List ReqOp, rqKeysNeL us → RelA p us
  | [], _ => by
    refine ⟨rfl, fun N N' hN hN' => ?_⟩
    simp only [rqPfxL, ivNest, Option.some.injEq] at hN hN'
    subst hN hN'; rfl
  | .range _ :: rest, h => by
    have := relA p hp rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold RelA at this ⊢; simpa only [rqPfxL, rqPfx, ivNest] using this
  | .put _ :: rest, h => by
    have := relA p hp rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold RelA at this ⊢; simpa only [rqPfxL, rqPfx, ivNest] using this
  | .delete _ :: rest, h => by
    have := relA p hp rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold RelA at this ⊢; simpa only [rqPfxL, rqPfx, ivNest] using this
  | .empty :: rest, h => by
    have := relA p hp rest (by simp only [rqKeysNeL] at h; exact h.2)
    unfold RelA at this ⊢; simpa only [rqPfxL, rqPfx, ivNest] using this
  | .txn cs ts es :: rest, h => by
    simp only [rqKeysNeL, rqKeysNe] at h
    obtain ⟨⟨-, ht, he⟩, hr⟩ := h
    obtain ⟨BT1, BT2⟩ := relB_of_A p hp ts ht (relA p hp ts ht)
    obtain ⟨BE1, BE2⟩ := relB_of_A p hp es he (relA p hp es he)
    obtain ⟨AR1, AR2⟩ := relA p hp rest hr
    have e : rqPfxL p (.txn cs ts es :: rest) =
        .txn (cs.map (CmpModel.pfx p)) (rqPfxL p ts) (rqPfxL p es) :: rqPfxL p rest := rfl
    unfold RelA
    rw [e, ivNest_txn, ivNest_txn]
    refine ⟨by rw [nestCons_isSome, nestCons_isSome, BT1, BE1, AR1], fun N N' hN hN' => ?_⟩
    obtain ⟨pT, dT, pE, dE, r, hT, hE, hR, rfl⟩ := nestCons_some hN
    obtain ⟨pT', dT', pE', dE', r', hT', hE', hR', rfl⟩ := nestCons_some hN'
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, AR2 r r' hR hR'⟩
    simp only [nIt_eq, norm_itOr, ipf_itOr]
    rw [BT2 pT dT pT' dT' hT hT', BE2 pE dE pE' dE' hE hE']

/-- **The handler refuses a prefixed transaction as it refuses the transaction** (keys not empty). -/
theorem txnRefusal_pfx (p : GoString) (hp : PfxGood p) (t : TxnModel) (hk : t.keysNe) :
    txnRefusal (t.pfx p) = txnRefusal t := by
  obtain ⟨hc, ht, he⟩ := hk
  have kt := rqKeysNeL_of _ ht
  have ke := rqKeysNeL_of _ he
  have eT : (TxnOp.pfxL p t.thenOps).map txnReqOp = rqPfxL p (t.thenOps.map txnReqOp) := by
    rw [← txnReqOps_eq, ← txnReqOps_eq, txnReqOps_pfx]
  have eE : (TxnOp.pfxL p t.elseOps).map txnReqOp = rqPfxL p (t.elseOps.map txnReqOp) := by
    rw [← txnReqOps_eq, ← txnReqOps_eq, txnReqOps_pfx]
  rw [txnReqOps_eq] at kt ke
  have hchk : txnCheck etcdMaxTxnOps (t.cmps.map (CmpModel.pfx p)) (rqPfxL p (t.thenOps.map txnReqOp))
      (rqPfxL p (t.elseOps.map txnReqOp)) = txnCheck etcdMaxTxnOps t.cmps (t.thenOps.map txnReqOp)
        (t.elseOps.map txnReqOp) :=
    opCheck_pfx p _ (.txn t.cmps (t.thenOps.map txnReqOp) (t.elseOps.map txnReqOp)) ⟨hc, kt, ke⟩
  have hT := (relB_of_A p hp _ kt (relA p hp _ kt)).1
  have hE := (relB_of_A p hp _ ke (relA p hp _ ke)).1
  unfold txnRefusal txnAllCheck
  simp only [TxnModel.pfx]
  rw [eT, eE, hchk]
  cases txnCheck etcdMaxTxnOps t.cmps (t.thenOps.map txnReqOp) (t.elseOps.map txnReqOp) with
  | some e => rfl
  | none =>
    simp only
    revert hT hE
    cases ivCheck (rqPfxL p (t.thenOps.map txnReqOp)) <;> cases ivCheck (t.thenOps.map txnReqOp) <;>
      cases ivCheck (rqPfxL p (t.elseOps.map txnReqOp)) <;> cases ivCheck (t.elseOps.map txnReqOp) <;>
      simp

end pure

end etcd_dist
end EtcdGrove
end Perennial
