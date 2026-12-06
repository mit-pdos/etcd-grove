/-
Lean-first (no Rocq counterpart).

# txnwork: `checkIntervals` as a pairwise rule (kvscw, #84, 2026-12-06)

etcd's `checkIntervals` (the fork's, with the reverse loop: `v3rpc.ivFinish`) on one level of a
branch, given its nested transactions' results, passes exactly when the level's writes, as items
(`It`: the keys put, the keys deleted), are pairwise compatible (`compat`: no key put by one item is
put or deleted by another; keys not empty) in the order deletes, nested transactions, puts
(`ivFinish_iff`); its result's puts and deletes are the items' (`ivFinish_res`). The sequential
checks are `seqF`/`seqS` (`pairwise_iff`); the transaction's model (`branchOk`) is the same rule in
the operations' order (`IvRefine.lean`). Heap-free; a defs module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.CheckNodup

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open v3rpc

section pure
variable [GooseExts]

/-! ## Items and the pairwise rule -/

/-- A write item: the keys it puts, the keys it deletes. -/
abbrev It := (GoString → Bool) × (GoString → Bool)

/-- Two items write no common key: neither puts a key the other puts or deletes (empty keys aside). -/
def compat (a b : It) : Prop :=
  ∀ k : GoString, k ≠ [] → (a.1 k = true → b.1 k = false ∧ b.2 k = false) ∧
    (b.1 k = true → a.1 k = false ∧ a.2 k = false)

theorem compat_symm {a b : It} (h : compat a b) : compat b a := fun k hk => ⟨(h k hk).2, (h k hk).1⟩

/-- An item against the puts `pp` and deletes `dd` before it, both ways. -/
def accOk (pp dd : GoString → Bool) (a : It) : Prop :=
  ∀ k : GoString, k ≠ [] → (a.1 k = true → pp k = false ∧ dd k = false) ∧ (pp k = true → a.2 k = false)

/-- The forward check: each item's puts against the puts and deletes before it. -/
def seqF : (GoString → Bool) → (GoString → Bool) → List It → Prop
  | _, _, [] => True
  | pp, dd, a :: L => (∀ k : GoString, k ≠ [] → a.1 k = true → pp k = false ∧ dd k = false) ∧
      seqF (fun k => pp k || a.1 k) (fun k => dd k || a.2 k) L

/-- The backward check: each item's deletes against the puts before it. -/
def seqS : (GoString → Bool) → List It → Prop
  | _, [] => True
  | pp, a :: L => (∀ k : GoString, k ≠ [] → pp k = true → a.2 k = false) ∧
      seqS (fun k => pp k || a.1 k) L

theorem bool6 (p d a1 a2 b1 b2 : Bool) :
    ((b1 = true → (p || a1) = false ∧ (d || a2) = false) ∧ ((p || a1) = true → b2 = false)) ↔
      ((b1 = true → p = false ∧ d = false) ∧ (p = true → b2 = false)) ∧
        ((a1 = true → b1 = false ∧ b2 = false) ∧ (b1 = true → a1 = false ∧ a2 = false)) := by
  cases p <;> cases d <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem accOk_cons (pp dd : GoString → Bool) (a b : It) :
    accOk (fun k => pp k || a.1 k) (fun k => dd k || a.2 k) b ↔ accOk pp dd b ∧ compat a b := by
  unfold accOk compat
  constructor
  · intro h
    exact ⟨fun k hk => ((bool6 _ _ _ _ _ _).1 (h k hk)).1, fun k hk => ((bool6 _ _ _ _ _ _).1 (h k hk)).2⟩
  · rintro ⟨h1, h2⟩ k hk
    exact (bool6 _ _ _ _ _ _).2 ⟨h1 k hk, h2 k hk⟩

/-- **The two sequential checks are the pairwise rule** (and each item's check against what is
before the list). -/
theorem pairwise_iff : ∀ (L : List It) (pp dd : GoString → Bool),
    (seqF pp dd L ∧ seqS pp L) ↔ (L.Pairwise compat ∧ ∀ a ∈ L, accOk pp dd a)
  | [], pp, dd => by simp [seqF, seqS]
  | a :: L, pp, dd => by
    have ih := pairwise_iff L (fun k => pp k || a.1 k) (fun k => dd k || a.2 k)
    simp only [seqF, seqS, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨hf, hF⟩, hs, hS⟩
      obtain ⟨hP, hacc⟩ := ih.1 ⟨hF, hS⟩
      refine ⟨⟨fun b hb => ((accOk_cons pp dd a b).1 (hacc b hb)).2, hP⟩,
        fun k hk => ⟨hf k hk, hs k hk⟩, fun b hb => ((accOk_cons pp dd a b).1 (hacc b hb)).1⟩
    · rintro ⟨⟨hc, hP⟩, ha, hacc⟩
      have := ih.2 ⟨hP, fun b hb => (accOk_cons pp dd a b).2 ⟨hacc b hb, hc b hb⟩⟩
      exact ⟨⟨fun k hk => (ha k hk).1, this.1⟩, fun k hk => (ha k hk).2, this.2⟩

theorem seqOk_nil_iff (L : List It) :
    (seqF (fun _ => false) (fun _ => false) L ∧ seqS (fun _ => false) L) ↔ L.Pairwise compat := by
  rw [pairwise_iff]
  simp [accOk]

theorem seqF_congr : ∀ (L : List It) (pp pp' dd dd' : GoString → Bool), pp = pp' → dd = dd' →
    (seqF pp dd L ↔ seqF pp' dd' L) := by
  intro L pp pp' dd dd' h1 h2; subst h1; subst h2; rfl

theorem seqF_append : ∀ (L1 L2 : List It) (pp dd : GoString → Bool),
    seqF pp dd (L1 ++ L2) ↔ seqF pp dd L1 ∧
      seqF (fun k => pp k || L1.any (fun a => a.1 k)) (fun k => dd k || L1.any (fun a => a.2 k)) L2
  | [], L2, pp, dd => by simp [seqF]
  | a :: L1, L2, pp, dd => by
    simp only [List.cons_append, seqF]
    rw [seqF_append L1 L2]
    have e1 : (fun k => (pp k || a.1 k) || L1.any (fun a => a.1 k)) =
        (fun k => pp k || (a :: L1).any (fun a => a.1 k)) := by funext k; simp [Bool.or_assoc]
    have e2 : (fun k => (dd k || a.2 k) || L1.any (fun a => a.2 k)) =
        (fun k => dd k || (a :: L1).any (fun a => a.2 k)) := by funext k; simp [Bool.or_assoc]
    rw [e1, e2, and_assoc]

theorem seqS_append : ∀ (L1 L2 : List It) (pp : GoString → Bool),
    seqS pp (L1 ++ L2) ↔ seqS pp L1 ∧ seqS (fun k => pp k || L1.any (fun a => a.1 k)) L2
  | [], L2, pp => by simp [seqS]
  | a :: L1, L2, pp => by
    simp only [List.cons_append, seqS]
    rw [seqS_append L1 L2]
    have e1 : (fun k => (pp k || a.1 k) || L1.any (fun a => a.1 k)) =
        (fun k => pp k || (a :: L1).any (fun a => a.1 k)) := by funext k; simp [Bool.or_assoc]
    rw [e1, and_assoc]

/-! ## The server's items -/

/-- A level delete's item. -/
def dIt (d : adt.IvlS) : It := (fun _ => false, fun k => hits [d] k)

/-- A level put's item. -/
def pIt (k : GoString) : It := (fun k' => decide (k' = k), fun _ => false)

/-- A nested transaction's item: both branches' puts and deletes. -/
def nIt (r : NestRes) : It :=
  (fun k => decide (k ∈ r.putsThen ++ r.putsElse), fun k => hits (r.delsThen ++ r.delsElse) k)

theorem hits_append (a b : List adt.IvlS) (k : GoString) : hits (a ++ b) k = (hits a k || hits b k) := by
  simp [hits, List.any_append]

theorem hits_nil (k : GoString) : hits [] k = false := rfl

theorem hits_cons (d : adt.IvlS) (ds : List adt.IvlS) (k : GoString) :
    hits (d :: ds) k = (hits [d] k || hits ds k) := by
  simp [hits]

/-- The deletes' items add no put and delete their intervals. -/
theorem seqF_dels : ∀ (ds : List adt.IvlS) (dd : GoString → Bool) (L : List It),
    seqF (fun _ => false) dd (ds.map dIt ++ L) ↔ seqF (fun _ => false) (fun k => dd k || hits ds k) L
  | [], dd, L => by simp [hits_nil]
  | d :: ds, dd, L => by
    simp only [List.map_cons, List.cons_append, seqF, dIt, Bool.or_false]
    rw [seqF_dels ds]
    have e : (fun k => (dd k || hits [d] k) || hits ds k) = (fun k => dd k || hits (d :: ds) k) := by
      funext k; rw [Bool.or_assoc, ← hits_cons]
    rw [e]
    simp

theorem seqS_dels : ∀ (ds : List adt.IvlS) (L : List It),
    seqS (fun _ => false) (ds.map dIt ++ L) ↔ seqS (fun _ => false) L
  | [], L => by simp
  | d :: ds, L => by
    simp only [List.map_cons, List.cons_append, seqS, dIt, Bool.or_false]
    rw [seqS_dels ds]
    simp

theorem putStep_some (p : List GoString) (d : List adt.IvlS) (k : GoString) :
    putStep (some (p, d)) k = if (decide (k ∈ p) || hits d k) = true then none else some (p ++ [k], d) := rfl

/-- The level puts' loop is the forward check of their items. -/
theorem putFold_iff : ∀ (ks : List GoString) (p : List GoString) (d : List adt.IvlS),
    (∀ k ∈ ks, k ≠ []) →
    ((ks.foldl putStep (some (p, d))).isSome ↔ seqF (fun k => decide (k ∈ p)) (hits d) (ks.map pIt))
  | [], p, d, _ => by simp [seqF]
  | k :: ks, p, d, hk => by
    have hk0 : k ≠ [] := hk k List.mem_cons_self
    simp only [List.foldl_cons, List.map_cons, seqF, pIt]
    have e1 : (fun k' => decide (k' ∈ p) || decide (k' = k)) = (fun k' => decide (k' ∈ p ++ [k])) := by
      funext k'; simp
    have e2 : (fun k' => hits d k' || false) = hits d := by funext k'; simp
    rw [e1, e2, putStep_some]
    by_cases hb : (decide (k ∈ p) || hits d k) = true
    · rw [if_pos hb, putFold_none]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro h
      have := h k hk0 (by simp)
      revert hb; rw [this.1, this.2]; simp
    · rw [if_neg hb, putFold_iff ks (p ++ [k]) d (fun k' h => hk k' (List.mem_cons_of_mem _ h))]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hb
      constructor
      · intro h
        refine ⟨fun k' _ hk' => ?_, h⟩
        have : k' = k := of_decide_eq_true hk'
        subst this; exact hb
      · exact fun h => h.2

/-- The level puts' loop's result: the puts appended, the deletes kept. -/
theorem putFold_res : ∀ (ks : List GoString) (p : List GoString) (d : List adt.IvlS) (p' : List GoString)
    (d' : List adt.IvlS), ks.foldl putStep (some (p, d)) = some (p', d') →
    d' = d ∧ ∀ k, k ∈ p' ↔ k ∈ p ∨ k ∈ ks
  | [], p, d, p', d', h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | k :: ks, p, d, p', d', h => by
    simp only [List.foldl_cons] at h
    rw [putStep_some] at h
    split at h
    · rw [putFold_none] at h; cases h
    · obtain ⟨h1, h2⟩ := putFold_res ks (p ++ [k]) d p' d' h
      refine ⟨h1, fun k' => ?_⟩
      rw [h2 k']
      simp [or_assoc]

/-- A list of intervals `Union`'s filter keeps whole. -/
def SelOk (ds : List adt.IvlS) : Prop := unionSel ds = ds

/-- What the nested transactions' results satisfy (their deletes kept by `Union`, their puts' keys not
empty). -/
def NestOk (r : NestRes) : Prop :=
  SelOk r.delsThen ∧ SelOk r.delsElse ∧ (∀ k ∈ r.putsThen ++ r.putsElse, k ≠ [])

theorem nestStep_eq (p : List GoString) (d : List adt.IvlS) (r : NestRes) (hr : NestOk r) :
    nestStep (some (p, d)) r =
      if (r.putsThen ++ r.putsElse).any (fun k => decide (k ∈ p) || hits d k) then none
      else some (p ++ r.putsThen ++ r.putsElse.filter (fun k => decide (k ∉ p ++ r.putsThen)),
        d ++ r.delsThen ++ r.delsElse) := by
  obtain ⟨h1, h2, -⟩ := hr
  simp only [nestStep]
  unfold SelOk at h1 h2
  rw [h1, h2]
  by_cases hT : r.putsThen.any (fun k => decide (k ∈ p) || hits d k) = true
  · have : (r.putsThen ++ r.putsElse).any (fun k => decide (k ∈ p) || hits d k) = true := by
      rw [List.any_append, hT]
    rw [if_pos this, if_pos hT]
  · rw [if_neg hT]
    simp only [Bool.not_eq_true] at hT
    have hT' := List.any_eq_false.1 hT
    have hE : r.putsElse.any (fun k => decide (k ∈ p ++ r.putsThen ∧ k ∉ r.putsThen) || hits d k) =
        r.putsElse.any (fun k => decide (k ∈ p) || hits d k) := by
      congr 1
      funext k
      by_cases h1 : k ∈ r.putsThen
      · have := hT' k h1
        cases hh : hits d k <;> by_cases hp : k ∈ p <;> simp_all
      · simp [h1]
    rw [hE, List.any_append, hT, Bool.false_or]

/-- The nested transactions' loop is the forward check of their items. -/
theorem nestFold_iff : ∀ (rs : List NestRes) (p : List GoString) (d : List adt.IvlS),
    (∀ r ∈ rs, NestOk r) →
    ((rs.foldl nestStep (some (p, d))).isSome ↔ seqF (fun k => decide (k ∈ p)) (hits d) (rs.map nIt))
  | [], p, d, _ => by simp [seqF]
  | r :: rs, p, d, hr => by
    have hr0 := hr r List.mem_cons_self
    simp only [List.foldl_cons, List.map_cons, seqF]
    rw [nestStep_eq p d r hr0]
    by_cases hb : (r.putsThen ++ r.putsElse).any (fun k => decide (k ∈ p) || hits d k) = true
    · rw [if_pos hb, nestFold_none]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro h
      obtain ⟨k, hk, hk'⟩ := List.any_eq_true.1 hb
      have := h k (hr0.2.2 k hk) (by simpa [nIt] using hk)
      revert hk'; rw [this.1, this.2]; simp
    · rw [if_neg hb, nestFold_iff rs _ _ (fun r' h => hr r' (List.mem_cons_of_mem _ h))]
      have e1 : (fun k => decide (k ∈ p ++ r.putsThen ++
            r.putsElse.filter (fun k => decide (k ∉ p ++ r.putsThen)))) =
          (fun k => decide (k ∈ p) || (nIt r).1 k) := by
        funext k
        simp only [nIt, List.mem_append, List.mem_filter, decide_eq_true_eq]
        by_cases a : k ∈ p <;> by_cases b : k ∈ r.putsThen <;> by_cases c : k ∈ r.putsElse <;> simp [a, b, c]
      have e2 : hits (d ++ r.delsThen ++ r.delsElse) = (fun k => hits d k || (nIt r).2 k) := by
        funext k; simp only [nIt, hits_append, Bool.or_assoc]
      rw [e1, e2]
      simp only [Bool.not_eq_true] at hb
      have hb' := List.any_eq_false.1 hb
      constructor
      · intro h
        refine ⟨fun k _ hk => ?_, h⟩
        have := hb' k (by simpa [nIt] using hk)
        simpa using this
      · exact fun h => h.2

/-- The nested transactions' loop's result: their puts and deletes added. -/
theorem nestFold_res : ∀ (rs : List NestRes) (p : List GoString) (d : List adt.IvlS)
    (p' : List GoString) (d' : List adt.IvlS), (∀ r ∈ rs, NestOk r) →
    rs.foldl nestStep (some (p, d)) = some (p', d') →
    (∀ k, k ∈ p' ↔ k ∈ p ∨ rs.any (fun r => (nIt r).1 k) = true) ∧
      (∀ k, hits d' k = (hits d k || rs.any (fun r => (nIt r).2 k))) ∧
      (∀ x ∈ d', x ∈ d ∨ ∃ r ∈ rs, x ∈ r.delsThen ∨ x ∈ r.delsElse)
  | [], p, d, p', d', _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | r :: rs, p, d, p', d', hr, h => by
    have hr0 := hr r List.mem_cons_self
    simp only [List.foldl_cons] at h
    rw [nestStep_eq p d r hr0] at h
    split at h
    · rw [nestFold_none] at h; cases h
    obtain ⟨h1, h2, h3⟩ := nestFold_res rs _ _ p' d' (fun r' h => hr r' (List.mem_cons_of_mem _ h)) h
    refine ⟨fun k => ?_, fun k => ?_, fun x hx => ?_⟩
    · rw [h1 k]
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.any_cons, nIt,
        Bool.or_eq_true]
      by_cases a : k ∈ p <;> by_cases b : k ∈ r.putsThen <;> by_cases c : k ∈ r.putsElse <;>
        simp [a, b, c]
    · rw [h2 k]
      simp only [hits_append, List.any_cons, nIt, Bool.or_assoc]
    · rcases h3 x hx with hx | ⟨r', hr', hx⟩
      · simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact Or.inl hx
        · exact Or.inr ⟨r, List.mem_cons_self, Or.inl hx⟩
        · exact Or.inr ⟨r, List.mem_cons_self, Or.inr hx⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hx⟩

theorem revStep_some (r : NestRes) (later : List adt.IvlS) :
    revStep r (some later) = if (r.putsThen.any (hits later) || r.putsElse.any (hits later)) = true then none
      else some (later ++ unionSel r.delsThen ++ unionSel r.delsElse) := rfl

theorem revFold_res : ∀ (rs : List NestRes) (L : List adt.IvlS), (∀ r ∈ rs, NestOk r) →
    rs.foldr revStep (some []) = some L → ∀ k, hits L k = rs.any (fun r => (nIt r).2 k)
  | [], L, _, h => by
    simp only [List.foldr_nil, Option.some.injEq] at h
    subst h; intro k; rfl
  | r :: rs, L, hr, h => by
    have hr0 := hr r List.mem_cons_self
    simp only [List.foldr_cons] at h
    cases hf : rs.foldr revStep (some []) with
    | none => rw [hf] at h; cases h
    | some L' =>
      rw [hf] at h
      have ih := revFold_res rs L' (fun r' h => hr r' (List.mem_cons_of_mem _ h)) hf
      rw [revStep_some] at h
      split at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        intro k
        unfold SelOk at hr0
        rw [hr0.1, hr0.2.1, hits_append, hits_append, ih k]
        simp only [List.any_cons, nIt, hits_append]
        cases (hits r.delsThen k) <;> cases (hits r.delsElse k) <;> simp

/-- **The reverse loop is the backward check of the nested transactions' items** (with what is
before them: `pp`). -/
theorem revOk_iff : ∀ (rs : List NestRes) (pp : GoString → Bool), (∀ r ∈ rs, NestOk r) →
    (seqS pp (rs.map nIt) ↔
      (∀ r ∈ rs, ∀ k : GoString, k ≠ [] → pp k = true → (nIt r).2 k = false) ∧ revOk rs = true)
  | [], pp, _ => by simp [seqS, revOk]
  | r :: rs, pp, hr => by
    have hr0 := hr r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, NestOk r' := fun r' h => hr r' (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, seqS]
    rw [revOk_iff rs _ hrs]
    unfold revOk
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    cases hf : rs.foldr revStep (some []) with
    | none =>
      simp only [revStep, Option.isSome_none, Bool.false_eq_true, and_false]
    | some L =>
      have hL := revFold_res rs L hrs hf
      have hro : (rs.foldr revStep (some [])).isSome = true := by rw [hf]; rfl
      simp only [Option.isSome_some, and_true]
      rw [revStep_some]
      by_cases hb : (r.putsThen.any (hits L) || r.putsElse.any (hits L)) = true
      · rw [if_pos hb]
        simp only [Option.isSome_none, Bool.false_eq_true, and_false, iff_false, not_and]
        intro _ h2
        obtain ⟨k, hk, hk'⟩ : ∃ k ∈ r.putsThen ++ r.putsElse, hits L k = true := by
          rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hb
          rcases hb with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
          · exact ⟨k, List.mem_append_left _ hk, h⟩
          · exact ⟨k, List.mem_append_right _ hk, h⟩
        rw [hL k, List.any_eq_true] at hk'
        obtain ⟨r', hr', hd⟩ := hk'
        have := h2 r' hr' k (hr0.2.2 k hk) (by simp only [nIt, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hk)
        rw [hd] at this; cases this
      · rw [if_neg hb]
        simp only [Option.isSome_some, and_true]
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hb
        have hno : ∀ k ∈ r.putsThen ++ r.putsElse, hits L k = false := by
          intro k hk
          rcases List.mem_append.1 hk with hk | hk
          · simpa using List.any_eq_false.1 hb.1 k hk
          · simpa using List.any_eq_false.1 hb.2 k hk
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun r' hr' k hk hp => ?_⟩
          exact h2 r' hr' k hk (by simp [hp])
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun r' hr' k hk hp => ?_⟩
          simp only [Bool.or_eq_true] at hp
          rcases hp with hp | hp
          · exact h2 r' hr' k hk hp
          · have hkm : k ∈ r.putsThen ++ r.putsElse := by simpa [nIt] using hp
            have := hno k hkm
            rw [hL k, List.any_eq_false] at this
            simpa using this r' hr'

/-- **`checkIntervals` of a level passes exactly when its items are pairwise compatible**, in the
order deletes, nested transactions, puts. -/
theorem ivFinish_iff (ops : List ReqOp) (nest : List NestRes) (hn : ∀ r ∈ nest, NestOk r)
    (hp : ∀ k ∈ levelPuts ops, k ≠ []) :
    (ivFinish ops nest).isSome ↔
      ((levelDels ops).map dIt ++ nest.map nIt ++ (levelPuts ops).map pIt).Pairwise compat := by
  rw [← seqOk_nil_iff, List.append_assoc, seqF_dels, seqS_dels, seqF_append, seqS_append]
  -- the puts' backward check holds
  have hSp : ∀ (pp : GoString → Bool) (ks : List GoString), seqS pp (ks.map pIt) := by
    intro pp ks
    induction ks generalizing pp with
    | nil => trivial
    | cons k ks ih => exact ⟨fun _ _ _ => rfl, ih _⟩
  have hrev : seqS (fun _ => false) (nest.map nIt) ↔ revOk nest = true := by
    rw [revOk_iff nest _ hn]; simp
  rw [hrev]
  simp only [hSp, and_true]
  have e0 : (fun k => false || hits (levelDels ops) k) = hits (levelDels ops) := by funext k; simp
  rw [e0]
  unfold ivFinish
  by_cases hr : revOk nest = true
  · rw [if_pos hr]
    simp only [hr, and_true]
    have hi := nestFold_iff nest [] (levelDels ops) hn
    cases hf : nest.foldl nestStep (some ([], levelDels ops)) with
    | none =>
      rw [putFold_none]
      rw [hf] at hi
      constructor
      · intro h; simp at h
      · intro h; have := hi.2 (by simpa using h.1); simp at this
    | some pd =>
      obtain ⟨p', d'⟩ := pd
      rw [hf] at hi
      obtain ⟨r1, r2, -⟩ := nestFold_res nest [] (levelDels ops) p' d' hn hf
      rw [putFold_iff _ p' d' hp]
      have hA : seqF (fun _ => false) (hits (levelDels ops)) (nest.map nIt) := by simpa using hi
      have hP : ∀ k, decide (k ∈ p') = (false || (nest.map nIt).any (fun a => a.1 k)) := by
        intro k
        rw [Bool.eq_iff_iff]
        simpa using r1 k
      have hD : ∀ k, hits d' k =
          ((false || hits (levelDels ops) k) || (nest.map nIt).any (fun a => a.2 k)) := by
        intro k; rw [r2 k, List.any_map, Bool.false_or]; rfl
      constructor
      · intro h
        exact ⟨hA, (seqF_congr _ _ _ _ _ (funext hP) (funext hD)).1 h⟩
      · intro h
        exact (seqF_congr _ _ _ _ _ (funext hP) (funext hD)).2 h.2
  · rw [if_neg hr]
    simp [hr]

/-- **The level's result**: the puts are the nested transactions' and the level's, the deletes the
level's and the nested transactions'. -/
theorem ivFinish_res (ops : List ReqOp) (nest : List NestRes) (hn : ∀ r ∈ nest, NestOk r)
    (P : List GoString) (D : List adt.IvlS) (h : ivFinish ops nest = some (P, D)) :
    (∀ k, k ∈ P ↔ nest.any (fun r => (nIt r).1 k) = true ∨ k ∈ levelPuts ops) ∧
      (∀ k, hits D k = (hits (levelDels ops) k || nest.any (fun r => (nIt r).2 k))) ∧
      (∀ x ∈ D, x ∈ levelDels ops ∨ ∃ r ∈ nest, x ∈ r.delsThen ∨ x ∈ r.delsElse) := by
  unfold ivFinish at h
  split at h
  · cases hf : nest.foldl nestStep (some ([], levelDels ops)) with
    | none => rw [hf, putFold_none] at h; cases h
    | some pd =>
      obtain ⟨p', d'⟩ := pd
      rw [hf] at h
      obtain ⟨r1, r2, r3⟩ := nestFold_res nest [] (levelDels ops) p' d' hn hf
      obtain ⟨q1, q2⟩ := putFold_res _ p' d' P D h
      subst q1
      refine ⟨fun k => ?_, r2, r3⟩
      rw [q2 k, r1 k]
      simp
  · cases h

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
