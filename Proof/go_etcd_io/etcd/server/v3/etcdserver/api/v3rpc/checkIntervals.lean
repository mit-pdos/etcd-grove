/-
Proof of `v3rpc.checkIntervals` (`key.go`) over the interval tree's contract (`NewIntervalTree`,
`Insert` of any interval, `Intersects`, `Union`, pending in the adt Link). Lean-first (no Rocq
counterpart).

The three loops of the code against `ivCheck = (ivNest ops).bind (ivFinish ops)`: the level's
deletes inserted into the tree (`levelDels`, up to order); the nested transactions, each checked
recursively (Löb induction on the spec) and its puts and deletes merged (`nestStep`, the two map
loops in any key order: their checks are membership tests), its maps and trees kept in `nested`
(`ciNestOwn`); the reverse loop over `nested` (`revOk`, the fork's a86c6b486: `later` holds the
deletes of the nested transactions after the current one, `revStep`); the level's puts (`putStep`).
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkIntervals
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewIntervalTree
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewStringAffineInterval
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewStringAffinePoint
public import Spec.go_etcd_io.etcd.pkg.v3.adt.intervalTree__Insert
public import Spec.go_etcd_io.etcd.pkg.v3.adt.intervalTree__Intersects
public import Spec.go_etcd_io.etcd.pkg.v3.adt.intervalTree__Union
public import Proof.go_etcd_io.raft.v3.FrameH
public import Perennial.Std.ListBasics

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -11% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace v3rpc

/-! ## The model, step by step -/

theorem ci_levelDels_append (a b : List ReqOp) :
    levelDels (a ++ b) = levelDels a ++ levelDels b := by
  induction a with
  | nil => rfl
  | cons u a ih => cases u <;> simp [levelDels, ih]

theorem ci_levelPuts_append (a b : List ReqOp) :
    levelPuts (a ++ b) = levelPuts a ++ levelPuts b := by
  induction a with
  | nil => rfl
  | cons u a ih => cases u <;> simp [levelPuts, ih]

theorem ci_ivNest_append (a b : List ReqOp) :
    ivNest (a ++ b) = (ivNest a).bind (fun x => (ivNest b).map (fun y => x ++ y)) := by
  induction a with
  | nil => cases h : ivNest b <;> simp [ivNest, h]
  | cons u a ih =>
    cases u with
    | txn cs ts es =>
      simp only [List.cons_append, ivNest, ih]
      cases (ivNest ts).bind (ivFinish ts) with
      | none => simp
      | some x =>
        cases (ivNest es).bind (ivFinish es) with
        | none => simp
        | some y =>
          cases ivNest a with
          | none => simp
          | some z => cases ivNest b <;> simp
    | _ => simp [ivNest, ih]

theorem ci_take_succ {us : List ReqOp} {k : Nat} {u : ReqOp} (h : us[k]? = some u) :
    us.take (k + 1) = us.take k ++ [u] := by
  rw [List.take_add_one, h]; rfl

theorem ci_foldl_nestStep_none (l : List NestRes) : l.foldl nestStep none = none := by
  induction l with
  | nil => rfl
  | cons r l ih => simpa [nestStep] using ih

theorem ci_foldl_putStep_none (l : List GoString) : l.foldl putStep none = none := by
  induction l with
  | nil => rfl
  | cons r l ih => simpa [putStep] using ih

theorem ci_ivNest_snoc_other {l : List ReqOp} {u : ReqOp}
    (h : ∀ cs ts es, u ≠ .txn cs ts es) : ivNest (l ++ [u]) = ivNest l := by
  rw [ci_ivNest_append]
  have : ivNest [u] = some [] := by
    cases u with
    | txn cs ts es => exact absurd rfl (h cs ts es)
    | _ => simp [ivNest]
  rw [this]; cases ivNest l <;> simp

theorem ci_ivNest_snoc_txn_some {l : List ReqOp} {x : List NestRes} {cs : List CmpModel}
    {ts es : List ReqOp} {pT pE : List GoString} {dT dE : List adt.IvlS}
    (hl : ivNest l = some x) (ht : ivCheck ts = some (pT, dT)) (he : ivCheck es = some (pE, dE)) :
    ivNest (l ++ [.txn cs ts es]) = some (x ++ [⟨pT, dT, pE, dE⟩]) := by
  rw [ci_ivNest_append, hl]
  unfold ivCheck at ht he
  simp [ivNest, ht, he]

theorem ci_ivNest_snoc_txn_none {l : List ReqOp} {cs : List CmpModel} {ts es : List ReqOp}
    (h : ivCheck ts = none ∨ ivCheck es = none) : ivNest (l ++ [.txn cs ts es]) = none := by
  rw [ci_ivNest_append]
  unfold ivCheck at h
  have : ivNest [.txn cs ts es] = none := by
    rcases h with h | h
    · simp [ivNest, h]
    · simp only [ivNest, h]
      cases (ivNest ts).bind (ivFinish ts) <;> rfl
  rw [this]; cases ivNest l <;> rfl

theorem ci_ivCheck_none_of_take {us : List ReqOp} {k : Nat} (h : ivNest (us.take k) = none) :
    ivCheck us = none := by
  unfold ivCheck
  rw [← List.take_append_drop k us, ci_ivNest_append, h]
  rfl

theorem ci_ivCheck_none_of_fold {us : List ReqOp} {k : Nat} {x : List NestRes}
    (h1 : ivNest (us.take k) = some x)
    (h2 : x.foldl nestStep (some ([], levelDels us)) = none) : ivCheck us = none := by
  unfold ivCheck
  have hus := List.take_append_drop k us
  rw [← hus, ci_ivNest_append, h1]
  cases hd : ivNest (us.drop k) with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, Option.map_some]
    unfold ivFinish
    rw [hus, List.foldl_append, h2, ci_foldl_nestStep_none, ci_foldl_putStep_none]
    split <;> rfl

theorem ci_foldl_putStep_dels (l : List GoString) (p : List GoString) (d : List adt.IvlS)
    (p' : List GoString) (d' : List adt.IvlS) (h : l.foldl putStep (some (p, d)) = some (p', d')) :
    d' = d := by
  induction l generalizing p with
  | nil => simp at h; exact h.2.symm
  | cons k l ih =>
    simp only [List.foldl_cons, putStep] at h
    split at h
    · rw [ci_foldl_putStep_none] at h; cases h
    · exact ih _ h

theorem ci_ivCheck_put_bad {us : List ReqOp} {nest : List NestRes} {pts pts' : List GoString}
    {ds : List adt.IvlS} {j : Nat} {o : OpFull}
    (hnest : ivNest us = some nest) (hf : nest.foldl nestStep (some ([], levelDels us)) = some (pts, ds))
    (hu : us[j]? = some (.put o))
    (hpre : (levelPuts (us.take j)).foldl putStep (some (pts, ds)) = some (pts', ds))
    (hbad : (decide (o.key ∈ pts') || hits ds o.key) = true) : ivCheck us = none := by
  unfold ivCheck ivFinish
  rw [hnest]
  simp only [Option.bind_some]
  rw [hf, ← List.take_append_drop (j + 1) us, ci_levelPuts_append, ci_take_succ hu,
    ci_levelPuts_append, List.foldl_append, List.foldl_append, hpre]
  simp only [levelPuts, List.foldl_cons, List.foldl_nil, putStep, hbad, ↓reduceIte]
  rw [ci_foldl_putStep_none]
  split <;> rfl

theorem ci_put_good {us : List ReqOp} {pts pts' : List GoString} {ds : List adt.IvlS} {j : Nat}
    {o : OpFull} (hu : us[j]? = some (.put o))
    (hpre : (levelPuts (us.take j)).foldl putStep (some (pts, ds)) = some (pts', ds))
    (hgood : (decide (o.key ∈ pts') || hits ds o.key) = false) :
    (levelPuts (us.take (j + 1))).foldl putStep (some (pts, ds)) = some (pts' ++ [o.key], ds) := by
  rw [ci_take_succ hu, ci_levelPuts_append, List.foldl_append, hpre]
  simp [levelPuts, putStep, hgood]

theorem ci_put_other {us : List ReqOp} {j : Nat} {u : ReqOp} (hu : us[j]? = some u)
    (h : ∀ o, u ≠ .put o) : levelPuts (us.take (j + 1)) = levelPuts (us.take j) := by
  rw [ci_take_succ hu, ci_levelPuts_append]
  cases u with
  | put o => exact absurd rfl (h o)
  | _ => simp [levelPuts]

theorem ci_insert_keys {M : GMap GoString Unit} {ks : List GoString}
    (h : ∀ x, (M !! x).isSome = true ↔ x ∈ ks) (k : GoString) :
    ∀ x, ((<[k := ()]> M) !! x).isSome = true ↔ x ∈ ks ++ [k] := by
  intro x
  rw [GMap.lookup_insert_is_Some]
  by_cases hx : k = x
  · subst hx; simp
  · have := h x
    constructor
    · rintro (h1 | ⟨-, h2⟩)
      · exact absurd h1 hx
      · exact List.mem_append_left _ (this.1 h2)
    · intro hm
      rcases List.mem_append.1 hm with h1 | h1
      · exact Or.inr ⟨hx, this.2 h1⟩
      · simp at h1; exact absurd h1.symm hx

theorem ci_nestStep_then_fail {pts : List GoString} {ds : List adt.IvlS} {r : NestRes} {k : GoString}
    (hk : k ∈ r.putsThen) (hb : (decide (k ∈ pts) || hits ds k) = true) :
    nestStep (some (pts, ds)) r = none := by
  unfold nestStep
  have : r.putsThen.any (fun k => decide (k ∈ pts) || hits ds k) = true :=
    List.any_eq_true.2 ⟨k, hk, hb⟩
  simp [this]

theorem ci_nestStep_else_fail {pts : List GoString} {ds : List adt.IvlS} {r : NestRes} {k : GoString}
    (hk : k ∈ r.putsElse) (hb : (decide (k ∈ pts ++ r.putsThen ∧ k ∉ r.putsThen) || hits ds k) = true) :
    nestStep (some (pts, ds)) r = none := by
  unfold nestStep
  have : r.putsElse.any (fun k => decide (k ∈ pts ++ r.putsThen ∧ k ∉ r.putsThen) || hits ds k) = true :=
    List.any_eq_true.2 ⟨k, hk, hb⟩
  split <;> simp_all

theorem ci_nestStep_ok {pts : List GoString} {ds : List adt.IvlS} {r : NestRes}
    (ht : ∀ k ∈ r.putsThen, (decide (k ∈ pts) || hits ds k) = false)
    (he : ∀ k ∈ r.putsElse, (decide (k ∈ pts ++ r.putsThen ∧ k ∉ r.putsThen) || hits ds k) = false) :
    ∃ pts', nestStep (some (pts, ds)) r = some (pts', ds ++ unionSel r.delsThen ++ unionSel r.delsElse) ∧
      ∀ x, x ∈ pts' ↔ x ∈ pts ∨ x ∈ r.putsThen ∨ x ∈ r.putsElse := by
  have h1 : r.putsThen.any (fun k => decide (k ∈ pts) || hits ds k) = false := by
    rw [List.any_eq_false]; intro k hk; simp [ht k hk]
  have h2 : r.putsElse.any (fun k => decide (k ∈ pts ++ r.putsThen ∧ k ∉ r.putsThen) || hits ds k)
      = false := by
    rw [List.any_eq_false]; intro k hk; rw [he k hk]; simp
  refine ⟨pts ++ r.putsThen ++ r.putsElse.filter (fun k => decide (k ∉ pts ++ r.putsThen)), ?_, ?_⟩
  · simp only [nestStep, h1, h2]; rfl
  · intro x
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | ⟨h, -⟩) <;> simp_all
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · by_cases hx : x ∈ pts ∨ x ∈ r.putsThen
        · exact Or.inl hx
        · exact Or.inr ⟨h, by simpa using hx⟩

theorem ci_txn_step_fail {us : List ReqOp} {n : Nat} {nest : List NestRes} {pts : List GoString}
    {ds : List adt.IvlS} {cs : List CmpModel} {ts es : List ReqOp} {pT pE : List GoString}
    {dT dE : List adt.IvlS}
    (hnest : ivNest (us.take n) = some nest)
    (hf : nest.foldl nestStep (some ([], levelDels us)) = some (pts, ds))
    (hu : us[n]? = some (.txn cs ts es)) (hT : ivCheck ts = some (pT, dT))
    (hE : ivCheck es = some (pE, dE))
    (hfail : nestStep (some (pts, ds)) (NestRes.mk pT dT pE dE) = none) : ivCheck us = none := by
  refine ci_ivCheck_none_of_fold (k := n + 1) (x := nest ++ [(NestRes.mk pT dT pE dE)]) ?_ ?_
  · rw [ci_take_succ hu]; exact ci_ivNest_snoc_txn_some hnest hT hE
  · rw [List.foldl_append, hf]; simpa using hfail

theorem ci_txn_step_ok {us : List ReqOp} {n : Nat} {nest : List NestRes} {pts pts' : List GoString}
    {ds ds' : List adt.IvlS} {cs : List CmpModel} {ts es : List ReqOp} {pT pE : List GoString}
    {dT dE : List adt.IvlS}
    (hnest : ivNest (us.take n) = some nest)
    (hf : nest.foldl nestStep (some ([], levelDels us)) = some (pts, ds))
    (hu : us[n]? = some (.txn cs ts es)) (hT : ivCheck ts = some (pT, dT))
    (hE : ivCheck es = some (pE, dE))
    (hok : nestStep (some (pts, ds)) (NestRes.mk pT dT pE dE) = some (pts', ds')) :
    ivNest (us.take (n + 1)) = some (nest ++ [(NestRes.mk pT dT pE dE)]) ∧
      (nest ++ [(NestRes.mk pT dT pE dE)]).foldl nestStep (some ([], levelDels us)) = some (pts', ds') := by
  refine ⟨?_, ?_⟩
  · rw [ci_take_succ hu]; exact ci_ivNest_snoc_txn_some hnest hT hE
  · rw [List.foldl_append, hf]; simpa using hok

section ffi
variable [GooseExts]

theorem ci_hits_perm (L : List adt.Entry) (ds : List adt.IvlS) (k : GoString)
    (h : (L.map Prod.fst).Perm ds) :
    decide (adt.stab (pointIvl k) L ≠ []) = hits ds k := by
  unfold adt.stab hits
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, Ne, List.filter_eq_nil_iff]
  constructor
  · intro hn
    exact Classical.byContradiction fun hc =>
      hn fun z hz hcz => hc ⟨z.1, h.subset (List.mem_map_of_mem hz), hcz⟩
  · rintro ⟨d, hd, hc⟩ hall
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (h.symm.subset hd)
    exact hall z hz hc

theorem ci_insert_perm (z : adt.Entry) (L : List adt.Entry) (ds : List adt.IvlS)
    (h : (L.map Prod.fst).Perm ds) : ((adt.ivtInsert z L).map Prod.fst).Perm (ds ++ [z.1]) := by
  refine ((adt.ivtInsert_perm z L).map Prod.fst).trans ?_
  rw [List.map_cons]
  exact (h.cons z.1).trans (List.perm_append_singleton _ _).symm

theorem ci_foldl_insert_perm (zs L : List adt.Entry) :
    (zs.foldl (fun acc z => adt.ivtInsert z acc) L).Perm (L ++ zs) := by
  induction zs generalizing L with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    refine ((adt.ivtInsert_perm z L).append_right zs).trans ?_
    exact List.perm_middle.symm

theorem ci_union_perm (L L' zs : List adt.Entry) (ds d' : List adt.IvlS)
    (h : (L.map Prod.fst).Perm ds) (h' : (L'.map Prod.fst).Perm d')
    (hz : zs.Perm (adt.stab unionIvl L')) :
    ((zs.foldl (fun acc z => adt.ivtInsert z acc) L).map Prod.fst).Perm (ds ++ unionSel d') := by
  refine ((ci_foldl_insert_perm zs L).map Prod.fst).trans ?_
  rw [List.map_append]
  refine h.append ?_
  refine (hz.map Prod.fst).trans ?_
  unfold adt.stab unionSel
  rw [show L'.filter (fun z => decide (adt.ivlCmp unionIvl z.fst = 0)) =
    L'.filter ((fun d => decide (adt.ivlCmp unionIvl d = 0)) ∘ Prod.fst) from rfl,
    ← List.filter_map]
  exact h'.filter _

/-! ## The tree's count bound (`delCount`) -/

theorem ci_delCount_append (a b : List ReqOp) :
    delCount (a ++ b) = delCount a + delCount b := by
  induction a with
  | nil => simp [delCount]
  | cons u a ih => cases u <;> simp [delCount, ih] <;> omega

theorem ci_levelDels_len_le (l : List ReqOp) : (levelDels l).length ≤ delCount l := by
  induction l with
  | nil => simp [levelDels, delCount]
  | cons u l ih => cases u <;> simp [levelDels, delCount] <;> omega

theorem ci_unionSel_len_le (d : List adt.IvlS) : (unionSel d).length ≤ d.length :=
  List.length_filter_le _ _

/-- The nested transactions' deletes (`ivNest`'s results, unioned by the second loop) are among
the operations' deletes at every depth. -/
theorem ci_nest_fold_bound : ∀ (l : List ReqOp) (nest : List NestRes) (p0 p : List GoString)
    (d0 d : List adt.IvlS), ivNest l = some nest →
    nest.foldl nestStep (some (p0, d0)) = some (p, d) →
    d.length + (levelDels l).length ≤ d0.length + delCount l
  | [], nest, p0, p, d0, d, h, hf => by
    simp only [ivNest, Option.some.injEq] at h; subst h
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    simp [levelDels, delCount]
  | .txn cs ts es :: rest, nest, p0, p, d0, d, h, hf => by
    simp only [ivNest] at h
    cases hT : (ivNest ts).bind (ivFinish ts) with
    | none => rw [hT] at h; cases h
    | some pdT =>
    cases hE : (ivNest es).bind (ivFinish es) with
    | none => rw [hT, hE] at h; cases h
    | some pdE =>
    cases hR : ivNest rest with
    | none => rw [hT, hE, hR] at h; cases h
    | some r =>
    obtain ⟨pT, dT⟩ := pdT
    obtain ⟨pE, dE⟩ := pdE
    rw [hT, hE, hR] at h
    simp only [Option.some.injEq] at h; subst h
    -- the nested branches' trees: each below its branch's deletes
    have hbT : dT.length ≤ delCount ts := by
      cases hnT : ivNest ts with
      | none => rw [hnT] at hT; cases hT
      | some nT =>
        rw [hnT, Option.bind_some] at hT
        have hr : revOk nT = true := revOk_of_ivFinish hT
        simp only [ivFinish, hr, ↓reduceIte] at hT
        cases hfT : nT.foldl nestStep (some ([], levelDels ts)) with
        | none => rw [hfT, ci_foldl_putStep_none] at hT; cases hT
        | some x =>
          obtain ⟨px, dx⟩ := x
          rw [hfT] at hT
          have := ci_foldl_putStep_dels _ _ _ _ _ hT; subst this
          have := ci_nest_fold_bound ts nT [] px (levelDels ts) dT hnT hfT
          omega
    have hbE : dE.length ≤ delCount es := by
      cases hnE : ivNest es with
      | none => rw [hnE] at hE; cases hE
      | some nE =>
        rw [hnE, Option.bind_some] at hE
        have hr : revOk nE = true := revOk_of_ivFinish hE
        simp only [ivFinish, hr, ↓reduceIte] at hE
        cases hfE : nE.foldl nestStep (some ([], levelDels es)) with
        | none => rw [hfE, ci_foldl_putStep_none] at hE; cases hE
        | some x =>
          obtain ⟨px, dx⟩ := x
          rw [hfE] at hE
          have := ci_foldl_putStep_dels _ _ _ _ _ hE; subst this
          have := ci_nest_fold_bound es nE [] px (levelDels es) dE hnE hfE
          omega
    simp only [List.foldl_cons] at hf
    cases h1 : nestStep (some (p0, d0)) ⟨pT, dT, pE, dE⟩ with
    | none => rw [h1, ci_foldl_nestStep_none] at hf; cases hf
    | some x =>
      obtain ⟨p1, d1⟩ := x
      rw [h1] at hf
      have hd1 : d1 = d0 ++ unionSel dT ++ unionSel dE := by
        simp only [nestStep] at h1
        split at h1
        · cases h1
        split at h1
        · cases h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        exact h1.2.symm
      have := ci_nest_fold_bound rest r p1 p d1 d hR hf
      have := ci_unionSel_len_le dT
      have := ci_unionSel_len_le dE
      subst hd1
      simp only [List.length_append, levelDels, delCount] at *
      omega
  | .delete o :: rest, nest, p0, p, d0, d, h, hf => by
    simp only [ivNest] at h
    have := ci_nest_fold_bound rest nest p0 p d0 d h hf
    simp only [levelDels, delCount, List.length_cons]
    omega
  | .range o :: rest, nest, p0, p, d0, d, h, hf => by
    simp only [ivNest] at h
    have := ci_nest_fold_bound rest nest p0 p d0 d h hf
    simpa [levelDels, delCount] using this
  | .put o :: rest, nest, p0, p, d0, d, h, hf => by
    simp only [ivNest] at h
    have := ci_nest_fold_bound rest nest p0 p d0 d h hf
    simpa [levelDels, delCount] using this
  | .empty :: rest, nest, p0, p, d0, d, h, hf => by
    simp only [ivNest] at h
    have := ci_nest_fold_bound rest nest p0 p d0 d h hf
    simpa [levelDels, delCount] using this
termination_by l => sizeOf l

/-- `checkIntervals`'s tree holds at most the operations' deletes. -/
theorem ci_ivCheck_len {l : List ReqOp} {p : List GoString} {d : List adt.IvlS}
    (h : ivCheck l = some (p, d)) : d.length ≤ delCount l := by
  unfold ivCheck at h
  cases hn : ivNest l with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn, Option.bind_some] at h
    have hr : revOk n = true := revOk_of_ivFinish h
    simp only [ivFinish, hr, ↓reduceIte] at h
    cases hf : n.foldl nestStep (some ([], levelDels l)) with
    | none => rw [hf, ci_foldl_putStep_none] at h; cases h
    | some x =>
      obtain ⟨px, dx⟩ := x
      rw [hf] at h
      have := ci_foldl_putStep_dels _ _ _ _ _ h; subst this
      have := ci_nest_fold_bound l n [] px (levelDels l) d hn hf
      omega

/-- A nested transaction at `k`: the level's deletes, the deletes at every depth of the
operations before it but the level's own, and those of its two branches are at most the
operations' (what the second loop's two `Union`s and the recursive calls need). -/
theorem ci_bound_at {us : List ReqOp} {k : Nat} {cs : List CmpModel} {ts es : List ReqOp}
    (hu : us[k]? = some (.txn cs ts es)) :
    (levelDels us).length + delCount (us.take k) + (delCount ts + delCount es) ≤
      delCount us + (levelDels (us.take k)).length := by
  have hu' := hu
  generalize hg : ReqOp.txn cs ts es = u at hu'
  have hdu : delCount [u] = delCount ts + delCount es := by subst hg; simp [delCount]
  have hlu : (levelDels [u]).length = 0 := by subst hg; simp [levelDels]
  rw [← hdu]
  obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.1 hu'
  have h2 := List.drop_eq_getElem_cons hk
  rw [heq] at h2
  have e1 : delCount us = delCount (us.take k) + delCount (us.drop k) := by
    rw [← ci_delCount_append, List.take_append_drop]
  have e2 : (levelDels us).length =
      (levelDels (us.take k)).length + (levelDels (us.drop k)).length := by
    rw [← List.length_append, ← ci_levelDels_append, List.take_append_drop]
  rw [h2] at e1 e2
  have e3 := ci_delCount_append [u] (us.drop (k + 1))
  have e4 := ci_levelDels_append [u] (us.drop (k + 1))
  have := ci_levelDels_len_le (us.drop (k + 1))
  simp only [List.singleton_append] at e3 e4
  rw [e4, List.length_append] at e2
  omega

/-- The level's deletes before `k` are among the level's. -/
theorem ci_levelDels_take_le (us : List ReqOp) (k : Nat) :
    (levelDels (us.take k)).length ≤ (levelDels us).length := by
  conv => rhs; rw [← List.take_append_drop k us]
  rw [ci_levelDels_append, List.length_append]; omega

/-! ## The reverse loop (`revOk`) -/

theorem ci_foldr_revStep_none (l : List NestRes) : l.foldr revStep none = none := by
  induction l with
  | nil => rfl
  | cons r l ih => simp [List.foldr_cons, ih, revStep]

/-- The reverse loop failing at a nested transaction fails the check. -/
theorem ci_revOk_false_of_drop {nest : List NestRes} {i : Nat}
    (h : (nest.drop i).foldr revStep (some []) = none) : revOk nest = false := by
  unfold revOk
  rw [← List.take_append_drop i nest, List.foldr_append, h, ci_foldr_revStep_none]
  rfl

theorem ci_ivCheck_none_of_rev {us : List ReqOp} {nest : List NestRes}
    (hn : ivNest us = some nest) (h : revOk nest = false) : ivCheck us = none := by
  unfold ivCheck ivFinish
  rw [hn]
  simp [h]

theorem ci_drop_cons {nest : List NestRes} {i : Nat} {r : NestRes} (h : nest[i]? = some r) :
    nest.drop i = r :: nest.drop (i + 1) := by
  obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons hk, heq]

theorem ci_revStep_then_fail {later : List adt.IvlS} {r : NestRes} {k : GoString}
    (hk : k ∈ r.putsThen) (hb : hits later k = true) : revStep r (some later) = none := by
  have : r.putsThen.any (hits later) = true := List.any_eq_true.2 ⟨k, hk, hb⟩
  simp [revStep, this]

theorem ci_revStep_else_fail {later : List adt.IvlS} {r : NestRes} {k : GoString}
    (hk : k ∈ r.putsElse) (hb : hits later k = true) : revStep r (some later) = none := by
  have : r.putsElse.any (hits later) = true := List.any_eq_true.2 ⟨k, hk, hb⟩
  simp [revStep, this]

theorem ci_revStep_ok {later : List adt.IvlS} {r : NestRes}
    (ht : ∀ k ∈ r.putsThen, hits later k = false) (he : ∀ k ∈ r.putsElse, hits later k = false) :
    revStep r (some later) = some (later ++ unionSel r.delsThen ++ unionSel r.delsElse) := by
  have h1 : r.putsThen.any (hits later) = false := by
    rw [List.any_eq_false]; intro k hk; simp [ht k hk]
  have h2 : r.putsElse.any (hits later) = false := by
    rw [List.any_eq_false]; intro k hk; simp [he k hk]
  simp [revStep, h1, h2]

/-- The nested transactions' trees' sizes (both branches): what bounds the reverse loop's tree
and its `Union`s. -/
def ciNestSize : List NestRes → Nat
  | [] => 0
  | r :: rs => r.delsThen.length + r.delsElse.length + ciNestSize rs

theorem ci_nestSize_drop_le : ∀ (l : List NestRes) (i : Nat), ciNestSize (l.drop i) ≤ ciNestSize l
  | [], i => by simp [ciNestSize]
  | r :: l, 0 => Nat.le_refl _
  | r :: l, i + 1 => by
    simp only [List.drop_succ_cons, ciNestSize]
    have := ci_nestSize_drop_le l i
    omega

theorem ci_nestSize_le : ∀ (l : List ReqOp) (nest : List NestRes), ivNest l = some nest →
    ciNestSize nest ≤ delCount l
  | [], nest, h => by
    simp only [ivNest, Option.some.injEq] at h; subst h; simp [ciNestSize]
  | .txn cs ts es :: rest, nest, h => by
    simp only [ivNest] at h
    cases hT : (ivNest ts).bind (ivFinish ts) with
    | none => rw [hT] at h; cases h
    | some pdT =>
    cases hE : (ivNest es).bind (ivFinish es) with
    | none => rw [hT, hE] at h; cases h
    | some pdE =>
    cases hR : ivNest rest with
    | none => rw [hT, hE, hR] at h; cases h
    | some r =>
    obtain ⟨pT, dT⟩ := pdT
    obtain ⟨pE, dE⟩ := pdE
    rw [hT, hE, hR] at h
    simp only [Option.some.injEq] at h; subst h
    have h1 := ci_ivCheck_len (l := ts) hT
    have h2 := ci_ivCheck_len (l := es) hE
    have h3 := ci_nestSize_le rest r hR
    simp only [ciNestSize, delCount]
    omega
  | .delete o :: rest, nest, h => by
    simp only [ivNest] at h
    have := ci_nestSize_le rest nest h
    simp only [delCount]; omega
  | .range o :: rest, nest, h => by
    simp only [ivNest] at h
    simpa [delCount] using ci_nestSize_le rest nest h
  | .put o :: rest, nest, h => by
    simp only [ivNest] at h
    simpa [delCount] using ci_nestSize_le rest nest h
  | .empty :: rest, nest, h => by
    simp only [ivNest] at h
    simpa [delCount] using ci_nestSize_le rest nest h

end ffi

end v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.ci_reqOpsIs_len :
    ∀ (ps : List Loc) (us : List v3rpc.ReqOp),
      v3rpc.reqOpsIs (GF := GF) ps us ⊢ ⌜ps.length = us.length⌝
  | [], [] => by iintro -; ipureintro; rfl
  | [], _ :: _ => by unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
  | p :: ps, u :: us => by
    unfold v3rpc.reqOpsIs
    iintro ⟨-, H⟩
    ihave %h := v3rpc.ci_reqOpsIs_len ps us $$ H
    ipureintro; simp [h]

theorem v3rpc.ci_reqOpsIs_get :
    ∀ (ps : List Loc) (us : List v3rpc.ReqOp) (i : Nat) (p : Loc) (u : v3rpc.ReqOp),
      ps[i]? = some p → us[i]? = some u →
      v3rpc.reqOpsIs (GF := GF) ps us ⊢ v3rpc.reqOpIs p u
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | q :: ps, w :: us, 0, p, u, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
    subst h h'
    unfold v3rpc.reqOpsIs
    iintro ⟨H, -⟩; iexact H
  | q :: ps, w :: us, i + 1, p, u, h, h' => by
    simp only [List.getElem?_cons_succ] at h h'
    unfold v3rpc.reqOpsIs
    iintro ⟨-, H⟩
    iapply v3rpc.ci_reqOpsIs_get ps us i p u h h' $$ H

theorem v3rpc.ci_reqOpsWire_get :
    ∀ (ps : List Loc) (us : List v3rpc.ReqOp) (i : Nat) (p : Loc) (u : v3rpc.ReqOp),
      ps[i]? = some p → us[i]? = some u →
      v3rpc.reqOpsWire (GF := GF) ps us ⊢ v3rpc.reqOpWire p u
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | q :: ps, w :: us, 0, p, u, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
    subst h h'
    unfold v3rpc.reqOpsWire
    iintro ⟨H, -⟩; iexact H
  | q :: ps, w :: us, i + 1, p, u, h, h' => by
    simp only [List.getElem?_cons_succ] at h h'
    unfold v3rpc.reqOpsWire
    iintro ⟨-, H⟩
    iapply v3rpc.ci_reqOpsWire_get ps us i p u h h' $$ H

/-- The first loop's insert of the level's delete at `k`: below the tree's count bound. -/
theorem v3rpc.ci_ins_bound {us : List v3rpc.ReqOp} {k : Nat} {o}
    {L : List adt.Entry} (hu : us[k]? = some (.delete o))
    (HL : (L.map Prod.fst).Perm (v3rpc.levelDels (us.take k))) (hdc : v3rpc.delCount us < 2 ^ 63) :
    L.length + 1 < 2 ^ 63 := by
  have h1 := HL.length_eq
  rw [List.length_map] at h1
  have h2 := v3rpc.ci_levelDels_take_le us (k + 1)
  rw [v3rpc.ci_take_succ hu, v3rpc.ci_levelDels_append, List.length_append] at h2
  simp only [v3rpc.levelDels, List.length_cons, List.length_nil] at h2
  have := v3rpc.ci_levelDels_len_le us
  omega

/-- The spec's postcondition, as the hypothesis `wp_start` names `HΦ` (the loops' invariants
carry it, for their early returns). -/
def v3rpc.ciPost (us : List v3rpc.ReqOp) (Φ : val → IProp GF) : IProp GF :=
  iprop(∀ (m : Loc) (t err : GoInterface), (match v3rpc.ivCheck us with
      | some (puts, ds) => ⌜err = GoInterface.nil⌝ ∗
          (∃ M : GMap GoString Unit, m ↦$ M ∗ ⌜∀ k, (M !! k).isSome = true ↔ k ∈ puts⌝) ∗
          (∃ (tl : Loc) (L : List adt.Entry),
            ⌜t = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tl⌝ ∗
            adt.ownIvt tl L 1 ∗ ⌜(L.map Prod.fst).Perm ds⌝)
      | none => txn.errVarIs v3rpc.CheckErr.duplicateKey.var err) -∗
    Φ (PairV (PairV #m #t) #err))

/-- A nested transaction's entry of `nested` (the `nestedIntervals` value) with what it holds: its
two branches' maps (keys `putsThen`, `putsElse`) and trees (intervals `delsThen`, `delsElse`). -/
def v3rpc.ciNestOwn
    (x : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals × v3rpc.NestRes) :
    IProp GF :=
  iprop(∃ (MT ME : GMap GoString Unit) (tlT tlE : Loc) (LT LE : List adt.Entry),
    x.1.putsThen' ↦$ MT ∗ ⌜∀ k, (MT !! k).isSome = true ↔ k ∈ x.2.putsThen⌝ ∗
    x.1.putsElse' ↦$ ME ∗ ⌜∀ k, (ME !! k).isSome = true ↔ k ∈ x.2.putsElse⌝ ∗
    ⌜x.1.delsThen' =
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlT⌝ ∗
    adt.ownIvt tlT LT 1 ∗ ⌜(LT.map Prod.fst).Perm x.2.delsThen⌝ ∗
    ⌜x.1.delsElse' =
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlE⌝ ∗
    adt.ownIvt tlE LE 1 ∗ ⌜(LE.map Prod.fst).Perm x.2.delsElse⌝)

theorem v3rpc.ci_own_acc
    {vr : List (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals × v3rpc.NestRes)}
    {i : Nat} {x} (h : vr[i]? = some x) :
    ([∗list] y ∈ vr, v3rpc.ciNestOwn (GF := GF) y) ⊢
      v3rpc.ciNestOwn x ∗ (v3rpc.ciNestOwn x -∗ [∗list] y ∈ vr, v3rpc.ciNestOwn y) := by
  iintro H
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF)
    (Φ := fun _ y => v3rpc.ciNestOwn (GF := GF) y) h).1 $$ H with ⟨Hx, Hback⟩
  iframe Hx
  iintro Hx
  ihave H := Hback $$ %x Hx
  have hs : vr.set i x = vr := by
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact List.set_getElem_self hk
  rw [hs]
  iexact H

set_option hygiene false in
/-- The `putsElse` loop's `dels.Intersects(adt.NewStringAffinePoint(k))` and `puts[k] = struct{}{}`, after `puts[k]` absent and after `k` in `putsThen` (`hc0` either way). -/
local macro "else_point_check" : tactic => `(tactic| (
    wp_apply hPt
    wp_apply hInt $$ [$(frameH `Htl)] as Htl
    have hh0 : (!decide (adt.stab (key, key ++ [0#8]) L = [])) = v3rpc.hits ds key := by
      rw [← v3rpc.ci_hits_perm L ds key HL]
      by_cases h : adt.stab (key, key ++ [0#8]) L = [] <;> simp [v3rpc.pointIvl, h]
    rw [hh0]
    cases hh : v3rpc.hits ds key
    · wp_auto
      wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string mp M' key ()) $$ [$(frameH `Hmp)]
        as Hmp
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists _, _
      simp only [named]
      iframe
      ipureintro
      have hj1 : (j + 1).toNat = j.toNat + 1 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · intro x
        rw [hj1, mem_take_succ_iff Hkey, GMap.lookup_insert_is_Some, HM' x]
        by_cases hx : key = x
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      · intro x hx
        rw [hj1, mem_take_succ_iff Hkey] at hx
        rcases hx with hx | rfl
        · exact Hok x hx
        · rw [decide_eq_false hc0, hh]
    · wp_auto
      unfold forMapPostcondition
      iright; iright; iright; ileft
      iexists _
      isplitr
      · ipureintro; rfl
      iintro -
      wp_auto
      wp_for_post
      iunfold v3rpc.ciPost at HΦ
      iapply HΦ
      rw [v3rpc.ci_txn_step_fail Hnest.1 Hnest.2 hu hT hE
        (v3rpc.ci_nestStep_else_fail (r := ⟨pT, dT, pE, dE⟩) hkeyE (by simp [hh]))]
      iunfold txn.errVarIs
      simp only [v3rpc.CheckErr.var]
      iexists edup
      iframe Hdup
      ipureintro; rfl
  ))

-- (the reverse loop of the fork's a86c6b486 took the proof past the default budget)
set_option maxHeartbeats 600000 in
theorem v3rpc.checkIntervals.wp_proof
    (hNew : adt.NewIntervalTree.spec (GF := GF) (hG := hG))
    (hIvl : adt.NewStringAffineInterval.spec (GF := GF) (hG := hG))
    (hPt : adt.NewStringAffinePoint.spec (GF := GF) (hG := hG))
    (hIns : adt.intervalTree.Insert.spec (GF := GF) (hG := hG))
    (hInt : adt.intervalTree.Intersects.spec (GF := GF) (hG := hG))
    (hUnion : adt.intervalTree.Union.spec (GF := GF) (hG := hG)) :
    v3rpc.checkIntervals.spec (GF := GF) (hG := hG) := by
  intro sl ps us
  iloeb as IH generalizing %sl %ps %us
  wp_start as ⟨#Hsl, #Hps, #Hwire, %Hdc⟩
  ihave #Padt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.adt $$ []
  · iPkgInit
  wp_auto
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, -, -, #Hdup, -⟩, -, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at Hdup
  icases Hdup with ⟨%edup, #Hdup, #Sedup⟩
  wp_apply hNew as %tl Htl
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  ihave %Hlen := v3rpc.ci_reqOpsIs_len ps us $$ Hps
  ihave HI : iprop(∃ (n : w64) (q : Loc) (L : List adt.Entry),
      "i" ∷ i_ptr ↦ n ∗ "req" ∷ req_ptr ↦ q ∗ "Htl" ∷ adt.ownIvt tl L 1 ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝ ∗
      "%HL" ∷ ⌜(L.map Prod.fst).Perm (v3rpc.levelDels (us.take (sint.Z n).toNat))⌝) $$ [i req Htl]
  · iexists W64 0, _, []
    iframe i req Htl
    ipureintro
    refine ⟨⟨by decide, by have := Hsll.2; word⟩, ?_⟩
    simp [v3rpc.levelDels]
  wp_for HI
  wp_if_destruct
  · obtain ⟨p, hp⟩ : ∃ p, ps[(sint.Z n).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hsll; word)⟩
    obtain ⟨u, hu⟩ : ∃ u, us[(sint.Z n).toNat]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hsll; rw [← Hlen]; word)⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard p Hn.1 $$ [] as -
    · iframe Hsl; ipureintro; exact hp
    ihave #Hp := v3rpc.ci_reqOpsIs_get ps us _ p u hp hu $$ Hps
    ihave #Hw := v3rpc.ci_reqOpsWire_get ps us _ p u hp hu $$ Hwire
    cases u with
    | delete o =>
      iunfold v3rpc.reqOpIs at Hp
      icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw', #Hr⟩
      iunfold txn.deleteRangeRequestIs at Hr
      icases Hr with ⟨%Hrn, %ksl, %esl, %k, %e, %pk, #HK, #Hk, #HE, #He, #HPK, %Ho, -⟩
      iunfold v3rpc.reqOpWire at Hw
      ihave %Hwe := Hw $$ %w %r %esl HR Hw' HE
      ihave %Hel := ownSlice_len _ _ _ $$ He
      wp_auto
      simp only [Hrn, decide_false]
      wp_auto
      wp_if_destruct
      · wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hk] as -
        wp_apply hPt
        wp_apply hIns $$ [$Htl] as Htl
        · ipureintro; exact ci_ins_bound hu HL Hdc
        have hesl : esl = slice.nil := Hwe.resolve_right (fun h => h Hif)
        have hdel : v3rpc.delIvl o = (k, k ++ [W8 0]) := by
          subst Ho; simp [v3rpc.delIvl, txn.rangeEndOf, hesl, v3rpc.pointIvl]
        wp_for_post
        iframe
        iexists n + W64 1, p, _
        iframe
        ipureintro
        refine ⟨by constructor <;> word, ?_⟩
        rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, v3rpc.ci_take_succ hu,
          v3rpc.ci_levelDels_append]
        simp only [v3rpc.levelDels]
        rw [hdel]
        exact v3rpc.ci_insert_perm _ _ _ HL
      · have he : e ≠ [] := by
          intro h; subst h; apply Hif; simp at Hel; unfold sint.nat at Hel; word
        have hesl : esl ≠ slice.nil := by intro h; subst h; apply Hif; rfl
        -- (the fork's fix of etcd-io/etcd#22395) `if len(rangeEnd) == 1 && rangeEnd[0] == 0`: a
        -- from-key delete's interval is `[k, +∞)`
        wp_if_destruct
        · -- `len(rangeEnd) == 1`: the one byte
          have h1 : e.length = 1 := by rw [Hel.1, Hif]; rfl
          obtain ⟨b, rfl⟩ : ∃ b, e = [b] := by
            match e, h1 with
            | [b], _ => exact ⟨b, rfl⟩
          have hb : 0 ≤ sint.Z (W64 0 : w64) ∧ sint.Z (W64 0 : w64) < sint.Z esl.len := by
            rw [Hif]; decide
          simp only [hb, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index esl (sint.Z (W64 0 : w64)) [b] DFrac.discard b (by decide)
            $$ [$He] as -
          · ipureintro; rfl
          (try wp_auto)
          wp_if_destruct
          · -- `[0]`: the range end `nil`, the interval `[k, +∞)`
            have hdel : v3rpc.delIvl o = (k, []) := by
              subst Ho; simp [v3rpc.delIvl, txn.rangeEndOf, hesl]
            wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hk] as -
            wp_apply wp_bytes_to_string slice.nil ([] : List w8) DFrac.discard $$ [] as -
            · iapply ownSlice_nil
            wp_apply hIvl
            wp_apply hIns $$ [$Htl] as Htl
            · ipureintro; exact ci_ins_bound hu HL Hdc
            wp_for_post
            iframe
            iexists n + W64 1, p, _
            iframe
            ipureintro
            refine ⟨by constructor <;> word, ?_⟩
            rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, v3rpc.ci_take_succ hu,
              v3rpc.ci_levelDels_append]
            simp only [v3rpc.levelDels]
            rw [hdel]
            exact v3rpc.ci_insert_perm _ _ _ HL
          · -- another byte: the range end as it is
            have hne : [b] ≠ [W8 0] := fun h => Hif (by simpa using h)
            have hdel : v3rpc.delIvl o = (k, [b]) := by
              subst Ho; simp [v3rpc.delIvl, txn.rangeEndOf, hesl]; exact Hif
            wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hk] as -
            wp_apply wp_bytes_to_string esl [b] DFrac.discard $$ [$He] as -
            wp_apply hIvl
            wp_apply hIns $$ [$Htl] as Htl
            · ipureintro; exact ci_ins_bound hu HL Hdc
            wp_for_post
            iframe
            iexists n + W64 1, p, _
            iframe
            ipureintro
            refine ⟨by constructor <;> word, ?_⟩
            rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, v3rpc.ci_take_succ hu,
              v3rpc.ci_levelDels_append]
            simp only [v3rpc.levelDels]
            rw [hdel]
            exact v3rpc.ci_insert_perm _ _ _ HL
        · -- another length: the range end as it is
          have hne : e ≠ [W8 0] := by
            intro h; subst h; apply Hif
            have h2 := mvcc.W64_sint_nat esl.len Hel.2
            rw [← Hel.1] at h2
            rw [← h2]; rfl
          have hdel : v3rpc.delIvl o = (k, e) := by
            subst Ho; simp [v3rpc.delIvl, txn.rangeEndOf, hesl, he]; exact hne
          wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hk] as -
          wp_apply wp_bytes_to_string esl e DFrac.discard $$ [$He] as -
          wp_apply hIvl
          wp_apply hIns $$ [$Htl] as Htl
          · ipureintro; exact ci_ins_bound hu HL Hdc
          wp_for_post
          iframe
          iexists n + W64 1, p, _
          iframe
          ipureintro
          refine ⟨by constructor <;> word, ?_⟩
          rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, v3rpc.ci_take_succ hu,
            v3rpc.ci_levelDels_append]
          simp only [v3rpc.levelDels]
          rw [hdel]
          exact v3rpc.ci_insert_perm _ _ _ HL
    | txn _ _ _ | empty | range _ | put _ =>
      iunfold v3rpc.reqOpIs at Hp
      -- `empty` without the operation's `w` and `r`
      first | icases Hp with ⟨%Hpn, %w, %r, #HR, -⟩ | icases Hp with ⟨%Hpn, #HR⟩
      wp_auto
      wp_for_post
      iframe
      iexists n + W64 1, p, L
      iframe
      ipureintro
      refine ⟨by constructor <;> word, ?_⟩
      rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, v3rpc.ci_take_succ hu,
        v3rpc.ci_levelDels_append]
      simpa [v3rpc.levelDels] using HL
  · have hn : (sint.Z n).toNat = us.length := by
      rw [← Hlen, Hsll.1]; unfold sint.nat; word
    rw [hn, List.take_length] at HL
    try wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.StructType [])) as %mp Hmp
    ihave HI : iprop(∃ (n : w64) (q : Loc) (L : List adt.Entry) (M : GMap GoString Unit)
        (nest : List v3rpc.NestRes) (pts : List GoString) (ds : List adt.IvlS) (sn : GoSlice)
        (vr : List (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals × v3rpc.NestRes)),
        "i" ∷ i_ptr ↦ n ∗ "req" ∷ req_ptr ↦ q ∗ "Htl" ∷ adt.ownIvt tl L 1 ∗ "Hmp" ∷ mp ↦$ M ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝ ∗
        "%Hnest" ∷ ⌜v3rpc.ivNest (us.take (sint.Z n).toNat) = some nest ∧
          nest.foldl v3rpc.nestStep (some ([], v3rpc.levelDels us)) = some (pts, ds)⌝ ∗
        "%HL" ∷ ⌜(L.map Prod.fst).Perm ds⌝ ∗
        "%HM" ∷ ⌜∀ x, (M !! x).isSome = true ↔ x ∈ pts⌝ ∗
        "nested" ∷ nested_ptr ↦ sn ∗ "Hsn" ∷ sn ↦* (vr.map Prod.fst) ∗
        "Hcap" ∷ ownSliceCap go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals sn
          (DFrac.own 1) ∗
        "Hown" ∷ ([∗list] x ∈ vr, v3rpc.ciNestOwn x) ∗
        "%Hvr" ∷ ⌜vr.map Prod.snd = nest⌝) $$ [i req Htl Hmp nested]
    · ihave Hsn : (slice.nil ↦* ([] : List go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals)
          : IProp GF) $$ []
      · iapply ownSlice_nil
      ihave Hcap : ownSliceCap (GF := GF) go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals
          slice.nil (DFrac.own 1) $$ []
      · iapply ownSliceCap_nil
      ihave Hown : ([∗list] x ∈ ([] : List (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals ×
          v3rpc.NestRes)), v3rpc.ciNestOwn (GF := GF) x) $$ []
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
        iempintro
      rw [show (zero_val GoSlice) = slice.nil from rfl]
      iexists W64 0, _, L, ∅, [], [], v3rpc.levelDels us, slice.nil, []
      simp only [List.map_nil]
      iframe
      ipureintro
      refine ⟨⟨by decide, by have := Hsll.2; word⟩, ⟨by simp [v3rpc.ivNest], rfl⟩, HL, ?_⟩
      intro x; simp
    wp_for HI
    wp_if_destruct
    -- (the loop's condition stays `#(decide _) = #true` here; peel it)
    · replace Hif : sint.Z n < sint.Z sl.len :=
        Decidable.byContradiction fun h => false_neq_true (by simp [h] at Hif)
      obtain ⟨p, hp⟩ : ∃ p, ps[(sint.Z n).toNat]? = some p :=
        ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hsll; word)⟩
      obtain ⟨u, hu⟩ : ∃ u, us[(sint.Z n).toNat]? = some u :=
        ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hsll; rw [← Hlen]; word)⟩
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard p Hn.1 $$ [] as -
      · iframe Hsl; ipureintro; exact hp
      ihave #Hp := v3rpc.ci_reqOpsIs_get ps us _ p u hp hu $$ Hps
      ihave #Hw := v3rpc.ci_reqOpsWire_get ps us _ p u hp hu $$ Hwire
      cases u with
      | txn cs ts es =>
        iunfold v3rpc.reqOpIs at Hp
        icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw', %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #HC,
          #Hcsl, #Hcs, #HS, #Hssl, #Hss, #HF, #Hfsl, #Hfs⟩
        iunfold v3rpc.reqOpWire at Hw
        ihave ⟨#HwS, #HwF⟩ := Hw $$ %w %r %ssl %fsl %sps %fps HR Hw' HS Hssl HF Hfsl
        wp_auto
        have Hbd := v3rpc.ci_bound_at hu
        have Hbd' := v3rpc.ci_levelDels_take_le us (sint.Z n).toNat
        wp_apply IH $$ %ssl %sps %ts [] as %mT %tT %errT HT
        · iframe #; ipureintro; omega
        cases hT : v3rpc.ivCheck ts with
        | none =>
          dsimp only
          iunfold txn.errVarIs at HT
          icases HT with ⟨%e1, #He1, %Herr1⟩
          subst Herr1
          wp_auto
          wp_for_post
          iapply HΦ
          rw [v3rpc.ci_ivCheck_none_of_take (k := (sint.Z n).toNat + 1)
            (by rw [v3rpc.ci_take_succ hu]; exact v3rpc.ci_ivNest_snoc_txn_none (Or.inl hT))]
          iunfold txn.errVarIs
          iexists e1
          iframe He1
          ipureintro; rfl
        | some pdT =>
          obtain ⟨pT, dT⟩ := pdT
          icases HT with ⟨%HerrT, ⟨%MT, HmT, %HMT⟩, ⟨%tlT, %LT, %HtT, HtlT, %HLT⟩⟩
          subst HerrT HtT
          wp_auto
          wp_apply IH $$ %fsl %fps %es [] as %mE %tE %errE HE
          · iframe #; ipureintro; omega
          cases hE : v3rpc.ivCheck es with
          | none =>
            dsimp only
            iunfold txn.errVarIs at HE
            icases HE with ⟨%e1, #He1, %Herr1⟩
            subst Herr1
            wp_auto
            wp_for_post
            iapply HΦ
            rw [v3rpc.ci_ivCheck_none_of_take (k := (sint.Z n).toNat + 1)
              (by rw [v3rpc.ci_take_succ hu]; exact v3rpc.ci_ivNest_snoc_txn_none (Or.inr hE))]
            iunfold txn.errVarIs
            iexists e1
            iframe He1
            ipureintro; rfl
          | some pdE =>
            obtain ⟨pE, dE⟩ := pdE
            icases HE with ⟨%HerrE, ⟨%ME, HmE, %HME⟩, ⟨%tlE, %LE, %HtE, HtlE, %HLE⟩⟩
            subst HerrE HtE
            wp_auto
            wp_func_lits
            wp_bind (App (App (Val (map.forRange _ _)) _) _)
            iapply wp_map_for_range (K := GoString) (V := Unit) (fun (keys : List GoString) (j : Int) =>
                iprop(∃ (M' : GMap GoString Unit) (kv : GoString),
                "HΦ" ∷ v3rpc.ciPost us Φ ∗ "«$res0»" ∷ «$res0_ptr» ↦ zero_val GoMap ∗
                "«$res1»" ∷ «$res1_ptr» ↦ GoInterface.nil ∗ "«$res2»" ∷ «$res2_ptr» ↦ GoInterface.nil ∗
                "k" ∷ k_ptr ↦ kv ∗ "Hmp" ∷ mp ↦$ M' ∗
                "Htl" ∷ adt.ownIvt tl L 1 ∗ "dels" ∷ dels_ptr ↦
                  (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tl :
                    GoInterface) ∗
                "puts" ∷ puts_ptr ↦ mp ∗ "%Hj" ∷ ⌜0 ≤ j⌝ ∗
                "%HM'" ∷ ⌜∀ x, (M' !! x).isSome = true ↔ x ∈ pts ∨ x ∈ keys.take j.toNat⌝ ∗
                "%Hok" ∷ ⌜∀ x ∈ keys.take j.toNat, (decide (x ∈ pts) || v3rpc.hits ds x) = false⌝))
              $$ HmT
            iintro %keysT ⟨%HkT, %HklT, %HkndT⟩
            isplitl [HΦ «$res0» «$res1» «$res2» k Hmp Htl dels puts]
            · iexists M, _
              simp only [named]
              iframe «$res0» «$res1» «$res2» k Hmp Htl dels puts
              isplitl [HΦ]
              · iunfold v3rpc.ciPost; iexact HΦ
              ipureintro
              refine ⟨Int.le_refl _, ?_, ?_⟩
              · intro x; simp [HM x]
              · intro x hx; simp at hx
            isplitr
            · imodintro
              iintro %j %key %v ⟨%Hkey, %Hv⟩ HP
              iNamed HP
              wp_auto
              have hkeyT : key ∈ pT := (HMT key).1 (by rw [Hv]; rfl)
              have hkeyM : key ∈ keysT := List.mem_of_getElem? Hkey
              have hnt : key ∉ keysT.take j.toNat := not_mem_take_of_nodup HkndT Hkey
              wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) mp M'
                key (DFrac.own 1)) $$ [$Hmp] as Hmp
              cases hk : (M' !! key).isSome
              · simp only [Bool.false_eq_true, decide_false]
                wp_auto
                wp_apply hPt
                wp_apply hInt $$ [$Htl] as Htl
                have hh0 : (!decide (adt.stab (key, key ++ [0#8]) L = [])) = v3rpc.hits ds key := by
                  rw [← v3rpc.ci_hits_perm L ds key HL]
                  by_cases h : adt.stab (key, key ++ [0#8]) L = [] <;> simp [v3rpc.pointIvl, h]
                rw [hh0]
                have hkp : key ∉ pts := fun h => by
                  rw [(HM' key).2 (Or.inl h)] at hk; cases hk
                cases hh : v3rpc.hits ds key
                · wp_auto
                  wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string mp M' key ()) $$ [$Hmp]
                    as Hmp
                  unfold forMapPostcondition
                  iright; ileft
                  isplitr
                  · ipureintro; rfl
                  iexists _, _
                  simp only [named]
                  iframe
                  ipureintro
                  have hj1 : (j + 1).toNat = j.toNat + 1 := by omega
                  refine ⟨by omega, ?_, ?_⟩
                  · intro x
                    rw [hj1, mem_take_succ_iff Hkey, GMap.lookup_insert_is_Some, HM' x]
                    by_cases hx : key = x
                    · subst hx; simp
                    · simp [hx, Ne.symm hx]
                  · intro x hx
                    rw [hj1, mem_take_succ_iff Hkey] at hx
                    rcases hx with hx | rfl
                    · exact Hok x hx
                    · simp [hkp, hh]
                · wp_auto
                  unfold forMapPostcondition
                  iright; iright; iright; ileft
                  iexists _
                  isplitr
                  · ipureintro; rfl
                  iintro -
                  wp_auto
                  wp_for_post
                  iunfold v3rpc.ciPost at HΦ
                  iapply HΦ
                  rw [v3rpc.ci_txn_step_fail Hnest.1 Hnest.2 hu hT hE
                    (v3rpc.ci_nestStep_then_fail (r := ⟨pT, dT, pE, dE⟩) hkeyT (by simp [hh]))]
                  iunfold txn.errVarIs
                  simp only [v3rpc.CheckErr.var]
                  iexists edup
                  iframe Hdup
                  ipureintro; rfl
              · simp only [_root_.decide_true]
                wp_auto
                unfold forMapPostcondition
                iright; iright; iright; ileft
                iexists _
                isplitr
                · ipureintro; rfl
                iintro -
                wp_auto
                wp_for_post
                iunfold v3rpc.ciPost at HΦ
                iapply HΦ
                rw [v3rpc.ci_txn_step_fail Hnest.1 Hnest.2 hu hT hE
                  (v3rpc.ci_nestStep_then_fail (r := ⟨pT, dT, pE, dE⟩) hkeyT (by have := (HM' key).1 hk; simp [this.resolve_right hnt]))]
                iunfold txn.errVarIs
                simp only [v3rpc.CheckErr.var]
                iexists edup
                iframe Hdup
                ipureintro; rfl
            iintro HP HmT
            iNamed HP
            irename k => kold
            rw [show (↑(GMap.size MT) : Int).toNat = keysT.length by omega, List.take_length] at HM' Hok
            have HM1' : ∀ x, (M' !! x).isSome = true ↔ x ∈ pts ∨ x ∈ pT := by
              intro x; rw [HM' x, HkT x, HMT x]
            have Hok1' : ∀ x ∈ pT, (decide (x ∈ pts) || v3rpc.hits ds x) = false := by
              intro x hx; exact Hok x ((HkT x).2 ((HMT x).2 hx))
            clear HM' Hok
            wp_auto
            wp_func_lits
            wp_bind (App (App (Val (map.forRange _ _)) _) _)
            iapply wp_map_for_range (K := GoString) (V := Unit) (fun (keys : List GoString) (j : Int) =>
                iprop(∃ (M' : GMap GoString Unit) (kv : GoString),
                "HΦ" ∷ v3rpc.ciPost us Φ ∗ "«$res0»" ∷ «$res0_ptr» ↦ zero_val GoMap ∗
                "«$res1»" ∷ «$res1_ptr» ↦ GoInterface.nil ∗ "«$res2»" ∷ «$res2_ptr» ↦ GoInterface.nil ∗
                "k" ∷ k_ptr ↦ kv ∗ "Hmp" ∷ mp ↦$ M' ∗
                "Htl" ∷ adt.ownIvt tl L 1 ∗ "dels" ∷ dels_ptr ↦
                  (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tl :
                    GoInterface) ∗
                "puts" ∷ puts_ptr ↦ mp ∗ "HmT" ∷ mT ↦$ MT ∗ "putsThen" ∷ putsThen_ptr ↦ mT ∗
                "%Hj" ∷ ⌜0 ≤ j⌝ ∗
                "%HM'" ∷ ⌜∀ x, (M' !! x).isSome = true ↔ x ∈ pts ∨ x ∈ pT ∨ x ∈ keys.take j.toNat⌝ ∗
                "%Hok" ∷ ⌜∀ x ∈ keys.take j.toNat,
                  (decide (x ∈ pts ++ pT ∧ x ∉ pT) || v3rpc.hits ds x) = false⌝))
              $$ HmE
            iintro %keysE ⟨%HkE, %HklE, %HkndE⟩
            isplitl [HΦ «$res0» «$res1» «$res2» k Hmp Htl dels puts HmT putsThen]
            · iexists M', _
              simp only [named]
              iframe
              ipureintro
              refine ⟨Int.le_refl _, ?_, ?_⟩
              · intro x; simp [HM1' x]
              · intro x hx; simp at hx
            isplitr
            · imodintro
              iintro %j %key %v ⟨%Hkey, %Hv⟩ HP
              iNamed HP
              wp_auto
              have hkeyE : key ∈ pE := (HME key).1 (by rw [Hv]; rfl)
              have hnt : key ∉ keysE.take j.toNat := not_mem_take_of_nodup HkndE Hkey
              wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) mp M'
                key (DFrac.own 1)) $$ [$Hmp] as Hmp
              cases hk : (M' !! key).isSome
              · simp only [Bool.false_eq_true, decide_false]
                wp_auto
                have hc0 : ¬ (key ∈ pts ++ pT ∧ key ∉ pT) := by
                  rintro ⟨h1, -⟩
                  have h1' : key ∈ pts ∨ key ∈ pT ∨ key ∈ keysE.take j.toNat := by
                    rcases List.mem_append.1 h1 with h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                  rw [(HM' key).2 h1'] at hk; cases hk
                else_point_check
              · simp only [_root_.decide_true]
                wp_auto
                wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) mT MT
                  key (DFrac.own 1)) $$ [$HmT] as HmT
                cases hs : (MT !! key).isSome
                · simp only [Bool.false_eq_true, decide_false]
                  wp_auto
                  have h2 : key ∉ pT := fun h => by rw [(HMT key).2 h] at hs; cases hs
                  have hb : (decide (key ∈ pts ++ pT ∧ key ∉ pT) || v3rpc.hits ds key) = true := by
                    have h1 := (HM' key).1 hk
                    have h3 : key ∈ pts := by
                      rcases h1 with h | h | h
                      · exact h
                      · exact absurd h h2
                      · exact absurd h hnt
                    simp [h2, h3]
                  unfold forMapPostcondition
                  iright; iright; iright; ileft
                  iexists _
                  isplitr
                  · ipureintro; rfl
                  iintro -
                  wp_auto
                  wp_for_post
                  iunfold v3rpc.ciPost at HΦ
                  iapply HΦ
                  rw [v3rpc.ci_txn_step_fail Hnest.1 Hnest.2 hu hT hE
                    (v3rpc.ci_nestStep_else_fail (r := ⟨pT, dT, pE, dE⟩) hkeyE hb)]
                  iunfold txn.errVarIs
                  simp only [v3rpc.CheckErr.var]
                  iexists edup
                  iframe Hdup
                  ipureintro; rfl
                · simp only [_root_.decide_true]
                  wp_auto
                  have hc0 : ¬ (key ∈ pts ++ pT ∧ key ∉ pT) := fun h => h.2 ((HMT key).1 hs)
                  else_point_check
            iintro HP HmE
            iNamed HP
            rw [show (↑(GMap.size ME) : Int).toNat = keysE.length by omega, List.take_length] at HM' Hok
            have HM2 : ∀ x, (M' !! x).isSome = true ↔ x ∈ pts ∨ x ∈ pT ∨ x ∈ pE := by
              intro x; rw [HM' x, HkE x, HME x]
            have Hok2 : ∀ x ∈ pE, (decide (x ∈ pts ++ pT ∧ x ∉ pT) || v3rpc.hits ds x) = false := by
              intro x hx; exact Hok x ((HkE x).2 ((HME x).2 hx))
            obtain ⟨pts', hstep, hmem⟩ := v3rpc.ci_nestStep_ok (r := ⟨pT, dT, pE, dE⟩) Hok1' Hok2
            wp_auto
            have Hfb := v3rpc.ci_nest_fold_bound _ _ _ _ _ _ Hnest.1 Hnest.2
            have HbT := v3rpc.ci_ivCheck_len hT
            have HbE := v3rpc.ci_ivCheck_len hE
            have HlL := HL.length_eq
            have HlT := HLT.length_eq
            have HlE := HLE.length_eq
            simp only [List.length_map] at HlL HlT HlE
            have HlU := v3rpc.ci_unionSel_len_le dT
            wp_apply hIvl
            wp_apply hUnion $$ [$Htl $HtlT] as ⟨%zs1, %Hz1, Htl, HtlT⟩
            · ipureintro; exact ⟨by omega, Or.inr ⟨by decide, Or.inl rfl⟩⟩
            have HL1 := v3rpc.ci_union_perm L LT zs1 ds dT HL HLT Hz1
            have HlL1 := HL1.length_eq
            simp only [List.length_map, List.length_append] at HlL1
            wp_apply hIvl
            wp_apply hUnion $$ [$Htl $HtlE] as ⟨%zs2, %Hz2, Htl, HtlE⟩
            · ipureintro; exact ⟨by omega, Or.inr ⟨by decide, Or.inl rfl⟩⟩
            have HL2 := v3rpc.ci_union_perm _ LE zs2 _ dE HL1 HLE Hz2
            obtain ⟨Hn1, Hn2⟩ := v3rpc.ci_txn_step_ok Hnest.1 Hnest.2 hu hT hE hstep
            iunfold v3rpc.ciPost at HΦ
            -- `nested = append(nested, nestedIntervals{...})`: the entry keeps the branches' maps
            -- and trees
            try wp_auto
            wp_apply wp_slice_literal (V := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.nestedIntervals)
              [⟨mT, mE, interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlT,
                interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlE⟩]
            isplitr
            · ipureintro; rfl
            iintro %sl1 ⟨Hsl1, -⟩
            wp_apply wp_slice_append $$ [$Hsn $Hcap $Hsl1] as %sn' ⟨Hsn, Hcap, -⟩
            ihave Hx : v3rpc.ciNestOwn (GF := GF)
                (⟨mT, mE, interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlT,
                  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlE⟩,
                  ⟨pT, dT, pE, dE⟩) $$ [HmT HmE HtlT HtlE]
            · iunfold v3rpc.ciNestOwn
              iexists MT, ME, tlT, tlE, LT, LE
              iframe HmT HmE HtlT HtlE
              ipureintro
              exact ⟨HMT, HME, rfl, HLT, rfl, HLE⟩
            ihave Hown := (BigSepL.bigSepL_snoc (PROP := IProp GF)
              (Φ := fun _ y => v3rpc.ciNestOwn (GF := GF) y)).2 $$ [Hown Hx]
            · isplitl [Hown]
              · iexact Hown
              · iexact Hx
            try wp_auto
            wp_for_post
            iframe
            iexists n + W64 1, p, _, M', nest ++ [⟨pT, dT, pE, dE⟩], pts', ds ++ v3rpc.unionSel dT ++ v3rpc.unionSel dE, sn',
              vr ++ [(⟨mT, mE, interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlT,
                interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlE⟩,
                ⟨pT, dT, pE, dE⟩)]
            simp only [List.map_append, List.map_cons, List.map_nil]
            iframe
            ipureintro
            refine ⟨by constructor <;> word, ?_, HL2, ?_, by simp [Hvr]⟩
            · rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word]
              exact ⟨Hn1, Hn2⟩
            · intro x; rw [HM2 x, hmem x]
      | delete _ | empty | range _ | put _ =>
        iunfold v3rpc.reqOpIs at Hp
        -- `empty` without the operation's `w` and `r`
        first | icases Hp with ⟨%Hpn, %w, %r, #HR, -⟩ | icases Hp with ⟨%Hpn, #HR⟩
        wp_auto
        wp_for_post
        iframe
        iexists n + W64 1, p, L, M, nest, pts, ds, sn, vr
        iframe
        ipureintro
        refine ⟨by constructor <;> word, ?_, HL, HM, Hvr⟩
        rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, v3rpc.ci_take_succ hu,
          v3rpc.ci_ivNest_snoc_other (by intro _ _ _ h; cases h)]
        exact Hnest
    · replace Hif : ¬ sint.Z n < sint.Z sl.len := fun h => Hif (by simp [h])
      have hn : (sint.Z n).toNat = us.length := by
        rw [← Hlen, Hsll.1]; unfold sint.nat; word
      rw [hn, List.take_length] at Hnest
      obtain ⟨Hnest1, Hnest2⟩ := Hnest
      clear Hif Hn hn
      try wp_auto
      -- the reverse loop (the fork's a86c6b486): each nested transaction's puts against the
      -- deletes of the nested transactions after it
      ihave %Hsnl := ownSlice_len _ _ _ $$ Hsn
      have Hvl : vr.length = nest.length := by rw [← Hvr, List.length_map]
      have Hns := v3rpc.ci_nestSize_le us nest Hnest1
      wp_apply hNew as %tlL HtlL
      try wp_auto
      ihave HR : iprop(∃ (j : w64) (LL : List adt.Entry) (lds : List adt.IvlS),
          "i" ∷ i_ptr ↦ j ∗ "HtlL" ∷ adt.ownIvt tlL LL 1 ∗
          "%Hj" ∷ ⌜-1 ≤ sint.Z j ∧ sint.Z j < vr.length⌝ ∗
          "%Hrev" ∷ ⌜(nest.drop (sint.Z j + 1).toNat).foldr v3rpc.revStep (some []) = some lds⌝ ∗
          "%HLL" ∷ ⌜(LL.map Prod.fst).Perm lds⌝ ∗
          "%Hlds" ∷ ⌜lds.length ≤ v3rpc.ciNestSize (nest.drop (sint.Z j + 1).toNat)⌝) $$ [i HtlL]
      · iexists sn.len - W64 1, [], []
        iframe
        ipureintro
        have hl : sint.Z (sn.len - W64 1) = (vr.length : Int) - 1 := by
          have := Hsnl.1; rw [List.length_map] at this; unfold sint.nat at this; word
        have hd : (sint.Z (sn.len - W64 1) + 1).toNat = nest.length := by omega
        rw [hd, List.drop_length]
        exact ⟨by omega, rfl, List.Perm.refl _, by simp⟩
      wp_for HR
      wp_if_destruct
      · have Hj0 : 0 ≤ sint.Z j := by
          have : sint.Z (W64 0) = 0 := by word
          omega
        have hjl : (sint.Z j).toNat < vr.length := by omega
        obtain ⟨⟨⟨mT, mE, iT, iE⟩, r⟩, hx⟩ : ∃ x, vr[(sint.Z j).toNat]? = some x :=
          ⟨_, List.getElem?_eq_getElem hjl⟩
        have hr : nest[(sint.Z j).toNat]? = some r := by
          rw [← Hvr, List.getElem?_map, hx]; rfl
        have hxs : (vr.map Prod.fst)[(sint.Z j).toNat]? = some ⟨mT, mE, iT, iE⟩ := by
          rw [List.getElem?_map, hx]; rfl
        have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sn.len := by
          refine ⟨Hj0, ?_⟩
          have h1 := Hsnl.1; have h2 := Hsnl.2; rw [List.length_map] at h1; unfold sint.nat at h1; word
        simp only [Hbnd, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sn (sint.Z j) (vr.map Prod.fst) (DFrac.own 1) _ Hj0 $$ [$Hsn] as Hsn
        · ipureintro; exact hxs
        ihave ⟨Hx, Hback⟩ := v3rpc.ci_own_acc hx $$ Hown
        iunfold v3rpc.ciNestOwn at Hx
        icases Hx with ⟨%MT, %ME, %tlT, %tlE, %LT, %LE, HmT, %HMT, HmE, %HME, %HdT, HtlT, %HLT, %HdE,
          HtlE, %HLE⟩
        simp only at HMT HME HdT HLT HdE HLE
        subst HdT HdE
        have hd : nest.drop (sint.Z j).toNat = r :: nest.drop (sint.Z j + 1).toNat := by
          rw [show (sint.Z j + 1).toNat = (sint.Z j).toNat + 1 by omega]; exact v3rpc.ci_drop_cons hr
        have Hsz := v3rpc.ci_nestSize_drop_le nest (sint.Z j).toNat
        rw [hd] at Hsz
        simp only [v3rpc.ciNestSize] at Hsz
        have HlLL := HLL.length_eq
        have HlT := HLT.length_eq
        have HlE := HLE.length_eq
        simp only [List.length_map] at HlLL HlT HlE
        try wp_auto
        wp_func_lits
        wp_bind (App (App (Val (map.forRange _ _)) _) _)
        iapply wp_map_for_range (K := GoString) (V := Unit) (fun (keys : List GoString) (kk : Int) =>
            iprop(∃ (kv : GoString),
            "HΦ" ∷ v3rpc.ciPost us Φ ∗ "«$res0»" ∷ «$res0_ptr» ↦ zero_val GoMap ∗
            "«$res1»" ∷ «$res1_ptr» ↦ GoInterface.nil ∗ "«$res2»" ∷ «$res2_ptr» ↦ GoInterface.nil ∗
            "k" ∷ k_ptr ↦ kv ∗ "HtlL" ∷ adt.ownIvt tlL LL 1 ∗
            "later" ∷ later_ptr ↦
              (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlL :
                GoInterface) ∗
            "dels" ∷ dels_ptr ↦
              (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tl :
                GoInterface) ∗
            "%Hk" ∷ ⌜0 ≤ kk⌝ ∗
            "%Hok" ∷ ⌜∀ x ∈ keys.take kk.toNat, v3rpc.hits lds x = false⌝))
          $$ HmT
        iintro %keysT ⟨%HkT, %HklT, %HkndT⟩
        isplitl [HΦ «$res0» «$res1» «$res2» k HtlL later dels]
        · iexists _
          simp only [named]
          iframe «$res0» «$res1» «$res2» k HtlL later dels
          isplitl [HΦ]
          · iunfold v3rpc.ciPost; iexact HΦ
          ipureintro
          refine ⟨Int.le_refl _, ?_⟩
          intro x hx; simp at hx
        isplitr
        · imodintro
          iintro %jj %key %v ⟨%Hkey, %Hv⟩ HP
          iNamed HP
          wp_auto
          have hkey : key ∈ r.putsThen := (HMT key).1 (by rw [Hv]; rfl)
          wp_apply hPt
          wp_apply hInt $$ [$HtlL] as HtlL
          have hh0 : (!decide (adt.stab (key, key ++ [0#8]) LL = [])) = v3rpc.hits lds key := by
            rw [← v3rpc.ci_hits_perm LL lds key HLL]
            by_cases h : adt.stab (key, key ++ [0#8]) LL = [] <;> simp [v3rpc.pointIvl, h]
          rw [hh0]
          cases hh : v3rpc.hits lds key
          · wp_auto
            unfold forMapPostcondition
            iright; ileft
            isplitr
            · ipureintro; rfl
            iexists _
            simp only [named]
            iframe
            ipureintro
            have hj1 : (jj + 1).toNat = jj.toNat + 1 := by omega
            refine ⟨by omega, ?_⟩
            intro x hx
            rw [hj1, mem_take_succ_iff Hkey] at hx
            rcases hx with hx | rfl
            · exact Hok x hx
            · exact hh
          · wp_auto
            unfold forMapPostcondition
            iright; iright; iright; ileft
            iexists _
            isplitr
            · ipureintro; rfl
            iintro -
            wp_auto
            wp_for_post
            iunfold v3rpc.ciPost at HΦ
            iapply HΦ
            rw [v3rpc.ci_ivCheck_none_of_rev Hnest1 (v3rpc.ci_revOk_false_of_drop (i := (sint.Z j).toNat)
              (by rw [hd, List.foldr_cons, Hrev]; exact v3rpc.ci_revStep_then_fail hkey hh))]
            iunfold txn.errVarIs
            simp only [v3rpc.CheckErr.var]
            iexists edup
            iframe Hdup
            ipureintro; rfl
        iintro HP HmT
        iNamed HP
        rw [show (↑(GMap.size MT) : Int).toNat = keysT.length by omega, List.take_length] at Hok
        have HokT : ∀ x ∈ r.putsThen, v3rpc.hits lds x = false :=
          fun x hx => Hok x ((HkT x).2 ((HMT x).2 hx))
        clear Hok
        irename k => kold
        try wp_auto
        wp_func_lits
        wp_bind (App (App (Val (map.forRange _ _)) _) _)
        iapply wp_map_for_range (K := GoString) (V := Unit) (fun (keys : List GoString) (kk : Int) =>
            iprop(∃ (kv : GoString),
            "HΦ" ∷ v3rpc.ciPost us Φ ∗ "«$res0»" ∷ «$res0_ptr» ↦ zero_val GoMap ∗
            "«$res1»" ∷ «$res1_ptr» ↦ GoInterface.nil ∗ "«$res2»" ∷ «$res2_ptr» ↦ GoInterface.nil ∗
            "k" ∷ k_ptr ↦ kv ∗ "HtlL" ∷ adt.ownIvt tlL LL 1 ∗
            "later" ∷ later_ptr ↦
              (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tlL :
                GoInterface) ∗
            "dels" ∷ dels_ptr ↦
              (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.adt.intervalTree.ty) #tl :
                GoInterface) ∗
            "%Hk" ∷ ⌜0 ≤ kk⌝ ∗
            "%Hok" ∷ ⌜∀ x ∈ keys.take kk.toNat, v3rpc.hits lds x = false⌝))
          $$ HmE
        iintro %keysE ⟨%HkE, %HklE, %HkndE⟩
        isplitl [HΦ «$res0» «$res1» «$res2» k HtlL later dels]
        · iexists _
          simp only [named]
          iframe «$res0» «$res1» «$res2» k HtlL later dels
          isplitl [HΦ]
          · iexact HΦ
          ipureintro
          refine ⟨Int.le_refl _, ?_⟩
          intro x hx; simp at hx
        isplitr
        · imodintro
          iintro %jj %key %v ⟨%Hkey, %Hv⟩ HP
          iNamed HP
          wp_auto
          have hkey : key ∈ r.putsElse := (HME key).1 (by rw [Hv]; rfl)
          wp_apply hPt
          wp_apply hInt $$ [$HtlL] as HtlL
          have hh0 : (!decide (adt.stab (key, key ++ [0#8]) LL = [])) = v3rpc.hits lds key := by
            rw [← v3rpc.ci_hits_perm LL lds key HLL]
            by_cases h : adt.stab (key, key ++ [0#8]) LL = [] <;> simp [v3rpc.pointIvl, h]
          rw [hh0]
          cases hh : v3rpc.hits lds key
          · wp_auto
            unfold forMapPostcondition
            iright; ileft
            isplitr
            · ipureintro; rfl
            iexists _
            simp only [named]
            iframe
            ipureintro
            have hj1 : (jj + 1).toNat = jj.toNat + 1 := by omega
            refine ⟨by omega, ?_⟩
            intro x hx
            rw [hj1, mem_take_succ_iff Hkey] at hx
            rcases hx with hx | rfl
            · exact Hok x hx
            · exact hh
          · wp_auto
            unfold forMapPostcondition
            iright; iright; iright; ileft
            iexists _
            isplitr
            · ipureintro; rfl
            iintro -
            wp_auto
            wp_for_post
            iunfold v3rpc.ciPost at HΦ
            iapply HΦ
            rw [v3rpc.ci_ivCheck_none_of_rev Hnest1 (v3rpc.ci_revOk_false_of_drop (i := (sint.Z j).toNat)
              (by rw [hd, List.foldr_cons, Hrev]; exact v3rpc.ci_revStep_else_fail hkey hh))]
            iunfold txn.errVarIs
            simp only [v3rpc.CheckErr.var]
            iexists edup
            iframe Hdup
            ipureintro; rfl
        iintro HP HmE
        iNamed HP
        rw [show (↑(GMap.size ME) : Int).toNat = keysE.length by omega, List.take_length] at Hok
        have HokE : ∀ x ∈ r.putsElse, v3rpc.hits lds x = false :=
          fun x hx => Hok x ((HkE x).2 ((HME x).2 hx))
        clear Hok
        have HlU1 := v3rpc.ci_unionSel_len_le r.delsThen
        have HlU2 := v3rpc.ci_unionSel_len_le r.delsElse
        try wp_auto
        wp_apply hIvl
        wp_apply hUnion $$ [$HtlL $HtlT] as ⟨%zs1, %Hz1, HtlL, HtlT⟩
        · ipureintro; exact ⟨by omega, Or.inr ⟨by decide, Or.inl rfl⟩⟩
        have HL1 := v3rpc.ci_union_perm LL LT zs1 lds r.delsThen HLL HLT Hz1
        have HlL1 := HL1.length_eq
        simp only [List.length_map, List.length_append] at HlL1
        wp_apply hIvl
        wp_apply hUnion $$ [$HtlL $HtlE] as ⟨%zs2, %Hz2, HtlL, HtlE⟩
        · ipureintro; exact ⟨by omega, Or.inr ⟨by decide, Or.inl rfl⟩⟩
        have HL2 := v3rpc.ci_union_perm _ LE zs2 _ r.delsElse HL1 HLE Hz2
        ihave Hown := Hback $$ [HmT HmE HtlT HtlE]
        · iunfold v3rpc.ciNestOwn
          iexists MT, ME, tlT, tlE, LT, LE
          iframe HmT HmE HtlT HtlE
          ipureintro
          exact ⟨HMT, HME, rfl, HLT, rfl, HLE⟩
        iunfold v3rpc.ciPost at HΦ
        try wp_auto
        wp_for_post
        iframe
        iexists j - W64 1, _, lds ++ v3rpc.unionSel r.delsThen ++ v3rpc.unionSel r.delsElse
        iframe
        ipureintro
        have hj' : (sint.Z (j - W64 1) + 1).toNat = (sint.Z j).toNat := by word
        rw [hj', hd, List.foldr_cons, Hrev, v3rpc.ci_revStep_ok HokT HokE]
        refine ⟨⟨by word, by word⟩, rfl, HL2, ?_⟩
        simp only [List.length_append, v3rpc.ciNestSize]
        omega
      have Hjm : sint.Z j = -1 := by
        have : sint.Z (W64 0) = 0 := by word
        omega
      have Hrevok : v3rpc.revOk nest = true := by
        unfold v3rpc.revOk
        rw [show (sint.Z j + 1).toNat = 0 by omega, List.drop_zero] at Hrev
        rw [Hrev]; rfl
      clear Hif Hj Hrev HLL Hlds
      -- (the reverse loop's resources: not needed by the last loop, whose frame they would weigh on)
      iclear Hown Hsn Hcap HtlL
      ihave HI : iprop(∃ (n : w64) (q : Loc) (M : GMap GoString Unit) (pts' : List GoString),
          "i" ∷ i_ptr ↦ n ∗ "req" ∷ req_ptr ↦ q ∗ "Htl" ∷ adt.ownIvt tl L 1 ∗ "Hmp" ∷ mp ↦$ M ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝ ∗
          "%Hpre" ∷ ⌜(v3rpc.levelPuts (us.take (sint.Z n).toNat)).foldl v3rpc.putStep
            (some (pts, ds)) = some (pts', ds)⌝ ∗
          "%HM" ∷ ⌜∀ x, (M !! x).isSome = true ↔ x ∈ pts'⌝) $$ [i req Htl Hmp]
      · iexists W64 0, _, M, pts
        iframe i req Htl Hmp
        ipureintro
        exact ⟨⟨by decide, by have := Hsll.2; word⟩, by simp [v3rpc.levelPuts], HM⟩
      clear HM
      wp_for HI
      wp_if_destruct
      -- (the loop's condition stays `#(decide _) = #true` here; peel it)
      · replace Hif : sint.Z n < sint.Z sl.len :=
          Decidable.byContradiction fun h => false_neq_true (by simp [h] at Hif)
        obtain ⟨p, hp⟩ : ∃ p, ps[(sint.Z n).toNat]? = some p :=
          ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hsll; word)⟩
        obtain ⟨u, hu⟩ : ∃ u, us[(sint.Z n).toNat]? = some u :=
          ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hsll; rw [← Hlen]; word)⟩
        have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
        simp only [Hbnd, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard p Hn.1 $$ [] as -
        · iframe Hsl; ipureintro; exact hp
        ihave #Hp := v3rpc.ci_reqOpsIs_get ps us _ p u hp hu $$ Hps
        cases u with
        | put o =>
          iunfold v3rpc.reqOpIs at Hp
          icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw', #Hr⟩
          iunfold txn.putRequestIs at Hr
          icases Hr with ⟨%Hrn, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #HK, #Hk, -, -, -, -, -, -, -, %Hpk, -⟩
          wp_auto
          simp only [Hrn, decide_false]
          wp_auto
          wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hk] as -
          wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) mp M k
            (DFrac.own 1)) $$ [$Hmp] as Hmp
          have hok : o.key = k := by subst Hpk; rfl
          cases hk : (M !! k).isSome
          · simp only [Bool.false_eq_true, decide_false]
            wp_auto
            wp_apply hPt
            wp_apply hInt $$ [$Htl] as Htl
            have hh0 : (!decide (adt.stab (k, k ++ [0#8]) L = [])) = v3rpc.hits ds k := by
              rw [← v3rpc.ci_hits_perm L ds k HL]
              by_cases h : adt.stab (k, k ++ [0#8]) L = [] <;> simp [v3rpc.pointIvl, h]
            rw [hh0]
            have hk' : k ∉ pts' := fun h => by rw [(HM k).2 h] at hk; cases hk
            cases hh : v3rpc.hits ds k
            · wp_auto
              wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string mp M k ()) $$ [$Hmp] as Hmp
              wp_for_post
              iframe
              iexists n + W64 1, p, _, pts' ++ [k]
              iframe
              ipureintro
              refine ⟨by constructor <;> word, ?_, v3rpc.ci_insert_keys HM k⟩
              rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word, ← hok]
              exact v3rpc.ci_put_good hu Hpre (by rw [hok]; simp [hk', hh])
            · wp_auto
              wp_for_post
              iapply HΦ
              rw [v3rpc.ci_ivCheck_put_bad Hnest1 Hnest2 hu Hpre (by rw [hok]; simp [hh])]
              iunfold txn.errVarIs
              simp only [v3rpc.CheckErr.var]
              iexists edup
              iframe Hdup
              ipureintro; rfl
          · simp only [_root_.decide_true]
            wp_auto
            wp_for_post
            iapply HΦ
            rw [v3rpc.ci_ivCheck_put_bad Hnest1 Hnest2 hu Hpre (by rw [hok]; simp [(HM k).1 hk])]
            iunfold txn.errVarIs
            simp only [v3rpc.CheckErr.var]
            iexists edup
            iframe Hdup
            ipureintro; rfl
        | delete _ | empty | range _ | txn _ _ _ =>
          iunfold v3rpc.reqOpIs at Hp
          -- `empty` without the operation's `w` and `r`
          first | icases Hp with ⟨%Hpn, %w, %r, #HR, -⟩ | icases Hp with ⟨%Hpn, #HR⟩
          wp_auto
          wp_for_post
          iframe
          iexists n + W64 1, p, M, pts'
          iframe
          ipureintro
          refine ⟨by constructor <;> word, ?_, HM⟩
          rw [show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 by word,
            v3rpc.ci_put_other hu (by intro _ h; cases h)]
          exact Hpre
      · replace Hif : ¬ sint.Z n < sint.Z sl.len := fun h => Hif (by simp [h])
        iapply HΦ
        have hn : (sint.Z n).toNat = us.length := by
          rw [← Hlen, Hsll.1]; unfold sint.nat; word
        rw [hn, List.take_length] at Hpre
        have hc : v3rpc.ivCheck us = some (pts', ds) := by
          unfold v3rpc.ivCheck; rw [Hnest1]; simp only [Option.bind_some]
          rw [v3rpc.ivFinish_of_revOk Hrevok, Hnest2]; exact Hpre
        rw [hc]
        dsimp only
        isplitr
        · ipureintro; rfl
        isplitl [Hmp]
        · iexists M; iframe Hmp; ipureintro; exact HM
        iexists tl, L
        iframe Htl
        ipureintro; exact ⟨rfl, HL⟩

end proof

end EtcdGrove
end Perennial
