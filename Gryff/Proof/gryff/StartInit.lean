/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/StartInit.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

The start's initial state of Gryff's invariant (U6): the initial maps and the pure facts
(`invFacts_init`, `connFacts_init`, `opsJoin_init`); stage 2's initial maps (`preds0`,
`budget0`, `cur0`, `claims0`).
-/
module

public import Gryff.Proof.gryff.Proto.InvDefs
public import Gryff.Proof.gryff.Proto.TagOrder
public import Gryff.Proof.gryff.Model.GrN

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.gryff

open proto

theorem foldr_insert_lookup {K V : Type} [DecidableEq K] (f : K → V) :
    ∀ (L : List K) (k : K), (L.foldr (fun x m => GMap.insert x (f x) m) ∅).lookup k =
      if k ∈ L then some (f k) else none
  | [], k => by simp
  | x :: L, k => by
    show (if x = k then some (f x) else _) = _
    rw [foldr_insert_lookup f L k]
    by_cases h : x = k
    · subst h; simp
    · simp [h, Ne.symm h]

variable [model.GrN]

/-- The replica nodes' stores at the start: `(0, tag0)` for each node `k < nR`. -/
def stores0 : GMap Nat (w64 × PTag) :=
  (List.range model.nR).foldr (fun k m => GMap.insert k (W64 0, tag0) m) ∅

/-- The tags' values at the start: `tag0 ↦ 0`. -/
def tv0 : GMap PTag w64 := GMap.insert tag0 (W64 0) ∅

/-- The stores' lower bounds at the start: `(k, tag0)` for each node `k < nR`. -/
def lbs0 : GMap (Nat × PTag) Unit :=
  ((List.range model.nR).map fun k => (k, tag0)).foldr (fun kt m => GMap.insert kt () m) ∅

theorem stores0_lookup (k : Nat) :
    stores0.lookup k = if k < model.nR then some (W64 0, tag0) else none := by
  unfold stores0
  rw [foldr_insert_lookup (fun _ => (W64 0, tag0))]
  simp

theorem tv0_lookup (t : PTag) : tv0.lookup t = if t = tag0 then some (W64 0) else none := by
  unfold tv0
  simp only [GMap.insert]
  show (if tag0 = t then _ else GMap.empty.lookup t) = _
  by_cases h : t = tag0 <;> simp [h, GMap.empty, eq_comm]

theorem lbs0_lookup (k : Nat) (t : PTag) :
    lbs0.lookup (k, t) = if k < model.nR ∧ t = tag0 then some () else none := by
  unfold lbs0
  rw [foldr_insert_lookup (fun _ => ())]
  by_cases h : t = tag0
  · subst h; simp
  · simp [h, Ne.symm h]

theorem empty_lookup {K V : Type} (k : K) : (∅ : GMap K V).lookup k = none := rfl

/-- The pure facts of Gryff's invariant hold of the initial state (any turns map: no operation
is registered). -/
theorem invFacts_init (turns : GMap Int (Int × Bool)) :
    invFacts model.nR (W64 0) stores0 tv0 lbs0 ∅ [] ∅ [] ∅ turns := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ => (W64 0, tag0), fun i => by simp [stores0_lookup, i.isLt], ?_⟩
    simp only [frontier_const model.nR_pos]
    refine ⟨by simp [tv0_lookup], ?_, ?_, by simp [tv0_lookup], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, trivial, ?_, ?_, ?_, ?_⟩
    · intro k vt h
      rw [stores0_lookup] at h; split at h <;> simp at h
      subst h; simp [tv0_lookup]
    · intro k t h
      rw [lbs0_lookup] at h; split at h
      · rename_i hk; obtain ⟨hk, rfl⟩ := hk
        exact ⟨(W64 0, tag0), by simp [stores0_lookup, hk], tagLe_refl _⟩
      · simp at h
    · intro id m h; simp at h
    · intro cid r b r' _ h; simp at h
    · intro cid r1 r2 _ h; simp at h
    · intro t v h ht; rw [tv0_lookup] at h; simp [ht] at h
    · intro id o h; simp at h
    · simp
    · simp
    · simp [replayOk]
    · intro t v h _
      rw [tv0_lookup] at h; split at h <;> simp at h
      subst h; simp [replayOk]
    · intro id1 id2 m1 m2 t h; simp at h
    · intro e h; simp at h
    · intro e a m h; simp at h
    · intro k p h; simp at h
    · intro k1 k2 p1 p2 h; simp at h
  · refine ⟨?_, ?_, ?_⟩
    · intro t v h; rw [tv0_lookup] at h; split at h
      · rename_i ht; subst ht; exact tagLe_refl _
      · simp at h
    · intro t v h ht; rw [tv0_lookup] at h; simp [ht] at h
    · intro e h; simp at h
  · refine ⟨?_, ?_, ?_⟩
    · intro k vt h; rw [stores0_lookup] at h; split at h
      · assumption
      · simp at h
    · intro k vt h; rw [stores0_lookup] at h; split at h
      · rename_i hk; simp at h; subst h; simp [lbs0_lookup, hk]
      · simp at h
    · intro cid r r' _ h; simp at h
  · intro e a h; simp at h
  · intro id m t h; simp at h

theorem opsJoin_init : opsJoin ∅ ∅ ∅ := by
  refine ⟨fun id => ?_, fun id h => ?_⟩
  · rfl
  · simp at h

/-! ## Stage 2's initial maps (D13, D14) -/

/-- Keys `k < nR` at `none`: the replica ids' predictions (`γ.s2.pred`) and the replica nodes'
(`γ.s2.nodePred`) at the start. -/
def preds0 : GMap Nat (Option (List w64)) :=
  (List.range model.nR).foldr (fun x m => GMap.insert x (none : Option (List w64)) m) ∅

/-- The keys below `n`, each with `()` (defined by its lookup: never by evaluation). -/
def rangeMap (n : Nat) : GMap Nat Unit :=
  ⟨fun u => if u < n then some () else none,
   ⟨List.range n, fun k h => by
     rw [List.mem_range]
     by_cases hk : k < n
     · exact hk
     · rw [if_neg hk] at h; cases h⟩⟩

/-- The budget units at the start (keys `0 .. 2^20 - 1`, `γ.s2.budget`): `2 ^ 20 = 4 * 2 ^ 18`, `K` = 4
to each of at most `2 ^ 18` client machines (Go's `MaxClients`); the units of absent clients are
never handed out. Defined by its lookup (a fold of `2 ^ 20` inserts is never to be evaluated). -/
def budget0 : GMap Nat Unit := rangeMap 1048576

theorem budget0_lookup (u : Nat) : budget0.lookup u = if u < 1048576 then some () else none := rfl

/-- The receiving cursor of each sender `k` at each receiver `i`, key `(k, i)`, at `0`
(`γ.s2.rxCur`), grouped by receiver. -/
def curKeys : List (Nat × Nat) :=
  (List.range model.nR).flatMap fun i => (List.range model.nR).map fun k => (k, i)

/-- `map` keeps a list without duplicates when `f` is injective on it. -/
theorem nodup_map_on' {α β : Type} (f : α → β) : ∀ (l : List α),
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hf, hn => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on' f l (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))
      (List.nodup_cons.1 hn).2⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    have := hf y (by simp [hy]) x (by simp) e
    subst this
    exact (List.nodup_cons.1 hn).1 hy

theorem flatMap_pairs_nodup (n : Nat) : ∀ (L : List Nat), L.Nodup →
    (L.flatMap fun i => (List.range n).map fun k => (k, i)).Nodup
  | [], _ => List.nodup_nil
  | i :: L, hL => by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_on' (fun k => (k, i)) _ (fun a _ b _ h => (Prod.mk.inj h).1) List.nodup_range,
      flatMap_pairs_nodup n L (List.nodup_cons.1 hL).2, ?_⟩
    intro a ha b hb e
    subst e
    simp only [List.mem_map, List.mem_range, List.mem_flatMap] at ha hb
    obtain ⟨k, -, rfl⟩ := ha
    obtain ⟨j, hj, k', -, h⟩ := hb
    simp only [Prod.mk.injEq] at h
    exact (List.nodup_cons.1 hL).1 (h.2 ▸ hj)

theorem curKeys_nodup : curKeys.Nodup := flatMap_pairs_nodup _ _ List.nodup_range

/-- The `nR * nR` receiving cursors at `0` (`γ.s2.rxCur`). -/
def cur0 : GMap (Nat × Nat) Nat :=
  curKeys.foldr (fun kq m => GMap.insert kq 0 m) ∅

/-- The claim tokens of the replica nodes (`γ.s2.claim`). -/
def claims0 : GMap Nat Unit := (List.range model.nR).foldr (fun x m => GMap.insert x () m) ∅

theorem connFacts_init (conns : GMap w32 (Option Nat)) : connFacts conns ∅ ∅ := by
  refine ⟨fun id h => ?_, fun hs cid r _ h => ?_⟩ <;> simp at h

end Perennial.gryff
