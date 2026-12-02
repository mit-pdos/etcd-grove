/-
Parts of **`decidedOrigin`** (Props. 17-18, notes/epaxos-optimized-quorum-plan.md §11.4) that need
neither A-lb's ACCEPTED phase nor its past-l. 57 part:
- the fast path's committed value is a quorum's union (`fastOrigin_reachable`): A-fastQ's `n - e`
  pre-acceptors all report `v`, so their union is `v.deps` (A-deps: `n` entries, each `≥ -1`), and
  `n - e ≥ n - f`;
- the slow path's merge is the union of its inputs (`mergeAll_union`): `mergeAttributes`' pointwise
  max over the coordinator's own deps and its repliers' is `unionDeps` of them, for well-formed deps.

The conjunct itself is not proved here: its `hAcceptReply` case (the committed `valOf r` and the
Commit's `lb` value) needs A-lb's ACCEPTED value part (`l` accepted `(lb.cmds, lb.seq, lb.deps)` at
`β`, and `valOf r` is it), which h124 is proving.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.FastQ
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Deps

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace Origin

/-- The fold of `unionDeps` at entry `q`. -/
def fq (q : Nat) (ds : List (List Int)) (a : Int) : Int :=
  ds.foldl (fun m d => max m (d.getD q (-1))) a

theorem fq_same (q : Nat) (d : List Int) (ds : List (List Int)) (hall : ∀ e ∈ ds, e = d) :
    fq q ds (d.getD q (-1)) = d.getD q (-1) := by
  induction ds with
  | nil => rfl
  | cons e ds ih =>
    obtain rfl := hall e (List.mem_cons_self ..)
    show fq q ds (max (e.getD q (-1)) (e.getD q (-1))) = _
    rw [Int.max_self]
    exact ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))

theorem getD_eq_getElem' (d : List Int) (q : Nat) (h : q < d.length) : d.getD q (-1) = d[q] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The union of copies of one well-formed vector is that vector. -/
theorem unionDeps_same (d : List Int) (hlen : d.length = nR) (hge : ∀ j, -1 ≤ d.getD j (-1))
    (ds : List (List Int)) (hne : ds ≠ []) (hall : ∀ e ∈ ds, e = d) : unionDeps ds = d := by
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain rfl := hall e (List.mem_cons_self ..)
  unfold unionDeps
  apply List.ext_getElem
  · simp [hlen]
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range]
    show fq q rest (max (-1) (e.getD q (-1))) = _
    rw [Int.max_eq_right (hge q), fq_same q e rest (fun e' he' => hall e' (List.mem_cons_of_mem _ he')),
      getD_eq_getElem' e q h2]

/-- The fast path's value is a quorum's union (Props. 17-18, case 1, l. 23). -/
theorem fastOrigin_reachable (S : Sys C) (hR : Reachable S) (x : InstId) (v : Val C)
    (h : fastCommitted S x v) : unionOfQuorum S x v := by
  obtain ⟨h0, P, hnd, hlen, hP⟩ := fastQ_reachable S hR x v h
  obtain ⟨-, -, hl, -, hge⟩ := deps_reachable S hR (p := x.q) h0
  refine ⟨(x.q, v) :: P.map (fun p => (p, v)), ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_map]
    have hid : ((·.1) ∘ fun p => (p, v)) = (id : Nat → Nat) := rfl
    rw [hid, List.map_id, List.nodup_cons]
    exact ⟨fun hm => (hP _ hm).1 rfl, hnd⟩
  · simp only [List.length_cons, List.length_map]
    unfold slowQuorum
    unfold fastQuorumReplies at hlen
    ep_n
    omega
  · intro pv hpv
    rcases List.mem_cons.mp hpv with rfl | hpv
    · exact ⟨v.seq, v.deps, x.q, h0⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpv
      obtain ⟨-, s, d, he⟩ := hP p hp
      exact ⟨s, d, x.q, he⟩
  · apply unionDeps_same v.deps hl hge _ (by simp)
    intro e he
    simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨p, -, rfl⟩ <;> rfl

/-- `mergeAll`'s deps, entry by entry, for vectors of length `n`. -/
theorem mergeAll_entry (s0 : Int) (d0 : List Int) (hl0 : d0.length = nR)
    (L : List (Nat × PreAcceptReply)) :
    (LbPA.mergeAll s0 d0 L).2.length = nR ∧ ∀ q, q < nR →
      (LbPA.mergeAll s0 d0 L).2.getD q (-1) = fq q (L.map (·.2.deps)) (d0.getD q (-1)) := by
  induction L generalizing s0 d0 with
  | nil => exact ⟨hl0, fun q _ => rfl⟩
  | cons pa L ih =>
    have hm : LbPA.mergeAll s0 d0 (pa :: L) =
        LbPA.mergeAll (mergeAttributes s0 d0 pa.2.seq pa.2.deps).1
          (mergeAttributes s0 d0 pa.2.seq pa.2.deps).2 L := rfl
    have hl1 : (mergeAttributes s0 d0 pa.2.seq pa.2.deps).2.length = nR := by
      simp [mergeAttributes]
    obtain ⟨ih1, ih2⟩ := ih _ _ hl1
    refine ⟨by rw [hm]; exact ih1, fun q hq => ?_⟩
    rw [hm, ih2 q hq]
    have he : (mergeAttributes s0 d0 pa.2.seq pa.2.deps).2.getD q (-1) =
        max (d0.getD q (-1)) (pa.2.deps.getD q (-1)) := by
      rw [getD_eq_getElem' _ q (by rw [hl1]; exact hq)]
      simp [mergeAttributes]
    rw [he]
    rfl

/-- **The slow path's merge is the union** (Props. 17-18, case 1, l. 25): for the coordinator's own
deps `d0` well formed, `mergeAll`'s deps are `unionDeps` of `d0` and the repliers' deps. -/
theorem mergeAll_union (s0 : Int) (d0 : List Int) (hl0 : d0.length = nR)
    (hge : ∀ j, -1 ≤ d0.getD j (-1)) (L : List (Nat × PreAcceptReply)) :
    (LbPA.mergeAll s0 d0 L).2 = unionDeps (d0 :: L.map (·.2.deps)) := by
  obtain ⟨h1, h2⟩ := mergeAll_entry s0 d0 hl0 L
  unfold unionDeps
  apply List.ext_getElem
  · simp [h1]
  · intro q hq1 hq2
    simp only [List.getElem_map, List.getElem_range]
    rw [← getD_eq_getElem' _ q hq1, h2 q (by rw [h1] at hq1; exact hq1)]
    show _ = fq q (L.map (·.2.deps)) (max (-1) (d0.getD q (-1)))
    rw [Int.max_eq_right (hge q)]

end Origin

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
