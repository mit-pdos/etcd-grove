/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/replica/QuorumPure.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
The pure model of `replica/quorum.go`'s quorum system without a quorum file (the deployment's
`config.plain`: `conf.Quorum = ""`): the quorums of `N / 2 + 1` replicas in `subsets`'
enumeration order (`qcomb`), each leader's list of them (`lqs`), the fast quorum of a ballot
(`aqOf`), and the facts the specs' proofs need (no division by zero: every leader of a
non-negative ballot has a quorum; the int32 conversions are exact for `N ≤ 34`: a leader's `C(N - 1, N / 2)` quorums).

`qcomb` is a local copy of `Spec/swift/Model.lean`'s `combos` (that file is being rewritten; the
relation is `QuorumModel.lean`'s, nothing else depends on it).
-/
module

public import Perennial.Std.Word.LittleEndian

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

namespace replica.quorum

/-- The `k`-element sublists of `l`, in the lexicographic order of the chosen indices. -/
def qcomb : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (qcomb k l).map (a :: ·) ++ qcomb (k + 1) l

/-- What `subsets(ids, N, k, i, q, ...)` emits (the sets `q` holds when `quorumSize == 0`), in
order: nothing for `k < 0`, else `q` extended by each `k`-subset of `[i, N)`. -/
def emitL (N : Nat) (k : Int) (i : Nat) (q : List Nat) : List (List Nat) :=
  if k < 0 then [] else (qcomb k.toNat (List.range' i (N - i))).map (q ++ ·)

/-- The quorums (`N / 2 + 1` replicas) in `subsets`' order. -/
def quorums (N : Nat) : List (List Nat) := qcomb (N / 2 + 1) (List.range N)

/-- Leader `l`'s fast quorums (`qs[l]`, by `qid`). -/
def lqs (N l : Nat) : List (List Nat) := (quorums N).filter (fun s => decide (l ∈ s))

/-- The number of leader `l`'s fast quorums (`NumAQ`). -/
def numAQ (N l : Nat) : Nat := (lqs N l).length

/-- The fast quorum of the non-negative ballot `b` (`AQ`). -/
def aqOf (N b : Nat) : List Nat :=
  (lqs N (b % N)).getD ((b / N) % numAQ N (b % N)) []

theorem sint_W32 (x : Int) (h0 : -2^31 ≤ x) (h1 : x < 2^31) : sint.Z (W32 x) = x := by word
theorem sint_W64 (x : Int) (h0 : -2^63 ≤ x) (h1 : x < 2^63) : sint.Z (W64 x) = x := by word

/-! ## The recursion of `subsets` -/

theorem flatMap_congr' {α β : Type} {f g : α → List β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem qcomb_succ_range' (K i n : Nat) :
    qcomb (K + 1) (List.range' i n) =
      (List.range' i n).flatMap
        (fun j => (qcomb K (List.range' (j + 1) (n - (j + 1 - i)))).map (j :: ·)) := by
  induction n generalizing i with
  | zero => simp [qcomb]
  | succ n ih =>
    rw [List.range'_succ, qcomb, ih (i + 1)]
    simp only [List.flatMap_cons]
    congr 1
    · congr 3; omega
    · apply flatMap_congr'
      intro j hj
      rw [List.mem_range'_1] at hj
      congr 3; omega

/-- `subsets`' unfolding: emit `q` when `k = 0`, then recurse on each `j ∈ [i, N)`. -/
theorem emitL_unfold (N : Nat) (k : Int) (i : Nat) (q : List Nat) :
    emitL N k i q = (if k = 0 then [q] else []) ++
      (List.range' i (N - i)).flatMap (fun j => emitL N (k - 1) (j + 1) (q ++ [j])) := by
  unfold emitL
  by_cases hk : k < 0
  · simp only [hk, ite_true, show k ≠ 0 by omega, ite_false, List.nil_append]
    simp [show k - 1 < 0 by omega]
  simp only [hk, ite_false]
  by_cases h0 : k = 0
  · subst h0
    simp only [Int.toNat_zero, qcomb, List.map_cons, List.append_nil, List.map_nil, ite_true,
      show ((0 : Int) - 1 < 0) by omega]
    rw [flatMap_congr' (g := fun _ => []) (fun _ _ => rfl)]
    simp
  · simp only [h0, ite_false, List.nil_append, show ¬ (k - 1 < 0) by omega]
    obtain ⟨K, hK⟩ : ∃ K : Nat, k.toNat = K + 1 := ⟨k.toNat - 1, by omega⟩
    have hK1 : (k - 1).toNat = K := by omega
    rw [hK, hK1, qcomb_succ_range', List.map_flatMap]
    apply flatMap_congr'
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [List.map_map, show N - i - (j + 1 - i) = N - (j + 1) by omega]
    apply List.map_congr_left
    intro s _
    simp

/-! ## Facts of the enumeration -/

theorem mem_qcomb (k : Nat) (l s : List Nat) (h : s ∈ qcomb k l) :
    s.length = k ∧ s.Sublist l := by
  induction l generalizing k s with
  | nil =>
    cases k with
    | zero => simp [qcomb] at h; subst h; simp
    | succ k => simp [qcomb] at h
  | cons a l ih =>
    cases k with
    | zero => simp [qcomb] at h; subst h; simp
    | succ k =>
      simp only [qcomb, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · obtain ⟨h1, h2⟩ := ih k t ht
        exact ⟨by simp [h1], h2.cons_cons a⟩
      · obtain ⟨h1, h2⟩ := ih (k + 1) s h
        exact ⟨h1, h2.cons a⟩

/-- The emitted sets: `q` extended by sorted, distinct elements of `[i, N)`. -/
theorem mem_emitL (N : Nat) (k : Int) (i : Nat) (q s : List Nat) (h : s ∈ emitL N k i q) :
    ∃ t, s = q ++ t ∧ t.Sublist (List.range' i (N - i)) := by
  unfold emitL at h
  split at h
  · simp at h
  · simp only [List.mem_map] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨t, rfl, (mem_qcomb _ _ _ ht).2⟩

theorem mem_quorums (N : Nat) (s : List Nat) (h : s ∈ quorums N) :
    s.length = N / 2 + 1 ∧ s.Nodup ∧ ∀ x ∈ s, x < N := by
  obtain ⟨h1, h2⟩ := mem_qcomb _ _ _ h
  refine ⟨h1, h2.nodup (List.nodup_range), fun x hx => ?_⟩
  have := h2.subset hx
  simpa using this

theorem quorums_emitL (N : Nat) : emitL N ((N / 2 + 1 : Nat) : Int) 0 [] = quorums N := by
  unfold emitL quorums
  simp only [show ¬ (((N / 2 + 1 : Nat) : Int) < 0) by omega, ite_false, Int.toNat_natCast,
    Nat.sub_zero, List.nil_append, List.map_id', List.range_eq_range']

/-- Leader `l`'s quorums contain `l`. -/
theorem mem_lqs (N l : Nat) (s : List Nat) (h : s ∈ lqs N l) :
    s ∈ quorums N ∧ l ∈ s := by
  unfold lqs at h
  simp only [List.mem_filter, decide_eq_true_eq] at h
  exact h

/-- Every sublist of `l` of length `k` is enumerated by `qcomb k l`. -/
theorem qcomb_of_sublist {s l : List Nat} (h : s.Sublist l) : s ∈ qcomb s.length l := by
  induction h with
  | slnil => simp [qcomb]
  | cons a h ih =>
    rename_i s l
    cases s with
    | nil => simp [qcomb]
    | cons b s =>
      simp only [List.length_cons] at ih ⊢
      simp only [qcomb, List.mem_append]
      exact Or.inr ih
  | cons_cons a h ih =>
    simp only [List.length_cons, qcomb, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, ih, rfl⟩

/-- A quorum containing replica `l < N`: `N / 2 + 1` consecutive replicas around `l`. -/
theorem exists_quorum_mem (N l : Nat) (hl : l < N) : ∃ s ∈ quorums N, l ∈ s := by
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, a ≤ l ∧ l < a + (N / 2 + 1) ∧ a + (N / 2 + 1) ≤ N :=
    ⟨min l (N - (N / 2 + 1)), by omega, by omega, by omega⟩
  refine ⟨List.range' a (N / 2 + 1), ?_, ?_⟩
  · have he : List.range' a (N / 2 + 1) = ((List.range' 0 N).drop a).take (N / 2 + 1) := by
      rw [List.drop_range', List.take_range'_of_length_ge (by omega)]
      congr 1; omega
    have hsub : (List.range' a (N / 2 + 1)).Sublist (List.range N) := by
      rw [he, List.range_eq_range']
      exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have := qcomb_of_sublist hsub
    simpa [quorums] using this
  · rw [List.mem_range'_1]; omega

/-! ## The number of a leader's quorums

`(qcomb k l).length` is the binomial coefficient `C(|l|, k)`, `pascal n k` below (Pascal's row
`n`, computed row by row so that `decide` evaluates it); leader `l`'s quorums are those of the
`N / 2 + 1`-subsets of `[0, N)` containing `l`, `C(N - 1, N / 2)` of them, below `2 ^ 31` for
`N ≤ 34` (`C(33, 17) = 1166803110`; at `N = 35`, `C(34, 17) = 2333606220` is not: the code's own
limit). -/

/-- Pascal's row `n`: `[C(n, 0), …, C(n, n)]`. -/
def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (0 :: pascalRow n) (pascalRow n ++ [0])

/-- `C(n, k)`. -/
def pascal (n k : Nat) : Nat := (pascalRow n).getD k 0

theorem pascalRow_length (n : Nat) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, List.length_zipWith, ih]

theorem getD_zipWith_add (a b : List Nat) (h : a.length = b.length) (j : Nat) :
    (List.zipWith (· + ·) a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  induction a generalizing b j with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
        exact ih b (by simpa using h) j

theorem getD_append_zero (a : List Nat) (j : Nat) : (a ++ [0]).getD j 0 = a.getD j 0 := by
  induction a generalizing j with
  | nil => cases j <;> simp
  | cons x a ih =>
    cases j with
    | zero => simp
    | succ j => rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ]; exact ih j

theorem pascal_succ (n k : Nat) : pascal (n + 1) (k + 1) = pascal n k + pascal n (k + 1) := by
  unfold pascal
  rw [pascalRow, getD_zipWith_add _ _ (by simp [pascalRow_length]), getD_append_zero]
  simp

theorem pascal_zero_right (n : Nat) : pascal n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pascal at ih ⊢
    rw [pascalRow, getD_zipWith_add _ _ (by simp [pascalRow_length]), getD_append_zero]
    simpa using ih

theorem pascal_zero_succ (k : Nat) : pascal 0 (k + 1) = 0 := by
  simp [pascal, pascalRow]

theorem qcomb_length (k : Nat) (l : List Nat) : (qcomb k l).length = pascal l.length k := by
  induction l generalizing k with
  | nil => cases k <;> simp [qcomb, pascal_zero_right, pascal_zero_succ]
  | cons a l ih =>
    cases k with
    | zero => simp [qcomb, pascal_zero_right]
    | succ k => simp [qcomb, ih, pascal_succ]

/-- The `k + 1`-subsets of a list without duplicates that contain one of its elements `a`:
`C(|L| - 1, k)`. -/
theorem qcomb_filter_mem_length (k : Nat) (L : List Nat) (hnd : L.Nodup) (a : Nat) (ha : a ∈ L) :
    ((qcomb (k + 1) L).filter (fun s => decide (a ∈ s))).length = pascal (L.length - 1) k := by
  induction L generalizing k with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.nodup_cons] at hnd
    simp only [qcomb, List.filter_append, List.length_append, List.filter_map, List.length_map,
      List.length_cons, Nat.add_sub_cancel]
    by_cases hab : a = b
    · subst hab
      have h1 : (qcomb k L).filter ((fun s => decide (a ∈ s)) ∘ (a :: ·)) = qcomb k L := by
        apply List.filter_eq_self.mpr; intro s _; simp
      have h2 : (qcomb (k + 1) L).filter (fun s => decide (a ∈ s)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro s hs
        have := (mem_qcomb _ _ _ hs).2
        simp only [decide_eq_true_eq]
        exact fun h => hnd.1 (this.subset h)
      rw [h1, h2, qcomb_length]; simp
    · have haL : a ∈ L := by simpa [hab] using ha
      have hL : 1 ≤ L.length := List.length_pos_of_mem haL
      have h1 : (qcomb k L).filter ((fun s => decide (a ∈ s)) ∘ (b :: ·)) =
          (qcomb k L).filter (fun s => decide (a ∈ s)) := by
        apply List.filter_congr; intro s _; simp [hab]
      rw [h1, ih k hnd.2 haL]
      obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := ⟨L.length - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      cases k with
      | zero => simp [qcomb, pascal_zero_right]
      | succ k => rw [ih k hnd.2 haL, hm, Nat.add_sub_cancel, pascal_succ m k]

/-- Leader `l < N`'s quorums: `C(N - 1, N / 2)`. -/
theorem numAQ_eq (N l : Nat) (hl : l < N) : numAQ N l = pascal (N - 1) (N / 2) := by
  unfold numAQ lqs quorums
  rw [qcomb_filter_mem_length _ _ List.nodup_range l (by simpa using hl), List.length_range]

/-- `C(N - 1, N / 2) < 2 ^ 31` for `N ≤ 34` (by evaluation; the kernel's). -/
theorem pascal_half_lt : ∀ N, N < 35 → pascal (N - 1) (N / 2) < 2 ^ 31 := by
  decide +kernel

/-- Every replica of a configuration of 1 to 34 replicas leads at least one fast quorum, and
fewer than `2 ^ 31` (so `NumAQ` is positive: `AQ` does not divide by zero, and fits an int32). -/
theorem numAQ_pos (N l : Nat) (hN : 1 ≤ N ∧ N ≤ 34) (hl : l < N) :
    0 < numAQ N l ∧ numAQ N l < 2 ^ 31 := by
  obtain ⟨s, hs, hls⟩ := exists_quorum_mem N l hl
  refine ⟨List.length_pos_of_mem (a := s) ?_, ?_⟩
  · unfold lqs; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hs, hls⟩
  · rw [numAQ_eq N l hl]; exact pascal_half_lt N (by omega)

/-- Any `l` is in fewer than `2 ^ 31` quorums of `1 ≤ N ≤ 34` replicas (none for `l ≥ N`). -/
theorem numAQ_lt (N l : Nat) (hN : 1 ≤ N ∧ N ≤ 34) : numAQ N l < 2 ^ 31 := by
  by_cases hl : l < N
  · exact (numAQ_pos N l hN hl).2
  · have : lqs N l = [] := by
      unfold lqs
      apply List.filter_eq_nil_iff.mpr
      intro s hs h
      simp only [decide_eq_true_eq] at h
      have := (mem_quorums N s hs).2.2 l h
      omega
    unfold numAQ; rw [this]; simp

theorem aqOf_mem (N b : Nat) (hN : 1 ≤ N ∧ N ≤ 34) :
    aqOf N b ∈ lqs N (b % N) := by
  unfold aqOf
  have h := (numAQ_pos N (b % N) hN (Nat.mod_lt _ (by omega))).1
  have hlt : (b / N) % numAQ N (b % N) < (lqs N (b % N)).length := Nat.mod_lt _ h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

/-- The fast quorum of a ballot: `N / 2 + 1` distinct replicas, among them the ballot's
leader. -/
theorem aqOf_ok (N b : Nat) (hN : 1 ≤ N ∧ N ≤ 34) :
    (aqOf N b).length = N / 2 + 1 ∧ (aqOf N b).Nodup ∧ (∀ x ∈ aqOf N b, x < N) ∧
      b % N ∈ aqOf N b := by
  obtain ⟨h1, h2⟩ := mem_lqs _ _ _ (aqOf_mem N b hN)
  exact ⟨(mem_quorums _ _ h1).1, (mem_quorums _ _ h1).2.1, (mem_quorums _ _ h1).2.2, h2⟩

end replica.quorum

end Perennial.github_com.imdea_software.swiftpaxos

end
