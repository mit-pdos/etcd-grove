/-
The pure half of ledger pg93's (c′) (#90 S9, ruled by E #84 7619233366): a lease's expiry history with at most one
`.grant` entry has its grant entries equal, of one epoch, in segment `1`. The law of the lease API
(`lessorRdInv γl ∗ renewTok … x ∗ renewTok … x' ∗ ⌜both .grant⌝ ⊢ |={E}=> ⌜ε = ε' ∧ n = n' ∧ x = x'⌝`) is this, over
the invariant's count clause (`xhistOk`'s, #90 pg95; the law: `LessorTimeTie.lean`'s `renewTok_grant_once`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTime

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace lease

/-- A grant entry of segment `n`, after `k` grants, is the `n`-th grant: `k < n ≤ k + (grants of l)`. -/
theorem segOfAux_grant_mem (l : List XEntry) (k n : Nat) (x : XEntry) (hx : x.kind = .grant)
    (hm : x ∈ segOfAux l k n) : k + 1 ≤ n ∧ n ≤ k + l.countP (fun x => x.kind = .grant) := by
  induction l generalizing k with
  | nil => simp [segOfAux] at hm
  | cons a l ih =>
    simp only [segOfAux, List.mem_append] at hm
    rw [List.countP_cons]
    rcases hm with hm | hm
    · by_cases hc : k + (if a.kind = .grant then 1 else 0) = n
      · rw [if_pos hc] at hm
        have ha : x = a := List.mem_singleton.mp hm
        subst ha
        rw [if_pos hx] at hc
        simp only [hx, decide_true, ↓reduceIte]
        omega
      · rw [if_neg hc] at hm; simp at hm
    · have := ih _ hm
      by_cases ha : a.kind = .grant
      · simp only [ha, decide_true, ↓reduceIte] at this ⊢; omega
      · simp only [ha, decide_false, ↓reduceIte] at this ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- A segment's entries are entries of the list. -/
theorem segOfAux_mem (l : List XEntry) (k n : Nat) (x : XEntry) (hm : x ∈ segOfAux l k n) : x ∈ l := by
  induction l generalizing k with
  | nil => simp [segOfAux] at hm
  | cons a l ih =>
    simp only [segOfAux, List.mem_append] at hm
    rcases hm with hm | hm
    · by_cases hc : k + (if a.kind = .grant then 1 else 0) = n
      · rw [if_pos hc] at hm
        rw [List.mem_singleton.mp hm]; exact List.mem_cons_self
      · rw [if_neg hc] at hm; simp at hm
    · exact List.mem_cons_of_mem _ (ih _ hm)

/-- An entry of segment `n` of an epoch is an entry of the history. -/
theorem segAt_mem {h : List XEntry} {ε n : Nat} {x : XEntry} (hm : x ∈ segAt h ε n) : x ∈ h := by
  have hm' := segOfAux_mem _ 0 n x hm
  unfold entriesIn at hm'
  exact (List.mem_filter.mp hm').1

/-- The grants of an epoch are among the history's. -/
theorem countP_entriesIn_le (h : List XEntry) (ε : Nat) :
    (entriesIn h ε).countP (fun x => x.kind = .grant) ≤ h.countP (fun x => x.kind = .grant) := by
  unfold entriesIn; exact List.filter_sublist.countP_le

/-- **In a history with at most one grant, a grant entry is in segment `1`.** -/
theorem segAt_grant_idx {h : List XEntry} (hc : h.countP (fun x => x.kind = .grant) ≤ 1) {ε n : Nat}
    {x : XEntry} (hk : x.kind = .grant) (hm : x ∈ segAt h ε n) : n = 1 := by
  have h1 := segOfAux_grant_mem (entriesIn h ε) 0 n x hk hm
  have h2 := countP_entriesIn_le h ε
  omega

/-- **Two grant entries of a history with at most one grant are one.** -/
theorem grant_unique {h : List XEntry} (hc : h.countP (fun x => x.kind = .grant) ≤ 1) {x y : XEntry}
    (hx : x ∈ h) (hy : y ∈ h) (hkx : x.kind = .grant) (hky : y.kind = .grant) : x = y := by
  rw [List.countP_eq_length_filter] at hc
  have hx' : x ∈ h.filter (fun x => x.kind = .grant) := List.mem_filter.mpr ⟨hx, by simpa using hkx⟩
  have hy' : y ∈ h.filter (fun x => x.kind = .grant) := List.mem_filter.mpr ⟨hy, by simpa using hky⟩
  generalize h.filter (fun x => x.kind = .grant) = l at hc hx' hy'
  match l, hc, hx', hy' with
  | [], _, hx', _ => simp at hx'
  | [a], _, hx', hy' =>
    rw [List.mem_singleton] at hx' hy'
    rw [hx', hy']
  | _ :: _ :: _, hc, _, _ => simp at hc

/-- **The law's pure core** (ledger pg93 (c′)): two refresh tokens' grant entries, read at two prefixes `h`, `h'` of
one history `hf` with at most one grant, are one entry, of one epoch and one segment. -/
theorem grant_tokens_eq {hf h h' : List XEntry} (hc : hf.countP (fun x => x.kind = .grant) ≤ 1)
    (hp : h <+: hf) (hp' : h' <+: hf) {ε ε' n n' : Nat} {x x' : XEntry}
    (hx : x ∈ segAt h ε n) (hxe : x.ep = ε) (hx' : x' ∈ segAt h' ε' n') (hxe' : x'.ep = ε')
    (hk : x.kind = .grant) (hk' : x'.kind = .grant) : ε = ε' ∧ n = n' ∧ x = x' := by
  have hc1 : h.countP (fun x => x.kind = .grant) ≤ 1 := Nat.le_trans hp.sublist.countP_le hc
  have hc2 : h'.countP (fun x => x.kind = .grant) ≤ 1 := Nat.le_trans hp'.sublist.countP_le hc
  have he : x = x' := grant_unique hc (hp.subset (segAt_mem hx)) (hp'.subset (segAt_mem hx')) hk hk'
  subst he
  refine ⟨hxe.symm.trans hxe', ?_, rfl⟩
  rw [segAt_grant_idx hc1 hk hx, segAt_grant_idx hc2 hk hx']

end lease
end EtcdGrove
end Perennial
