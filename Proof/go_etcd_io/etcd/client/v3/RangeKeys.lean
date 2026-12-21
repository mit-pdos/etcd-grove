/-
**The keys a range returns** (pure): a range reply's keys are in its range (`srvRangeOk_keys`, moved
down from `examples/lib/authwork/WorkCalls.lean` for `client/v3/namespace`, #100), and the keys of a
range under a prefix `P` (from `P ++ key` to `P ++ e`, to the end of `P`'s range, or the key alone) have
the prefix (`keyRangeUnder_pfx`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PrefixRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-- **A range reply's keys are in its range** (`srvRangeOk`: the state's range, cut, sorted and
read). -/
theorem srvRangeOk_keys (o : OpFull) (st kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk o st kvs more) :
    ∀ kv ∈ kvs, inRange o.key o.base.rangeEnd kv.key = true := by
  obtain ⟨l, ⟨hperm, -⟩, -, rfl⟩ := h
  intro kv hkv
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hkv
  have hvl : v ∈ l := by
    unfold txn.srvTrunc at hv
    split at hv
    · exact List.mem_of_mem_take hv
    · exact hv
  have hvp := hperm.mem_iff.1 hvl
  unfold txn.srvPre at hvp
  split at hvp
  · simp at hvp
  obtain ⟨hvm, -⟩ := List.mem_filter.1 hvp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hvm
  have hw' : w ∈ rangeIn st o := by
    unfold mvcc.takeLimit at hw
    split at hw
    · exact List.mem_of_mem_take hw
    · exact hw
  have hk := (List.mem_filter.1 hw').2
  unfold txn.respKv txn.kvRead
  split <;> split <;> simpa using hk

/-- **A key between `P ++ a` and `P ++ b` has the prefix `P`** (lexicographic order). -/
theorem prefix_of_between (P a b : GoString) :
    ∀ k : GoString, ¬ go.GoStringLt k (P ++ a) → go.GoStringLt k (P ++ b) → P <+: k := by
  induction P with
  | nil => intro k _ _; exact List.nil_prefix
  | cons c P ih =>
    intro k h1 h2
    cases k with
    | nil => exact absurd (go.goStringLt_nil_cons _ _) h1
    | cons d k' =>
      rw [List.cons_append, go.goStringLt_cons_iff] at h1 h2
      rcases h2 with h2 | ⟨rfl, h2⟩
      · exact absurd (Or.inl h2) h1
      · exact List.cons_prefix_cons.2 ⟨rfl, ih k' (fun h => h1 (Or.inr ⟨rfl, h⟩)) h2⟩

/-- A key not below `P ++ a` is not below `P`. -/
theorem not_lt_of_not_lt_append (P a k : GoString) (h : ¬ go.GoStringLt k (P ++ a)) :
    ¬ go.GoStringLt k P := by
  intro hk
  apply h
  by_cases ha : a = []
  · subst ha; simpa using hk
  · exact go.goStringLt_trans hk (go.goStringLt_append P a ha)

/-- **The keys of a range under the prefix `P` have the prefix**: the range from `P ++ key` to `P ++ e`, to
the end of `P`'s range (`e = [0]`), or of the key alone (`e = []`) (`pfxEnd`'s three cases, unfolded here:
`client/v3/namespace`'s `pfxEnd P e` is `pfxEndOf P e`). -/
theorem keyRangeUnder_pfx (P key e : GoString) :
    KeyRangeUnder P (P ++ key)
      (if e = [] then [] else if e = [W8 0] then prefixRangeEnd P else P ++ e) := by
  intro k hk
  by_cases he : e = []
  · simp only [he, ↓reduceIte] at hk
    exact concurrency.keyRangeUnder_key P (P ++ key) (List.prefix_append P key) k hk
  by_cases h0 : e = [W8 0]
  · simp only [h0, reduceCtorEq, ↓reduceIte] at hk
    by_cases hP : P = []
    · subst hP; exact List.nil_prefix
    apply (concurrency.inRange_prefix P k hP).1
    have hne := concurrency.prefixRangeEnd_ne_nil P
    by_cases hr : prefixRangeEnd P = [W8 0]
    · simp only [inRange, hr, reduceCtorEq, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hk ⊢
      exact not_lt_of_not_lt_append P key k hk
    · simp only [inRange, hne, hr, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hk ⊢
      exact ⟨not_lt_of_not_lt_append P key k hk.1, hk.2⟩
  · simp only [he, h0, ↓reduceIte] at hk
    have hne : P ++ e ≠ [] := by simp [he]
    have hne0 : P ++ e ≠ [W8 0] := by
      intro h
      cases P with
      | nil => exact h0 (by simpa using h)
      | cons c P =>
        simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at h
        exact he h.2.2
    unfold inRange at hk
    simp only [hne, hne0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hk
    exact prefix_of_between P key e k hk.1 hk.2

end EtcdGrove
end Perennial
