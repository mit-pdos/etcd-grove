/-
Lean-first (no Rocq counterpart).

# etcdapi: a logged history is linearizable (2026-12-05, W1 of `notes/bbolt-etcdapi-proof.md`)

The pure argument behind the checker's call of porcupine (`checkRound`). It is lintest's `LinTheory`
generalized in two ways: to operations that never return (an unknown outcome is recorded with the
return time `never`), and to operations that never took effect (a transaction whose `Commit` was lost
in a crash). Generic over the model (`M`, with a test `known` of an operation's outcome under which
the model allows anything) and over the operations.

**The witness** (`LinWitness M known h L`): a log `L` of the operations that took effect, in the order
of their linearization points, each as its history index and the clock's value `τ` there:
- `L`'s indices are distinct and in range;
- `τ` does not decrease along `L` (the clock is monotone);
- each logged operation was called no later than `τ`, and one with a known outcome returned no
  earlier;
- every operation with a known outcome is logged;
- the model runs the logged operations, in order, from its initial state;
- every operation with an unknown outcome returns no earlier than every operation's call (`never`).

Then `L`'s indices followed by the others (`rest h L`, each with an unknown outcome) linearize `h`
(`LinWitness.isLinearization`), if the model allows every operation with an unknown outcome
(`LinWitness.linearizable`).

**The decoder.** Porcupine's model reads an operation's Go values; the abstract history is over
decoded operations. `viaDec dec M` is `M` read through a decoder; `linearizable_viaDec` carries
linearizability from the abstract history to the concrete one when the decoder agrees with it
operation by operation (same times). `decOfList l` is a decoder agreeing with every pair of `l`
when equal keys of `l` have equal values (`decOfList_spec`).
-/
module

public import Proof.github_com.anishathalye.porcupine.Theory

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open github_com.anishathalye.porcupine.Theory

variable {σ α β γ : Type}

/-! ## Helpers -/

/-- The state after `l₁ ++ l₂`. -/
theorem run_append (M : SeqModel σ α) (s : σ) (l₁ l₂ : List α) :
    run M s (l₁ ++ l₂) = (run M s l₁).bind fun s' => run M s' l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a t ih =>
    show (match M.step s a with
      | some s' => run M s' (t ++ l₂)
      | none => none) = (match M.step s a with
      | some s' => run M s' t
      | none => none).bind fun s' => run M s' l₂
    cases M.step s a with
    | none => rfl
    | some s' => exact ih s'

theorem vals_append (h : List (Op α)) (π₁ π₂ : List Nat) :
    vals h (π₁ ++ π₂) = vals h π₁ ++ vals h π₂ := by
  unfold github_com.anishathalye.porcupine.Theory.vals
  exact List.filterMap_append

/-- A relation that holds between any two members holds pairwise. -/
theorem pairwise_of_mem {l : List γ} {R : γ → γ → Prop} (H : ∀ a ∈ l, ∀ b ∈ l, R a b) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x t ih =>
    refine List.Pairwise.cons (fun b hb => H x List.mem_cons_self b (List.mem_cons_of_mem _ hb)) ?_
    exact ih fun a ha b hb => H a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

/-! ## The witness -/

/-- The history's indices not in the log, in increasing order. -/
def rest (h : List (Op α)) (L : List (Nat × Int)) : List Nat :=
  (List.range h.length).filter fun k => decide (k ∉ L.map Prod.fst)

/-- A log of history `h` that witnesses its linearizability (see the file header). -/
structure LinWitness (M : SeqModel σ α) (known : α → Bool) (h : List (Op α))
    (L : List (Nat × Int)) : Prop where
  nodup : (L.map Prod.fst).Nodup
  lt : ∀ e ∈ L, e.1 < h.length
  sorted : L.Pairwise fun a b => a.2 ≤ b.2
  call_le : ∀ e ∈ L, ∀ o, h[e.1]? = some o → o.call ≤ e.2
  le_ret : ∀ e ∈ L, ∀ o, h[e.1]? = some o → known o.val = true → e.2 ≤ o.ret
  known_mem : ∀ k o, h[k]? = some o → known o.val = true → k ∈ L.map Prod.fst
  runs : (run M M.init (vals h (L.map Prod.fst))).isSome
  never : ∀ o ∈ h, known o.val = false → ∀ o' ∈ h, o'.call ≤ o.ret

section witness
variable {M : SeqModel σ α} {known : α → Bool} {h : List (Op α)} {L : List (Nat × Int)}

theorem mem_rest {k : Nat} : k ∈ rest h L ↔ k < h.length ∧ k ∉ L.map Prod.fst := by
  simp [rest]

/-- An operation not in the log has an unknown outcome. -/
theorem LinWitness.unknown_of_rest (H : LinWitness M known h L) {k : Nat} {o : Op α}
    (hk : k ∈ rest h L) (ho : h[k]? = some o) : known o.val = false := by
  cases hkn : known o.val with
  | false => rfl
  | true => exact absurd (H.known_mem k o ho hkn) (mem_rest.1 hk).2

/-- An operation with an unknown outcome precedes nothing in real time. -/
theorem LinWitness.not_prec_of_unknown (H : LinWitness M known h L) {b : Nat} (a : Nat)
    (hb : ∀ o, h[b]? = some o → known o.val = false) : ¬ Prec h b a := by
  rintro ⟨ob, oa, hob, hoa, hlt⟩
  have := H.never ob (List.mem_of_getElem? hob) (hb ob hob) oa (List.mem_of_getElem? hoa)
  omega

/-- The model runs the operations with unknown outcomes from any state. -/
theorem run_unknown (Hu : ∀ s a, known a = false → (M.step s a).isSome) (l : List Nat)
    (hl : ∀ k ∈ l, ∀ o, h[k]? = some o → known o.val = false) (s : σ) :
    (run M s (vals h l)).isSome := by
  induction l generalizing s with
  | nil => rfl
  | cons k t ih =>
    have ht : ∀ k ∈ t, ∀ o, h[k]? = some o → known o.val = false :=
      fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')
    unfold github_com.anishathalye.porcupine.Theory.vals
    rw [List.filterMap_cons]
    cases hk : h[k]? with
    | none => exact ih ht s
    | some o =>
      simp only [Option.map_some]
      show (match M.step s o.val with
        | some s' => run M s' (vals h t)
        | none => none).isSome
      have hs := Hu s o.val (hl k List.mem_cons_self o hk)
      cases hst : M.step s o.val with
      | none => rw [hst] at hs; cases hs
      | some s' => exact ih ht s'

/-- **The log, then the rest, linearizes the history** (see the file header). -/
theorem LinWitness.isLinearization (Hu : ∀ s a, known a = false → (M.step s a).isSome)
    (H : LinWitness M known h L) : IsLinearization M h (L.map Prod.fst ++ rest h L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- distinct
    rw [List.nodup_append]
    refine ⟨H.nodup, (List.nodup_range).filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (mem_rest.1 hb).2 ha
  · -- every operation
    intro k
    simp only [List.mem_append, mem_rest, not_false_eq_true, and_true]
    constructor
    · rintro (hk | ⟨hk, -⟩)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        exact H.lt e he
      · exact hk
    · intro hk
      by_cases hL : k ∈ L.map Prod.fst
      · exact Or.inl hL
      · exact Or.inr ⟨hk, hL⟩
  · -- the model runs it
    rw [vals_append, run_append]
    have hr := H.runs
    cases hrun : run M M.init (vals h (L.map Prod.fst)) with
    | none => rw [hrun] at hr; cases hr
    | some s =>
      exact run_unknown Hu (rest h L) (fun k hk o ho => H.unknown_of_rest hk ho) s
  · -- real time
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine H.sorted.imp_of_mem ?_
      intro a b ha hb hab
      rintro ⟨ob, oa, hob, hoa, hlt⟩
      have hca := H.call_le a ha oa hoa
      cases hkb : known ob.val with
      | true =>
        have := H.le_ret b hb ob hob hkb
        omega
      | false =>
        have := H.never ob (List.mem_of_getElem? hob) hkb oa (List.mem_of_getElem? hoa)
        omega
    · exact pairwise_of_mem fun a _ b hb =>
        H.not_prec_of_unknown a fun o ho => H.unknown_of_rest hb ho
    · intro a _ b hb
      exact H.not_prec_of_unknown a fun o ho => H.unknown_of_rest hb ho

/-- **A logged history is linearizable** (see the file header). -/
theorem LinWitness.linearizable (Hu : ∀ s a, known a = false → (M.step s a).isSome)
    (H : LinWitness M known h L) : Linearizable M h :=
  linearizable_of_isLinearization (H.isLinearization Hu)

end witness

/-! ## Decoders -/

/-- The model `M` over operations `β` decoded by `dec` (an operation `dec` does not decode is not
allowed). -/
def viaDec (dec : β → Option α) (M : SeqModel σ α) : SeqModel σ β where
  init := M.init
  step s b := (dec b).bind (M.step s)

/-- `h` is `hA` read through `dec`: operation by operation, the decoded value and the same times. -/
def DecAgrees (dec : β → Option α) (h : List (Op β)) (hA : List (Op α)) : Prop :=
  h.length = hA.length ∧
    ∀ (k : Nat) (o : Op β) (a : Op α), h[k]? = some o → hA[k]? = some a →
      dec o.val = some a.val ∧ o.call = a.call ∧ o.ret = a.ret

theorem DecAgrees.get {dec : β → Option α} {h : List (Op β)} {hA : List (Op α)}
    (H : DecAgrees dec h hA) {k : Nat} {o : Op β} (ho : h[k]? = some o) :
    ∃ a, hA[k]? = some a ∧ dec o.val = some a.val ∧ o.call = a.call ∧ o.ret = a.ret := by
  have hk : k < hA.length := by rw [← H.1]; exact (List.getElem?_eq_some_iff.1 ho).1
  exact ⟨_, List.getElem?_eq_getElem hk, H.2 k o _ ho (List.getElem?_eq_getElem hk)⟩

theorem DecAgrees.get' {dec : β → Option α} {h : List (Op β)} {hA : List (Op α)}
    (H : DecAgrees dec h hA) {k : Nat} {a : Op α} (ha : hA[k]? = some a) :
    ∃ o, h[k]? = some o ∧ dec o.val = some a.val ∧ o.call = a.call ∧ o.ret = a.ret := by
  have hk : k < h.length := by rw [H.1]; exact (List.getElem?_eq_some_iff.1 ha).1
  exact ⟨_, List.getElem?_eq_getElem hk, H.2 k _ a (List.getElem?_eq_getElem hk) ha⟩

theorem run_viaDec {dec : β → Option α} {M : SeqModel σ α} {h : List (Op β)} {hA : List (Op α)}
    (H : DecAgrees dec h hA) (π : List Nat) (hπ : ∀ k ∈ π, k < h.length) (s : σ) :
    run (viaDec dec M) s (vals h π) = run M s (vals hA π) := by
  induction π generalizing s with
  | nil => rfl
  | cons k t ih =>
    have ht : ∀ k ∈ t, k < h.length := fun k' hk' => hπ k' (List.mem_cons_of_mem _ hk')
    have hk : k < h.length := hπ k List.mem_cons_self
    obtain ⟨a, ha, hdec, -, -⟩ := H.get (List.getElem?_eq_getElem hk)
    unfold github_com.anishathalye.porcupine.Theory.vals
    rw [List.filterMap_cons, List.filterMap_cons, List.getElem?_eq_getElem hk, ha]
    simp only [Option.map_some]
    show (match (dec h[k].val).bind (M.step s) with
      | some s' => run (viaDec dec M) s' (vals h t)
      | none => none) = (match M.step s a.val with
      | some s' => run M s' (vals hA t)
      | none => none)
    rw [hdec, Option.bind_some]
    cases M.step s a.val with
    | none => rfl
    | some s' => exact ih ht s'

/-- **Linearizability through a decoder** (see the file header). -/
theorem linearizable_viaDec {dec : β → Option α} {M : SeqModel σ α} {h : List (Op β)}
    {hA : List (Op α)} (H : DecAgrees dec h hA) (Hl : Linearizable M hA) :
    Linearizable (viaDec dec M) h := by
  obtain ⟨π, hnd, hmem, hrun, hpw⟩ := Hl
  refine ⟨π, hnd, ?_, ?_, ?_⟩
  · intro k; rw [hmem k, H.1]
  · have hπ : ∀ k ∈ π, k < h.length := fun k hk => H.1 ▸ ((hmem k).1 hk).1
    rw [run_viaDec H π hπ]; exact hrun
  · refine hpw.imp ?_
    intro a b hn hp
    apply hn
    obtain ⟨ob, oa, hob, hoa, hlt⟩ := hp
    obtain ⟨ob', hob', -, -, hrb⟩ := H.get hob
    obtain ⟨oa', hoa', -, hca, -⟩ := H.get hoa
    exact ⟨ob', oa', hob', hoa', by rw [← hrb, ← hca]; exact hlt⟩

open Classical in
/-- The decoder of a list of pairs: a key's value is that of its first pair. -/
noncomputable def decOfList (l : List (β × α)) (b : β) : Option α :=
  (l.find? fun p => decide (p.1 = b)).map Prod.snd

open Classical in
/-- **A decoder agreeing with a consistent list** (see the file header). -/
theorem decOfList_spec (l : List (β × α)) (hcons : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2)
    (p : β × α) (hp : p ∈ l) : decOfList l p.1 = some p.2 := by
  unfold decOfList
  cases hf : l.find? (fun q => decide (q.1 = p.1)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf p hp)
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hq1 : q.1 = p.1 := by simpa using List.find?_some hf
    simp only [Option.map_some, Option.some.injEq]
    exact hcons q hq p hp hq1

end bbolt_etcdapi
end EtcdGrove
end Perennial
