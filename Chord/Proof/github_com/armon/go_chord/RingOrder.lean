/- Lean-first (no Rocq counterpart).

**The identifier ring's order** (pure): go-chord's ids are byte strings compared by `bytes.Compare`
(lexicographically, `go.GoStringLt`), and the ring is that order closed into a circle.

* `ringBetween a b k`, `ringBetweenRI a b k`: what go-chord's `between(a, b, k)` and
  `betweenRightIncl(a, b, k)` return: `k` is strictly between `a` and `b` going clockwise (right
  inclusive: or `k = b`).
* `ringBefore h a b`: what chordnet's `Before(h, a, b)` returns: going clockwise from `h` (where `h`
  itself comes first), `a` comes strictly before `b`.
* `ringSorted h ids`: the ids are strictly increasing going clockwise from `h`
  (`List.Pairwise (ringBefore h)`, the same as each one after the one before it: `ringBefore h` is
  transitive): what `LookupOk` checks of a lookup's answer, and what a vnode keeps
  of its successor list (from its own id, which is not in the list:
  `ringSorted myId (myId :: ids)`).

`ringBefore h` is a strict total order (`ringBefore_trans`, `ringBefore_irrefl`, `ringBefore_total`),
so a sorted list has no repeats (`ringSorted_nodup`), and the order from a key `k` that lies in
`(v, s₀]` agrees with the order from `v` on a list sorted from `v` that starts with `s₀`
(`ringSorted_rebase`): what `FindSuccessors` answers with.

The three order facts of `go.GoStringLt` are proved here; they belong in Perennial
(`notes/perennial-changes.md`).
-/
module

public import Perennial.Golang.Defn.String
public import Perennial.Std.Word.Automation

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.armon.go_chord

open Perennial.go

/-! ## `go.GoStringLt` is a strict total order -/

theorem goStringLt_irrefl (a : List w8) : ¬ GoStringLt a a := by
  unfold GoStringLt
  induction a with
  | nil => intro h; cases h
  | cons x a ih =>
    intro h
    cases h with
    | cons h => exact ih h
    | rel h => omega

theorem goStringLt_trans {a b c : List w8} (hab : GoStringLt a b) (hbc : GoStringLt b c) :
    GoStringLt a c := by
  unfold GoStringLt at *
  induction hab generalizing c with
  | nil => cases hbc <;> exact List.Lex.nil
  | cons h ih =>
    cases hbc with
    | cons h' => exact List.Lex.cons (ih h')
    | rel h' => exact List.Lex.rel h'
  | rel h =>
    cases hbc with
    | cons _ => exact List.Lex.rel h
    | rel h' => exact List.Lex.rel (Int.lt_trans h h')

theorem goStringLt_trichotomy (a b : List w8) : GoStringLt a b ∨ a = b ∨ GoStringLt b a := by
  unfold GoStringLt
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons y b => exact Or.inl List.Lex.nil
  | cons x a ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons y b =>
      by_cases hxy : x = y
      · subst hxy
        rcases ih b with h | h | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · have : uint.Z x ≠ uint.Z y := fun h => hxy (by word)
        rcases Int.lt_or_gt_of_ne this with h | h
        · exact Or.inl (List.Lex.rel h)
        · exact Or.inr (Or.inr (List.Lex.rel h))

/-! ## The ring -/

/-- What go-chord's `between(a, b, k)` returns: `k` strictly inside `(a, b)` going clockwise. -/
def ringBetween (a b k : List w8) : Prop :=
  if GoStringLt b a then GoStringLt a k ∨ GoStringLt k b else GoStringLt a k ∧ GoStringLt k b

/-- What go-chord's `betweenRightIncl(a, b, k)` returns: `k` inside `(a, b]` going clockwise. -/
def ringBetweenRI (a b k : List w8) : Prop :=
  if GoStringLt b a then GoStringLt a k ∨ GoStringLe k b else GoStringLt a k ∧ GoStringLe k b

instance (a b k : List w8) : Decidable (ringBetween a b k) := by
  unfold ringBetween; infer_instance

instance (a b k : List w8) : Decidable (ringBetweenRI a b k) := by
  unfold ringBetweenRI; infer_instance

/-- What chordnet's `Before(h, a, b)` returns: from `h` clockwise (`h` itself first), `a` comes
strictly before `b`. -/
def ringBefore (h a b : List w8) : Prop :=
  a ≠ b ∧ (a = h ∨ ringBetween h b a)

instance (h a b : List w8) : Decidable (ringBefore h a b) := by
  unfold ringBefore; infer_instance

/-- **Sorted clockwise from `h`**, strictly: each id strictly after the one before it. -/
def ringSorted (h : List w8) (ids : List (List w8)) : Prop :=
  ids.Pairwise (ringBefore h)

/-- `ringBefore` unfolded into the linear order: `a` before `b` from `h` iff `h ≤ a < b`,
`b < h ≤ a` or `a < b < h`. -/
theorem ringBefore_iff (h a b : List w8) :
    ringBefore h a b ↔ a ≠ b ∧
      ((GoStringLe h a ∧ GoStringLt a b) ∨ (GoStringLt b h ∧ GoStringLe h a) ∨
        (GoStringLt a b ∧ GoStringLt b h)) := by
  have irr := goStringLt_irrefl
  have tr := @goStringLt_trans
  have tri := goStringLt_trichotomy
  unfold ringBefore ringBetween GoStringLe
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    rcases tri a b with hab | hab | hab
    · rcases hc with rfl | hc
      · exact Or.inl ⟨Or.inl rfl, hab⟩
      · split at hc
        · grind
        · grind
    · exact absurd hab hne
    · rcases hc with rfl | hc
      · exact Or.inr (Or.inl ⟨hab, Or.inl rfl⟩)
      · split at hc
        · rcases hc with hc | hc
          · exact Or.inr (Or.inl ⟨by assumption, Or.inr hc⟩)
          · exact absurd (tr hab hc) (irr _)
        · exact absurd (tr hab hc.2) (irr _)
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    rcases hc with ⟨hha | hha, hab⟩ | ⟨hbh, hha | hha⟩ | ⟨hab, hbh⟩
    · exact Or.inl hha.symm
    · right
      split
      · exact Or.inl hha
      · exact ⟨hha, hab⟩
    · exact Or.inl hha.symm
    · right
      simp only [hbh, ite_true]; exact Or.inl hha
    · right
      simp only [hbh, ite_true]; exact Or.inr hab

theorem ringBefore_irrefl (h a : List w8) : ¬ ringBefore h a a := fun H => H.1 rfl

theorem ringBefore_trans {h a b c : List w8} (hab : ringBefore h a b) (hbc : ringBefore h b c) :
    ringBefore h a c := by
  have irr := goStringLt_irrefl
  have tr := @goStringLt_trans
  rw [ringBefore_iff] at *
  unfold GoStringLe at *
  grind

theorem ringBefore_total (h a b : List w8) (hne : a ≠ b) : ringBefore h a b ∨ ringBefore h b a := by
  have irr := goStringLt_irrefl
  have tr := @goStringLt_trans
  have tri := goStringLt_trichotomy
  rw [ringBefore_iff, ringBefore_iff]
  unfold GoStringLe
  have := tri a b; have := tri h a; have := tri h b
  grind

/-- The step of `ringSorted_rebase`: two ids at or after `s₀` from `v`, with `k` in `(v, s₀]`, are in
the same order from `k` as from `v`. -/
theorem ringBefore_rebase {v k s0 x y : List w8} (hk : ringBetweenRI v s0 k)
    (hx : x = s0 ∨ ringBefore v s0 x) (hy : y = s0 ∨ ringBefore v s0 y)
    (hvs : ringBefore v v s0) (hxy : ringBefore v x y) : ringBefore k x y := by
  have irr := goStringLt_irrefl
  have tr := @goStringLt_trans
  have tri := goStringLt_trichotomy
  unfold ringBetweenRI at hk
  rw [ringBefore_iff] at *
  unfold GoStringLe at *
  have := tri v s0; have := tri v k; have := tri k s0; have := tri x k; have := tri y k
  have := tri v x; have := tri v y
  split at hk <;> grind

/-- A strictly sorted list has no repeats. -/
theorem ringSorted_nodup {h : List w8} {ids : List (List w8)} (hs : ringSorted h ids) : ids.Nodup :=
  hs.imp (fun hab => hab.1)

/-- **Rebasing at a key in `(v, s₀]`**: a list sorted from `v` past `v` itself, starting with `s₀`,
is sorted from any `k` in `(v, s₀]` (`betweenRightIncl(v, s₀, k)`). -/
theorem ringSorted_rebase {v k s0 : List w8} {rest : List (List w8)}
    (hs : ringSorted v (v :: s0 :: rest)) (hk : ringBetweenRI v s0 k) :
    ringSorted k (s0 :: rest) := by
  unfold ringSorted at *
  rw [List.pairwise_cons] at hs
  obtain ⟨hv, hs⟩ := hs
  have hvs : ringBefore v v s0 := hv s0 (by simp)
  have hrest := (List.pairwise_cons.1 hs).1
  refine hs.imp_of_mem (fun {x y} hxm hym hxy => ringBefore_rebase hk ?_ ?_ hvs hxy)
  · rcases List.mem_cons.1 hxm with h | h
    · exact Or.inl h
    · exact Or.inr (hrest x h)
  · rcases List.mem_cons.1 hym with h | h
    · exact Or.inl h
    · exact Or.inr (hrest y h)

/-- A prefix of a sorted list is sorted. -/
theorem ringSorted_take {h : List w8} {ids : List (List w8)} (hs : ringSorted h ids) (n : Nat) :
    ringSorted h (ids.take n) :=
  hs.sublist (List.take_sublist n ids)

end github_com.armon.go_chord

end Perennial
