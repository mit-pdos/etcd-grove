/-
The equivalence check of `notes/axiom-review/szcrash-restate.md`, (2): a standalone model (no
imports; `lean Equiv.lean` checks it) of the size part of `OsFile` before the restatement
(`size`, `sizeLo`, `sizeHi`, `szCrash`, as of `feaf2f0790`) and after (`size`, `crashSizes`),
driven by the same operations (`ofDisk`, `synced`, `land`). On every reachable pair:
* `adm_iff`: the sizes `CrashFile` admits with no change in flight on the file are the same;
* `admI_iff`: with one change in flight (the only case the semantics reaches: a change's first step
  is stuck while another is in flight on the file), the same, for an `ftruncate` and otherwise;
* `zero_iff`: the zeroing clause's bound is the same.
Not part of the build; a check of the restatement, not of the semantics.
-/

structure Old where
  size : Nat
  lo : Nat
  hi : Nat
  sc : Nat → Prop

structure New where
  size : Nat
  cs : Nat → Prop

inductive Op
  | disk (sz : Nat)
  | sync
  | land (trunc : Bool) (sz : Nat)

/-- Before: `ofDisk`, `synced`, `land` of `feaf2f0790`. -/
def Old.step (f : Old) : Op → Old
  | .disk sz => ⟨sz, sz, sz, fun s => s = sz⟩
  | .sync => ⟨f.size, f.size, f.size, fun s => s = f.size⟩
  | .land t sz => ⟨sz, min f.lo sz, max f.hi sz, fun s => f.sc s ∨
      (if t then s = sz else min f.size sz ≤ s ∧ s ≤ max f.size sz)⟩

/-- After: the restated `ofDisk`, `synced`, `land`. -/
def New.step (f : New) : Op → New
  | .disk sz => ⟨sz, fun s => s = sz⟩
  | .sync => ⟨f.size, fun s => s = f.size⟩
  | .land t sz => ⟨sz, fun s => f.cs s ∨
      (if t then s = sz else min f.size sz ≤ s ∧ s ≤ max f.size sz)⟩

/-- What holds of every pair reached from a boot by the same operations. -/
def Inv (o : Old) (n : New) : Prop :=
  o.size = n.size ∧ (∀ s, o.sc s ↔ n.cs s) ∧ o.sc o.lo ∧ o.sc o.hi ∧ o.sc o.size ∧
    ∀ s, o.sc s → o.lo ≤ s ∧ s ≤ o.hi

theorem inv_disk (o : Old) (n : New) (sz : Nat) : Inv (o.step (.disk sz)) (n.step (.disk sz)) := by
  simp only [Inv, Old.step, New.step]
  exact ⟨rfl, fun _ => Iff.rfl, rfl, rfl, rfl, fun s h => by omega⟩

theorem inv_step {o : Old} {n : New} (h : Inv o n) (op : Op) : Inv (o.step op) (n.step op) := by
  obtain ⟨hs, hsc, hlo, hhi, hsz, hb⟩ := h
  cases op with
  | disk sz => exact inv_disk o n sz
  | sync =>
    simp only [Inv, Old.step, New.step]
    exact ⟨hs, fun s => by rw [hs], rfl, rfl, rfl, fun s h => by omega⟩
  | land t sz =>
    simp only [Inv, Old.step, New.step]
    have hb0 := hb _ hsz
    refine ⟨rfl, fun s => by rw [hsc s, hs], ?_, ?_, ?_, ?_⟩
    · by_cases hl : o.lo ≤ sz
      · exact .inl (by rw [Nat.min_eq_left hl]; exact hlo)
      · right; rw [Nat.min_eq_right (by omega)]; split <;> omega
    · by_cases hl : sz ≤ o.hi
      · exact .inl (by rw [Nat.max_eq_left hl]; exact hhi)
      · right; rw [Nat.max_eq_right (by omega)]; split <;> omega
    · right; split <;> omega
    · intro s h
      rcases h with h | h
      · have := hb s h; omega
      · split at h <;> omega

/-- The pairs a boot and a sequence of operations reach. -/
def run (o : Old) (n : New) : List Op → Old × New
  | [] => (o, n)
  | op :: ops => run (o.step op) (n.step op) ops

theorem inv_run (o0 : Old) (n0 : New) (sz : Nat) (ops : List Op) :
    Inv (run (o0.step (.disk sz)) (n0.step (.disk sz)) ops).1
      (run (o0.step (.disk sz)) (n0.step (.disk sz)) ops).2 := by
  suffices ∀ o n, Inv o n → Inv (run o n ops).1 (run o n ops).2 from this _ _ (inv_disk o0 n0 sz)
  induction ops with
  | nil => exact fun o n h => h
  | cons op ops ih => exact fun o n h => ih _ _ (inv_step h op)

/-- Before, no change in flight: `CrashFile`'s size clause of `feaf2f0790` without its in-flight
disjuncts. -/
def Old.adm (o : Old) (sz : Nat) : Prop :=
  o.lo ≤ sz ∧ sz ≤ o.hi ∧ (sz = o.size ∨ sz = o.lo ∨ o.sc sz)

/-- Before, one change in flight on the file, an `ftruncate` (`t`) or not, of target `tg`. -/
def Old.admI (o : Old) (t : Bool) (tg sz : Nat) : Prop :=
  (o.lo ≤ sz ∨ tg ≤ sz) ∧ (sz ≤ o.hi ∨ sz ≤ tg) ∧
    (sz = o.size ∨ sz = o.lo ∨ o.sc sz ∨ (t = true → sz = tg))

/-- After, one change in flight. -/
def New.admI (n : New) (t : Bool) (tg sz : Nat) : Prop :=
  n.cs sz ∨ (if t then sz = tg else ∃ s, n.cs s ∧ min s tg ≤ sz ∧ sz ≤ max s tg)

theorem adm_iff {o : Old} {n : New} (h : Inv o n) (sz : Nat) : o.adm sz ↔ n.cs sz := by
  obtain ⟨hs, hsc, hlo, hhi, hsz, hb⟩ := h
  rw [← hsc]
  constructor
  · rintro ⟨-, -, h | h | h⟩
    · exact h ▸ hsz
    · exact h ▸ hlo
    · exact h
  · intro h; have := hb _ h; exact ⟨this.1, this.2, .inr (.inr h)⟩

theorem admI_iff {o : Old} {n : New} (h : Inv o n) (t : Bool) (tg sz : Nat) :
    o.admI t tg sz ↔ n.admI t tg sz := by
  obtain ⟨hs, hsc, hlo, hhi, hsz, hb⟩ := h
  have hlh := hb _ hlo
  simp only [Old.admI, New.admI, ← hsc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    cases t with
    | true =>
      rcases h3 with h | h | h | h
      · exact .inl (h ▸ hsz)
      · exact .inl (h ▸ hlo)
      · exact .inl h
      · exact .inr (h rfl)
    | false =>
      right
      show ∃ s, o.sc s ∧ min s tg ≤ sz ∧ sz ≤ max s tg
      by_cases hle : sz ≤ tg
      · exact ⟨o.lo, hlo, by omega, by omega⟩
      · exact ⟨o.hi, hhi, by omega, by omega⟩
  · rintro (h | h)
    · have := hb _ h; exact ⟨.inl this.1, .inl this.2, .inr (.inr (.inl h))⟩
    · cases t with
      | true =>
        have h : sz = tg := h
        exact ⟨.inr (by omega), .inr (by omega), .inr (.inr (.inr fun _ => h))⟩
      | false =>
        obtain ⟨s, hs', h1, h2⟩ := (h : ∃ s, o.sc s ∧ min s tg ≤ sz ∧ sz ≤ max s tg)
        have := hb s hs'
        refine ⟨?_, ?_, .inr (.inr (.inr fun h => nomatch h))⟩
        · by_cases hle : s ≤ tg
          · left; omega
          · right; omega
        · by_cases hle : s ≤ tg
          · right; omega
          · left; omega

theorem zero_iff {o : Old} {n : New} (h : Inv o n) (b : Nat) :
    o.lo ≤ b ↔ ∃ s, n.cs s ∧ s ≤ b := by
  obtain ⟨-, hsc, hlo, -, -, hb⟩ := h
  constructor
  · intro hl; exact ⟨o.lo, (hsc _).1 hlo, hl⟩
  · rintro ⟨s, hs', hl⟩; have := hb s ((hsc s).2 hs'); omega
