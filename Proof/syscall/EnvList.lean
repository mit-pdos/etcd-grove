/-
The entries `os.Environ` returns for the launch environment `l` (`envList l`), and how they agree with
`os.Getenv`'s values (`Fs.envOf l`): a non-empty value is an entry's (`envOf_mem_envList`), and an entry
with a non-empty key holds that key's value (`eq_of_mem_envList`). Pure; untrusted (vocabulary of
`Spec/syscall/Environ.lean`, whose Go model computes it).
-/
module

public import GooseLang.Ext.Fs.Impl

@[expose] public section

namespace Perennial
namespace EtcdGrove

open Fs

/-- `os.Environ` leaves the entry `e` out after the entries `before`: it is empty, or its key (the text
before its first `=`, the empty text included) is an earlier entry's. -/
def envHidden (before : List GoString) (e : GoString) : Bool :=
  decide (e = [] ∨ (envKey e ≠ none ∧ ∃ e' ∈ before, envKey e' = envKey e))

/-- The entries of `l`, following `before`, that `os.Environ` returns. -/
def envListFrom (before : List GoString) : List GoString → List GoString
  | [] => []
  | e :: l =>
    if envHidden before e then envListFrom (before ++ [e]) l
    else e :: envListFrom (before ++ [e]) l

/-- What `os.Environ` returns for the environment `l`: its entries in order, but the empty ones and
those whose key is an earlier entry's. -/
def envList (l : List GoString) : List GoString := envListFrom [] l

/-! ## Entries, keys and values -/

theorem envKey_cons (c : w8) (e : GoString) :
    envKey (c :: e) = if c = 61#8 then some [] else (envKey e).map (c :: ·) := by
  unfold envKey
  by_cases hc : c = 61#8
  · subst hc; simp
  · by_cases he : 61#8 ∈ e
    · simp [hc, he]
    · simp [hc, he, Ne.symm hc]

/-- An entry with a key is `key=value`. -/
theorem eq_of_envKey {e k : GoString} (h : envKey e = some k) :
    e = k ++ 61#8 :: (e.dropWhile (· ≠ 61#8)).drop 1 := by
  induction e generalizing k with
  | nil => simp [envKey] at h
  | cons c e ih =>
    rw [envKey_cons] at h
    by_cases hc : c = 61#8
    · subst hc; simp at h; subst h; simp
    · rw [ite_eq_right hc] at h
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih hk'
      simp only [List.dropWhile_cons, hc, ne_eq, not_false_eq_true, decide_true, ite_true,
        List.cons_append, List.cons.injEq, true_and]
      exact this

/-! ## `os.Environ` and `os.Getenv` agree -/

theorem envOf_empty_key (l : List GoString) : envOf l [] = [] := by
  unfold envOf
  rw [List.find?_eq_none.mpr (by simp)]

theorem envOf_mem_from (k : GoString) (l before : List GoString)
    (hb : ∀ e ∈ before, envKey e ≠ some k) (h : envOf l k ≠ []) :
    k ++ 61#8 :: envOf l k ∈ envListFrom before l := by
  induction l generalizing before with
  | nil => exact absurd rfl h
  | cons e l ih =>
    have hk : k ≠ [] := by
      rintro rfl; exact h (envOf_empty_key _)
    by_cases he : envKey e = some k
    · have hv : envOf (e :: l) k = (e.dropWhile (· ≠ 61#8)).drop 1 := by
        simp [envOf, hk, he]
      have hh : envHidden before e = false := by
        unfold envHidden
        rw [decide_eq_false_iff_not]
        rintro (rfl | ⟨-, e', he', hkk⟩)
        · simp [envKey] at he
        · exact hb e' he' (hkk.trans he)
      rw [hv, ← eq_of_envKey he]
      simp [envListFrom, hh]
    · have hv : envOf (e :: l) k = envOf l k := by
        simp [envOf, he]
      rw [hv] at h ⊢
      have := ih (before ++ [e]) (by
        intro e' he'
        rcases List.mem_append.mp he' with he' | he'
        · exact hb e' he'
        · rw [List.mem_singleton.mp he']; exact he) h
      unfold envListFrom
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

/-- **A variable `os.Getenv` finds is listed by `os.Environ`**, with that value. -/
theorem envOf_mem_envList {l : List GoString} {k : GoString} (h : envOf l k ≠ []) :
    k ++ 61#8 :: envOf l k ∈ envList l :=
  envOf_mem_from k l [] (by simp) h

theorem eq_of_mem_from {k e : GoString} (hk : k ≠ []) (hek : envKey e = some k)
    (l before : List GoString) (h : e ∈ envListFrom before l) :
    (∀ e' ∈ before, envKey e' ≠ some k) ∧ e = k ++ 61#8 :: envOf l k := by
  induction l generalizing before with
  | nil => simp [envListFrom] at h
  | cons x l ih =>
    have hrest : e ∈ envListFrom (before ++ [x]) l →
        (∀ e' ∈ before, envKey e' ≠ some k) ∧ e = k ++ 61#8 :: envOf (x :: l) k := by
      intro h
      obtain ⟨h1, h2⟩ := ih _ h
      have hx : envKey x ≠ some k := h1 x (by simp)
      refine ⟨fun e' he' => h1 e' (by simp [he']), ?_⟩
      have hv : envOf (x :: l) k = envOf l k := by simp [envOf, hx]
      rw [hv]; exact h2
    unfold envListFrom at h
    split at h
    · exact hrest h
    · rename_i hh
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨fun e' he' hk' => hh ?_, ?_⟩
        · unfold envHidden
          exact decide_eq_true (.inr ⟨by simp [hek], e', he', hk'.trans hek.symm⟩)
        · have hv : envOf (e :: l) k = (e.dropWhile (· ≠ 61#8)).drop 1 := by
            simp [envOf, hk, hek]
          rw [hv]; exact eq_of_envKey hek
      · exact hrest h

/-- **An entry of `os.Environ` with a non-empty key holds the value `os.Getenv` finds for it.** -/
theorem eq_of_mem_envList {l : List GoString} {k e : GoString} (hk : k ≠ []) (hek : envKey e = some k)
    (h : e ∈ envList l) : e = k ++ 61#8 :: envOf l k :=
  (eq_of_mem_from hk hek l [] h).2

theorem mem_of_mem_from {e : GoString} (l before : List GoString) (h : e ∈ envListFrom before l) : e ∈ l := by
  induction l generalizing before with
  | nil => exact h
  | cons a l ih =>
    unfold envListFrom at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

/-- An entry `os.Environ` lists is one of the environment's. -/
theorem mem_of_mem_envList {l : List GoString} {e : GoString} (h : e ∈ envList l) : e ∈ l :=
  mem_of_mem_from l [] h

/-! ## The Go model's loops: `copyenv` blanks the entries left out -/

/-- `l`, following `before`, with every entry left out blanked. -/
def envBlankFrom (before : List GoString) : List GoString → List GoString
  | [] => []
  | e :: l => (if envHidden before e then [] else e) :: envBlankFrom (before ++ [e]) l

theorem envBlankFrom_snoc (before l : List GoString) (e : GoString) :
    envBlankFrom before (l ++ [e]) =
      envBlankFrom before l ++ [if envHidden (before ++ l) e then [] else e] := by
  induction l generalizing before with
  | nil => simp [envBlankFrom]
  | cons x l ih => simp [envBlankFrom, ih]

theorem envBlankFrom_length (before l : List GoString) :
    (envBlankFrom before l).length = l.length := by
  induction l generalizing before with
  | nil => rfl
  | cons x l ih => simp [envBlankFrom, ih]

theorem envBlankFrom_filter (before l : List GoString) :
    (envBlankFrom before l).filter (fun e => !decide (e = [])) = envListFrom before l := by
  induction l generalizing before with
  | nil => rfl
  | cons x l ih =>
    unfold envBlankFrom envListFrom
    by_cases hh : envHidden before x = true
    · simp [hh, ih]
    · have hx : x ≠ [] := by
        rintro rfl; exact hh (by simp [envHidden])
      simp [hh, hx, ih]

/-- What the scan for the first `=` finds: none, or the key before it. -/
theorem envKey_eq_none {e : GoString} (h : ∀ k < e.length, e[k]? ≠ some 61#8) : envKey e = none := by
  unfold envKey
  rw [ite_eq_right]
  intro hm
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
  exact h k hk (by rw [List.getElem?_eq_getElem hk, he])

theorem envKey_eq_take {e : GoString} {j : Nat} (hj : e[j]? = some 61#8)
    (h : ∀ k < j, e[k]? ≠ some 61#8) : envKey e = some (e.take j) := by
  induction e generalizing j with
  | nil => simp at hj
  | cons c e ih =>
    rw [envKey_cons]
    cases j with
    | zero => simp at hj; simp [hj]
    | succ j =>
      have hc : c ≠ 61#8 := by have := h 0 (by omega); simpa using this
      rw [ite_eq_right hc, ih (j := j) (by simpa using hj)
        (fun k hk => by have := h (k + 1) (by omega); simpa using this)]
      simp

/-- The array during `copyenv`: the first `i` entries done. -/
def envBlankAt (l : List GoString) (i : Nat) : List GoString :=
  envBlankFrom [] (l.take i) ++ l.drop i

theorem envBlankAt_zero (l : List GoString) : envBlankAt l 0 = l := by simp [envBlankAt, envBlankFrom]

theorem envBlankAt_length (l : List GoString) (i : Nat) : (envBlankAt l i).length = l.length := by
  simp only [envBlankAt, List.length_append, envBlankFrom_length, List.length_take, List.length_drop]
  omega

theorem envBlankAt_getElem? {l : List GoString} {i : Nat} {e : GoString} (he : l[i]? = some e) :
    (envBlankAt l i)[i]? = some e := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp he).1
  have hl : (envBlankFrom [] (l.take i)).length = i := by
    rw [envBlankFrom_length, List.length_take]; omega
  unfold envBlankAt
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_drop, Nat.add_zero, he]

theorem envBlankAt_succ {l : List GoString} {i : Nat} {e : GoString} (he : l[i]? = some e) :
    envBlankAt l (i + 1) =
      (envBlankAt l i).set i (if envHidden (l.take i) e then [] else e) := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp he).1
  have hl : (envBlankFrom [] (l.take i)).length = i := by
    rw [envBlankFrom_length, List.length_take]; omega
  have hd : l.drop i = e :: l.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, (List.getElem?_eq_some_iff.mp he).2]
  have ht : l.take (i + 1) = l.take i ++ [e] := by rw [List.take_add_one, he]; rfl
  unfold envBlankAt
  rw [ht, envBlankFrom_snoc, hd, List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.set_cons_zero, List.append_assoc, List.nil_append]
  rfl

/-- An entry kept: the array is as it was. -/
theorem envBlankAt_succ_keep {l : List GoString} {i : Nat} {e : GoString} (he : l[i]? = some e)
    (hh : envKey e = none ∨ ∀ e' ∈ l.take i, envKey e' ≠ envKey e) :
    envBlankAt l (i + 1) = envBlankAt l i := by
  have hv : (if envHidden (l.take i) e then [] else e) = e := by
    by_cases hh' : envHidden (l.take i) e = true
    · rw [ite_eq_left hh']
      rcases of_decide_eq_true hh' with h | ⟨h1, e', he', h2⟩
      · exact h.symm
      · rcases hh with h | h
        · exact absurd h h1
        · exact absurd h2 (h e' he')
    · rw [ite_eq_right hh']
  rw [envBlankAt_succ he, hv]
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp (envBlankAt_getElem? he)
  rw [← h2]
  exact List.set_getElem_self h1

/-- An entry whose key an earlier one has: blanked. -/
theorem envBlankAt_succ_blank {l : List GoString} {i : Nat} {e : GoString} (he : l[i]? = some e)
    (h1 : envKey e ≠ none) (h2 : ∃ e' ∈ l.take i, envKey e' = envKey e) :
    envBlankAt l (i + 1) = (envBlankAt l i).set i [] := by
  rw [envBlankAt_succ he, ite_eq_left (show envHidden (l.take i) e = true from
    decide_eq_true (.inr ⟨h1, h2⟩))]

theorem envBlankAt_all (l : List GoString) :
    (envBlankAt l l.length).filter (fun e => !decide (e = [])) = envList l := by
  unfold envBlankAt envList
  rw [List.take_length, List.drop_length, List.append_nil, envBlankFrom_filter]

end EtcdGrove
end Perennial
