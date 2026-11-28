/-
The placements of kit.go's model, pure (notes/dsv-hraft.md, "Appends"): `Mt L k P r R` says that `r` is
the rest of a list made of `L`'s elements from the `k`-th on, in order, with some of the pending appends
`P` inserted, each at most once and only once at least its `At` elements of `L` came before it; `R` the
pending appends left (all lists of pending appends up to order). `match`'s greedy loop decides it
(`matchLoop_sound`, `matchLoop_complete`: taking the next element of `L` when it matches is never worse,
`Mt.x1`, and a pending append of the same element may stand in for another, `Mt.x3`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv

section pure
variable [GooseExts]

/-- A pending append's element. -/
abbrev pvA (p : PendA) : GoString := pendV p.1

/-- **A placement**: `r` is `L` from its `k`-th element on with some of the pending appends `P`
inserted (each after at least its `At` elements of `L`), `R` the pending appends left. -/
inductive Mt (L : List GoString) : Nat → List PendA → List GoString → List PendA → Prop where
  | done {P R : List PendA} : P.Perm R → Mt L L.length P [] R
  | log {k : Nat} {P R : List PendA} {x : GoString} {r : List GoString} :
      L[k]? = some x → Mt L (k + 1) P r R → Mt L k P (x :: r) R
  | fire {k : Nat} {P Q R : List PendA} {p : PendA} {r : List GoString} :
      P.Perm (p :: Q) → p.2 ≤ k → Mt L k Q r R → Mt L k P (pvA p :: r) R

variable {L : List GoString}

theorem Mt.done' {k : Nat} {P R : List PendA} (hk : k = L.length) (h : P.Perm R) : Mt L k P [] R :=
  hk ▸ .done h

theorem Mt.perm {k : Nat} {P P' R : List PendA} {r : List GoString} (h : Mt L k P r R)
    (hp : P.Perm P') : Mt L k P' r R := by
  induction h generalizing P' with
  | done h => exact .done (hp.symm.trans h)
  | log hx _ ih => exact .log hx (ih hp)
  | fire hP hk hm _ => exact .fire (hp.symm.trans hP) hk hm

theorem Mt.permR {k : Nat} {P R R' : List PendA} {r : List GoString} (h : Mt L k P r R)
    (hp : R.Perm R') : Mt L k P r R' := by
  induction h generalizing R' with
  | done h => exact .done (h.trans hp)
  | log hx _ ih => exact .log hx (ih hp)
  | fire hP hk _ ih => exact .fire hP hk (ih hp)

theorem getElem?_lt {k : Nat} {x : GoString} (h : L[k]? = some x) : k < L.length := by
  rcases List.getElem?_eq_some_iff.1 h with ⟨hk, -⟩; exact hk

theorem drop_of_get {k : Nat} {x : GoString} (h : L[k]? = some x) : L.drop k = x :: L.drop (k + 1) := by
  rcases List.getElem?_eq_some_iff.1 h with ⟨hk, rfl⟩
  exact List.drop_eq_getElem_cons hk

/-- The pending appends left are some of those there were. -/
theorem Mt.sub {k : Nat} {P R : List PendA} {r : List GoString} (h : Mt L k P r R) :
    ∀ x ∈ R, x ∈ P := by
  induction h with
  | done h => intro x hx; exact h.mem_iff.2 hx
  | log _ _ ih => exact ih
  | fire hP _ _ ih => intro x hx; exact hP.mem_iff.2 (List.mem_cons_of_mem _ (ih x hx))

/-- **The elements are kept**: `L`'s from `k` on and the pending ones' are the list's and the left
pending ones' (up to order). -/
theorem Mt.vals {k : Nat} {P R : List PendA} {r : List GoString} (h : Mt L k P r R) :
    (L.drop k ++ P.map pvA).Perm (r ++ R.map pvA) := by
  induction h with
  | done h => simpa using h.map pvA
  | log hx _ ih => rw [drop_of_get hx]; exact ih.cons _
  | @fire k P Q R p r hP _ _ ih =>
    exact (List.Perm.append_left _ (hP.map pvA)).trans (List.perm_middle.trans (ih.cons _))

theorem Mt.length {P R : List PendA} {r : List GoString} (h : Mt L 0 P r R) :
    r.length + R.length = L.length + P.length := by
  have := h.vals.length_eq
  simp only [List.drop_zero, List.length_append, List.length_map] at this
  omega

/-- `L` from `k` on, nothing inserted. -/
theorem Mt.all (P : List PendA) : ∀ (s : List GoString) (k : Nat), L.drop k = s → k ≤ L.length →
    Mt L k P s P := by
  intro s
  induction s with
  | nil =>
    intro k hs hk
    have : L.length ≤ k := by
      have := congrArg List.length hs; simp at this; omega
    exact .done' (by omega) (.refl _)
  | cons x s ih =>
    intro k hs hk
    have hlt : k < L.length := by
      have := congrArg List.length hs; simp at this; omega
    have e := List.drop_eq_getElem_cons hlt
    rw [hs] at e
    obtain ⟨hx, hs'⟩ := List.cons.inj e
    refine .log ?_ (ih (k + 1) hs'.symm (by omega))
    rw [List.getElem?_eq_getElem hlt, hx]

/-- The placement goes on with a pending append left (at the end, after all of `L`). -/
theorem Mt.snoc {k : Nat} {P R : List PendA} {r : List GoString} (h : Mt L k P r R) :
    ∀ {p : PendA} {R' : List PendA}, R.Perm (p :: R') → p.2 ≤ L.length →
      Mt L k P (r ++ [pvA p]) R' := by
  induction h with
  | done h => intro p R' hR hp; exact .fire (h.trans hR) hp (.done (.refl _))
  | log hx _ ih => intro p R' hR hp; exact .log hx (ih hR hp)
  | fire hP hk _ ih => intro p R' hR hp; exact .fire hP hk (ih hR hp)

/-- A pending append that never fires rides along. -/
theorem Mt.cons_both {k : Nat} {P R : List PendA} {r : List GoString} (h : Mt L k P r R)
    (q : PendA) : Mt L k (q :: P) r (q :: R) := by
  induction h with
  | done h => exact .done (h.cons q)
  | log hx _ ih => exact .log hx ih
  | @fire k P Q R p r hP hk _ ih => exact .fire ((hP.cons q).trans (List.Perm.swap p q Q)) hk ih

/-- **An exchange**: a pending append `p` of the next element of `L` (allowed there) may take
`L`'s element's place, which is then matched next. -/
theorem Mt.x2 {k : Nat} {Q R : List PendA} {r : List GoString} (h : Mt L k Q r R) :
    ∀ {x : GoString} {p : PendA}, L[k]? = some x → pvA p = x → p.2 ≤ k →
      Mt L (k + 1) (p :: Q) r R := by
  induction h with
  | done _ => intro x p hx; rw [List.getElem?_eq_none (Nat.le_refl _)] at hx; cases hx
  | @log k P R y r hy hm _ =>
    intro x p hx hp hk
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    rw [← hp]
    exact .fire (.refl _) (by omega) hm
  | @fire k P Q R p' r hP hk' _ ih =>
    intro x p hx hp hk
    exact .fire ((hP.cons p).trans (List.Perm.swap p' p Q)) (by omega) (ih hx hp hk)

/-- **Taking the next element of `L` when it matches is never worse.** -/
theorem Mt.x1 {k : Nat} {P R : List PendA} {x : GoString} {r : List GoString}
    (h : Mt L k P (x :: r) R) (hx : L[k]? = some x) : Mt L (k + 1) P r R := by
  cases h with
  | log _ hm => exact hm
  | fire hP hk hm => exact (hm.x2 hx rfl hk).perm hP.symm

/-- A pending append of the same element, allowed by now, may stand in for another. -/
theorem Mt.x3 {k : Nat} {P R : List PendA} {r : List GoString} (h : Mt L k P r R) :
    ∀ {p0 p : PendA} {S : List PendA}, P.Perm (p0 :: S) → pvA p = pvA p0 → p.2 ≤ k →
      ∃ R', Mt L k (p :: S) r R' := by
  induction h with
  | done _ => intro p0 p S _ _ _; exact ⟨_, .done (.refl _)⟩
  | log hx _ ih =>
    intro p0 p S hP hv hk
    obtain ⟨R', h'⟩ := ih hP hv (by omega)
    exact ⟨R', .log hx h'⟩
  | @fire k P Q R p' r hP' hk' hm ih =>
    intro p0 p S hP hv hk
    by_cases he : p' = p0
    · subst he
      have hQS : Q.Perm S := (hP'.symm.trans hP).cons_inv
      refine ⟨R, ?_⟩
      rw [← hv]
      exact .fire (.refl _) hk (hm.perm hQS)
    · have hmem : p' ∈ S := by
        have := hP.mem_iff.1 (hP'.mem_iff.2 List.mem_cons_self)
        rcases List.mem_cons.1 this with h | h
        · exact absurd h he
        · exact h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hmem
      have hQ : Q.Perm (p0 :: (s ++ t)) :=
        (hP'.symm.trans (hP.trans ((List.perm_middle.cons p0).trans (List.Perm.swap p' p0 _)))).cons_inv
      obtain ⟨R', h'⟩ := ih hQ hv hk
      exact ⟨R', .fire ((List.perm_middle.cons p).trans (List.Perm.swap p' p _)) hk' h'⟩

/-- `x3` for two views of the pending appends: `p` fired out of `P` leaves `Q`, `p0` out of it `E`. -/
theorem Mt.swapIn {k : Nat} {P Q E R : List PendA} {p p0 : PendA} {r : List GoString}
    (hm : Mt L k Q r R) (hP : P.Perm (p :: Q)) (hE : P.Perm (p0 :: E)) (hv : pvA p = pvA p0)
    (hk : p.2 ≤ k) : ∃ R', Mt L k E r R' := by
  by_cases he : p0 = p
  · subst he
    exact ⟨R, hm.perm (hP.symm.trans hE).cons_inv⟩
  · have hmem : p0 ∈ Q := by
      rcases List.mem_cons.1 (hP.mem_iff.1 (hE.mem_iff.2 List.mem_cons_self)) with h | h
      · exact absurd h he
      · exact h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hmem
    obtain ⟨R', h'⟩ := hm.x3 List.perm_middle hv hk
    refine ⟨R', h'.perm ?_⟩
    exact ((hE.symm.trans (hP.trans ((List.perm_middle.cons p).trans (List.Perm.swap p0 p _))))).cons_inv.symm

/-- A list is a permutation of its `j`-th element and the rest. -/
theorem perm_eraseIdx {α : Type} {P : List α} {j : Nat} (h : j < P.length) :
    P.Perm (P[j] :: P.eraseIdx j) := by
  have e := List.take_append_drop j P
  rw [List.drop_eq_getElem_cons h] at e
  rw [List.eraseIdx_eq_take_drop_succ]
  have h2 : (P.take j ++ P[j] :: P.drop (j + 1)).Perm (P[j] :: (P.take j ++ P.drop (j + 1))) :=
    List.perm_middle
  rw [e] at h2
  exact h2

/-- **`match`'s loop is sound**: what it accepts is a placement. -/
theorem matchLoop_sound : ∀ (r : List GoString) (k : Nat) (P P' : List PendA),
    matchLoop L k P r = some (L.length, P') → Mt L k P r P' := by
  intro r
  induction r with
  | nil =>
    intro k P P' h
    simp only [matchLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hk, rfl⟩ := h
    exact .done' hk (.refl _)
  | cons x r ih =>
    intro k P P' h
    simp only [matchLoop] at h
    split at h
    · next hx => exact .log hx (ih _ _ _ h)
    · split at h
      · next j hj =>
        obtain ⟨hlt, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
        simp only [decide_eq_true_eq] at hpred
        rw [← hpred.1]
        exact .fire (perm_eraseIdx hlt) hpred.2 (ih _ _ _ h)
      · cases h

/-- **`match`'s greedy loop is complete**: it accepts every placement. -/
theorem matchLoop_complete : ∀ (r : List GoString) (k : Nat) (P R : List PendA),
    Mt L k P r R → ∃ P', matchLoop L k P r = some (L.length, P') := by
  intro r
  induction r with
  | nil =>
    intro k P R h
    cases h
    exact ⟨P, by simp [matchLoop]⟩
  | cons x r ih =>
    intro k P R h
    simp only [matchLoop]
    split
    · next hx => exact ih _ _ _ (h.x1 hx)
    · next hx =>
      cases h with
      | log hx' _ => exact absurd hx' hx
      | @fire _ _ Q _ p _ hP hk hm =>
        cases hf : P.findIdx? (fun q => decide (pendV q.1 = pvA p ∧ q.2 ≤ k)) with
        | none =>
          exfalso
          have := List.findIdx?_eq_none_iff.1 hf p (hP.mem_iff.2 List.mem_cons_self)
          simp [hk] at this
        | some j =>
          simp only
          obtain ⟨hlt, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨R', h'⟩ := hm.swapIn hP (perm_eraseIdx hlt) hpred.1.symm hk
          exact ih _ _ _ h'

/-- A pending append whose `At` is `|L|` (an unknown put's, made now) fires only after all of `L`:
the placement is one without it, then fires at the end. -/
theorem Mt.split_q {k : Nat} {P' R' : List PendA} {r : List GoString} (h : Mt L k P' r R') :
    ∀ {q : PendA} {P : List PendA}, P'.Perm (q :: P) → q.2 = L.length → k ≤ L.length →
      ∃ r1 r2 R1, r = r1 ++ r2 ∧ Mt L k P r1 R1 ∧ Mt L L.length (q :: R1) r2 R' := by
  induction h with
  | done h =>
    intro q P hq _ _
    exact ⟨[], [], P, rfl, .done (.refl _), .done (hq.symm.trans h)⟩
  | @log k P' R' x r hx _ ih =>
    intro q P hq hqa _
    have := getElem?_lt hx
    obtain ⟨r1, r2, R1, rfl, h1, h2⟩ := ih hq hqa (by omega)
    exact ⟨x :: r1, r2, R1, rfl, .log hx h1, h2⟩
  | @fire k P' Q R' p r hP hk' hm ih =>
    intro q P hq hqa hk
    by_cases he : p = q
    · subst he
      have hkL : k = L.length := by omega
      have hQP : Q.Perm P := (hP.symm.trans hq).cons_inv
      refine ⟨[], pvA p :: r, P, rfl, .done' hkL (.refl _), ?_⟩
      exact .fire (.refl _) (by omega) (by rw [← hkL]; exact hm.perm hQP)
    · have hmem : p ∈ P := by
        rcases List.mem_cons.1 (hq.mem_iff.1 (hP.mem_iff.2 List.mem_cons_self)) with h | h
        · exact absurd h he
        · exact h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hmem
      have hQ : Q.Perm (q :: (s ++ t)) :=
        (hP.symm.trans (hq.trans ((List.perm_middle.cons q).trans (List.Perm.swap p q _)))).cons_inv
      obtain ⟨r1, r2, R1, rfl, h1, h2⟩ := ih hQ hqa hk
      exact ⟨pvA p :: r1, r2, R1, rfl, .fire List.perm_middle hk' h1, h2⟩

/-- A placement in `L ++ [v]`: one in `L`, then `v`, then fires. -/
theorem Mt.split_put {v : GoString} {k : Nat} {P R : List PendA} {r : List GoString}
    (h : Mt (L ++ [v]) k P r R) (hk : k ≤ L.length) :
    ∃ r1 r2 R1, r = r1 ++ v :: r2 ∧ Mt L k P r1 R1 ∧ Mt (L ++ [v]) (L ++ [v]).length R1 r2 R := by
  induction h with
  | done _ =>
    exfalso
    have : (L ++ [v]).length = L.length + 1 := by simp
    omega
  | @log k P R x r hx hm ih =>
    by_cases hkl : k < L.length
    · rw [List.getElem?_append_left hkl] at hx
      obtain ⟨r1, r2, R1, rfl, h1, h2⟩ := ih (by omega)
      exact ⟨x :: r1, r2, R1, rfl, .log hx h1, h2⟩
    · have hkL : k = L.length := by omega
      subst hkL
      rw [List.getElem?_append_right (Nat.le_refl _)] at hx
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨[], r, P, rfl, .done (.refl _), by simpa using hm⟩
  | @fire k P Q R p r hP hk' _ ih =>
    obtain ⟨r1, r2, R1, rfl, h1, h2⟩ := ih hk
    exact ⟨pvA p :: r1, r2, R1, rfl, .fire hP hk' h1, h2⟩

/-- A placement in `L` gives one in `L ++ [v]`, with `v` at its end. -/
theorem Mt.snoc_log {v : GoString} {k : Nat} {P R : List PendA} {r : List GoString}
    (h : Mt L k P r R) : Mt (L ++ [v]) k P (r ++ [v]) R := by
  induction h with
  | done h =>
    exact .log (by simp) (.done' (by simp) h)
  | log hx _ ih =>
    exact .log (by rw [List.getElem?_append_left (getElem?_lt hx)]; exact hx) ih
  | fire hP hk _ ih => exact .fire hP hk ih

/-- Pending appends whose `At` is `|M|` fire only after all of `M`. -/
theorem Mt.late {M : List GoString} {k : Nat} {P R : List PendA} {r : List GoString}
    (h : Mt M k P r R) (hP : ∀ p ∈ P, p.2 = M.length) (hk : k ≤ M.length) :
    ∃ r2, r = M.drop k ++ r2 ∧ Mt M M.length P r2 R := by
  induction h with
  | done h => exact ⟨[], by simp, .done h⟩
  | log hx _ ih =>
    obtain ⟨r2, rfl, h2⟩ := ih hP (by have := getElem?_lt hx; omega)
    exact ⟨r2, by rw [drop_of_get hx]; rfl, h2⟩
  | @fire k P Q R p r hP' hk' hm _ =>
    have hkM : k = M.length := by
      have := hP p (hP'.mem_iff.2 List.mem_cons_self); omega
    subst hkM
    exact ⟨pvA p :: r, by simp, .fire hP' hk' hm⟩

/-- Every element of a placement is `L`'s or a pending append's. -/
theorem Mt.elems {k : Nat} {P R : List PendA} {r : List GoString} (h : Mt L k P r R)
    {Φ : GoString → Prop} (hL : ∀ v ∈ L, Φ v) (hP : ∀ p ∈ P, Φ (pvA p)) : ∀ v ∈ r, Φ v := by
  induction h with
  | done _ => intro v hv; cases hv
  | log hx _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hL _ (List.mem_of_getElem? hx)
    · exact ih hP v hv
  | fire hP' _ _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hP _ (hP'.mem_iff.2 List.mem_cons_self)
    · exact ih (fun q hq => hP q (hP'.mem_iff.2 (List.mem_cons_of_mem _ hq))) v hv

end pure

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
