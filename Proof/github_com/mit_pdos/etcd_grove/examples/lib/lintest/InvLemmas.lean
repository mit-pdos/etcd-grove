/-
Lean-first (no Rocq counterpart).

# lintest: the ghost log's steps, in pure terms (2026-10-14)

`InvOk` (`Defs.lean`) is preserved by the two events of a client's loop: a clock reading
(`InvOk.read`: the clock moves forward, the client records the value it read) and an
operation's linearization point (`InvOk.commit`: the operation is appended to the log with
the clock's current value, and to the client's records). What a client learns from it
(`InvOk.lr_le'`, `InvOk.recs_le`): its last reading and the `τ`s of its records are at most
the clock's current value. The library may return an output other than the one it committed,
when the model cannot tell them apart (`InvOk.swap`: the client's last record and its log entry
take the returned output; `applySpec`, `Defs.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest

open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section pure
variable {σ α : Type}

theorem run_append_one (M : SeqModel σ α) (s0 : σ) (l : List α) (a : α) :
    run M s0 (l ++ [a]) = (run M s0 l).bind (M.step · a) := by
  induction l generalizing s0 with
  | nil =>
    simp only [List.nil_append, run, Option.bind_some]
    cases M.step s0 a <;> rfl
  | cons b l ih =>
    simp only [List.cons_append, run]
    cases M.step s0 b with
    | none => rfl
    | some s1 => exact ih s1

theorem clientRecs_append (c : Nat) (Lc : List (α × Int)) (p : α × Int) :
    clientRecs c (Lc ++ [p]) = clientRecs c Lc ++ [⟨c, Lc.length, p.1, p.2⟩] := by
  simp [clientRecs, List.mapIdx_append]

/-- Running the model over two lists of steps it cannot tell apart, pointwise. -/
theorem run_map_congr {β : Type} (M : SeqModel σ α) (f g : β → α) (l : List β)
    (h : ∀ x ∈ l, ∀ s, M.step s (f x) = M.step s (g x)) (s0 : σ) :
    run M s0 (l.map f) = run M s0 (l.map g) := by
  induction l generalizing s0 with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, run]
    rw [h b (List.mem_cons_self ..) s0]
    cases M.step s0 (g b) with
    | none => rfl
    | some s1 => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) s1

/-- Two models stepping every step of a list alike run it alike. -/
theorem run_congr (M M' : SeqModel σ α) (l : List α) (h : ∀ x ∈ l, ∀ s, M.step s x = M'.step s x)
    (s0 : σ) : run M s0 l = run M' s0 l := by
  induction l generalizing s0 with
  | nil => rfl
  | cons b l ih =>
    simp only [run]
    rw [h b (List.mem_cons_self ..) s0]
    cases M'.step s0 b with
    | none => rfl
    | some s1 => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) s1

end pure

section ghost
variable [GooseExts] {σ α : Type} {M : SeqModel σ α} {n : Nat} {s : σ} {t : w64}
  {L : List (LinRec α)} {Ls : GMap Nat (ClientV α)}

theorem toRecs_append (c : Nat) (Lc : List (α × w64)) (p : α × w64) :
    toRecs c (Lc ++ [p]) = toRecs c Lc ++ [⟨c, Lc.length, p.1, sint.Z p.2⟩] := by
  simp only [toRecs, List.map_append, List.map_cons, List.map_nil, clientRecs_append,
    List.length_map]

theorem recsOf_insert (c c' : Nat) (v : ClientV α) :
    recsOf (Ls.insert c v) c' = if c = c' then v.1 else recsOf Ls c' := by
  unfold recsOf
  rw [GMap.lookup_insert_eq_iff]
  split <;> rfl

/-- A client's last clock reading is at most the clock's value. -/
theorem InvOk.lr_le' (H : InvOk M n s t L Ls) {c : Nat} {v : ClientV α}
    (hc : Ls.lookup c = some v) : sint.Z v.2 ≤ sint.Z t := H.lr_le c v hc

/-- A client's records are in the log, so their `τ`s are at most the clock's value. -/
theorem InvOk.recs_le (H : InvOk M n s t L Ls) {c : Nat} {v : ClientV α}
    (hc : Ls.lookup c = some v) {p : α × w64} (hp : p ∈ v.1) : sint.Z p.2 ≤ sint.Z t := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
  have hm : (⟨c, j, p.1, sint.Z p.2⟩ : LinRec α) ∈ L.filter (fun e => e.c == c) := by
    rw [H.filt c]
    apply List.mem_of_getElem? (i := j)
    simp only [toRecs, recsOf, hc, Option.map_some, Option.getD_some, clientRecs_getElem?,
      List.getElem?_map, hj]
  exact H.le_t _ (List.mem_filter.1 hm).1

/-- Client `c`'s last record is in the log. -/
theorem InvOk.last_mem (H : InvOk M n s t L Ls) {c : Nat} {Lc : List (α × w64)} {lr : w64} {io : α}
    {τ : w64} (hc : Ls.lookup c = some (Lc ++ [(io, τ)], lr)) :
    (⟨c, Lc.length, io, sint.Z τ⟩ : LinRec α) ∈ L := by
  have hm : (⟨c, Lc.length, io, sint.Z τ⟩ : LinRec α) ∈ L.filter (fun e => e.c == c) := by
    rw [H.filt c]
    simp only [recsOf, hc, Option.map_some, Option.getD_some]
    rw [toRecs_append]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact (List.mem_filter.1 hm).1

/-- A clock reading: the clock moves from `t` to `t' ≥ t`, and client `c` records `t'`. -/
theorem InvOk.read (H : InvOk M n s t L Ls) {c : Nat} {v : ClientV α}
    (hc : Ls.lookup c = some v) {t' : w64} (ht : sint.Z t ≤ sint.Z t') :
    InvOk M n s t' L (Ls.insert c (v.1, t')) where
  runs := H.runs
  sorted := H.sorted
  le_t e he := Int.le_trans (H.le_t e he) ht
  lr_le c' v' hc' := by
    rw [GMap.lookup_insert_eq_iff] at hc'
    split at hc'
    · cases hc'; exact Int.le_refl _
    · exact Int.le_trans (H.lr_le c' v' hc') ht
  dom c' v' hc' := by
    rw [GMap.lookup_insert_eq_iff] at hc'
    split at hc'
    · next h => subst h; exact H.dom c v hc
    · exact H.dom c' v' hc'
  filt c' := by
    rw [recsOf_insert, H.filt c']
    split
    · next h => subst h; simp only [recsOf, hc, Option.map_some, Option.getD_some]
    · rfl

/-- A linearization point: client `c`'s operation `io` takes the model from `s` to `s'`; it is
appended to the log and to the client's records, with the clock's value `t`. -/
theorem InvOk.commit (H : InvOk M n s t L Ls) {c : Nat} {v : ClientV α}
    (hc : Ls.lookup c = some v) {io : α} {s' : σ} (hstep : M.step s io = some s') :
    InvOk M n s' t (L ++ [⟨c, v.1.length, io, sint.Z t⟩]) (Ls.insert c (v.1 ++ [(io, t)], v.2))
    where
  runs := by
    rw [List.map_append, List.map_singleton, run_append_one, H.runs]
    exact hstep
  sorted := by
    rw [List.pairwise_append]
    refine ⟨H.sorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact H.le_t a ha
  le_t e he := by
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact H.le_t e he
    · subst he; exact Int.le_refl _
  lr_le c' v' hc' := by
    rw [GMap.lookup_insert_eq_iff] at hc'
    split at hc'
    · cases hc'; exact H.lr_le c v hc
    · exact H.lr_le c' v' hc'
  dom c' v' hc' := by
    rw [GMap.lookup_insert_eq_iff] at hc'
    split at hc'
    · next h => subst h; exact H.dom c v hc
    · exact H.dom c' v' hc'
  filt c' := by
    rw [List.filter_append, recsOf_insert, H.filt c']
    split
    · next h =>
      subst h
      rw [toRecs_append]
      simp only [recsOf, hc, Option.map_some, Option.getD_some, List.filter_cons,
        beq_self_eq_true, ↓reduceIte, List.filter_nil]
    · next h =>
      simp only [List.filter_cons, List.filter_nil]
      have : (c == c') = false := by simp [h]
      rw [this]
      simp

/-- The log entry of client `c`'s `j`-th record, with the output swapped to `io'`. -/
def swapRec (c j : Nat) (io' : α) (e : LinRec α) : LinRec α :=
  if e.c = c ∧ e.j = j then { e with io := io' } else e

theorem map_swapRec_toRecs (c : Nat) (Lc : List (α × w64)) (io io' : α) (τ : w64) :
    (toRecs c (Lc ++ [(io, τ)])).map (swapRec c Lc.length io') = toRecs c (Lc ++ [(io', τ)]) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_map, toRecs, clientRecs_getElem?, List.map_append, List.map_cons,
    List.map_nil]
  rcases Nat.lt_trichotomy k Lc.length with hk | hk | hk
  · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_append_left (by simpa using hk)]
    cases (Lc.map fun p => (p.1, sint.Z p.2))[k]? with
    | none => rfl
    | some p => simp [swapRec, Nat.ne_of_lt hk]
  · subst hk
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp [swapRec]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rfl

theorem map_swapRec_toRecs_ne {c c' : Nat} (h : c ≠ c') (j : Nat) (io' : α)
    (Lc : List (α × w64)) : (toRecs c' Lc).map (swapRec c j io') = toRecs c' Lc := by
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro e he
  obtain ⟨p, -, hp⟩ := mem_clientRecs he
  have hc : e.c = c' := by rw [hp]
  simp [swapRec, hc, Ne.symm h]

/-- The log entry that `swapRec c Lc.length` swaps is client `c`'s last record, `io`. -/
theorem InvOk.swapRec_io (H : InvOk M n s t L Ls) {c : Nat} {Lc : List (α × w64)} {lr : w64}
    {io : α} {τ : w64} (hc : Ls.lookup c = some (Lc ++ [(io, τ)], lr)) {e : LinRec α} (he : e ∈ L)
    (hj : e.c = c ∧ e.j = Lc.length) : e.io = io := by
  have hm : e ∈ L.filter (fun e => e.c == c) := List.mem_filter.2 ⟨he, by simp [hj.1]⟩
  rw [H.filt c, recsOf, hc, Option.map_some, Option.getD_some] at hm
  obtain ⟨p, hp, he'⟩ := mem_clientRecs hm
  rw [List.getElem?_map, hj.2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hp
  subst hp
  rw [he']

/-- Client `c`'s last record, and its entry in the log, take `io'`, the log running to `s'`. -/
theorem InvOk.swapGen (H : InvOk M n s t L Ls) {c : Nat} {Lc : List (α × w64)} {lr : w64}
    {io io' : α} {τ : w64} (hc : Ls.lookup c = some (Lc ++ [(io, τ)], lr)) {s' : σ}
    (hruns : run M M.init ((L.map (swapRec c Lc.length io')).map LinRec.io) = some s') :
    InvOk M n s' t (L.map (swapRec c Lc.length io')) (Ls.insert c (Lc ++ [(io', τ)], lr)) where
  runs := hruns
  sorted := by
    rw [List.pairwise_map]
    refine H.sorted.imp ?_
    intro a b hab
    simp only [swapRec]
    split <;> split <;> exact hab
  le_t e he := by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    have := H.le_t e0 he0
    simp only [swapRec]
    split <;> exact this
  lr_le c' v' hc' := by
    rw [GMap.lookup_insert_eq_iff] at hc'
    split at hc'
    · cases hc'; exact H.lr_le c (Lc ++ [(io, τ)], lr) hc
    · exact H.lr_le c' v' hc'
  dom c' v' hc' := by
    rw [GMap.lookup_insert_eq_iff] at hc'
    split at hc'
    · next h => subst h; exact H.dom c _ hc
    · exact H.dom c' v' hc'
  filt c' := by
    have hf : (L.map (swapRec c Lc.length io')).filter (fun e => e.c == c') =
        (L.filter (fun e => e.c == c')).map (swapRec c Lc.length io') := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro e _
      simp only [Function.comp_apply, swapRec]
      split <;> rfl
    rw [hf, H.filt c', recsOf_insert]
    split
    · next h =>
      subst h
      simp only [recsOf, hc, Option.map_some, Option.getD_some]
      exact map_swapRec_toRecs c Lc io io' τ
    · next h => exact map_swapRec_toRecs_ne h _ _ _

/-- The library returned `io'` in place of the output `io` it committed, which the model cannot
tell apart: client `c`'s last record, and its entry in the log, take `io'`. -/
theorem InvOk.swap (H : InvOk M n s t L Ls) {c : Nat} {Lc : List (α × w64)} {lr : w64}
    {io io' : α} {τ : w64} (hc : Ls.lookup c = some (Lc ++ [(io, τ)], lr))
    (heq : ∀ s, M.step s io' = M.step s io) :
    InvOk M n s t (L.map (swapRec c Lc.length io')) (Ls.insert c (Lc ++ [(io', τ)], lr)) := by
  refine H.swapGen hc ?_
  rw [List.map_map, ← H.runs]
  refine run_map_congr M _ _ L ?_ M.init
  intro e he s0
  simp only [Function.comp_apply, swapRec]
  split
  · next hj => rw [H.swapRec_io hc he hj]; exact heq s0
  · rfl

/-- Running a model over two lists of steps, the second's each at least the first's (from states
ordered by `le`, to states so ordered), from ordered states, ends in ordered states. -/
theorem run_mono_map {β : Type} (M : SeqModel σ α) (le : σ → σ → Prop) (f g : β → α) (l : List β)
    (h : ∀ x ∈ l, ∀ a a' b, le a a' → M.step a (f x) = some b →
      ∃ b', M.step a' (g x) = some b' ∧ le b b') :
    ∀ s0 s0' u, le s0 s0' → run M s0 (l.map f) = some u →
      ∃ u', run M s0' (l.map g) = some u' ∧ le u u' := by
  induction l with
  | nil =>
    intro s0 s0' u hle hr
    simp only [List.map_nil, run, Option.some.injEq] at hr ⊢
    subst hr
    exact ⟨s0', rfl, hle⟩
  | cons x l ih =>
    intro s0 s0' u hle hr
    simp only [List.map_cons, run] at hr ⊢
    split at hr
    · next b hb =>
      obtain ⟨b', hb', hle'⟩ := h x (List.mem_cons_self ..) s0 s0' b hle hb
      rw [hb']
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) b b' u hle' hr
    · cases hr

/-- **`InvOk.swap` for a record refined by the returned one** (`decApplySpec`): every state the
model reaches from `a` by `io`, it reaches a state at least, from any `a' ≥ a`, by `io'` (`hio`),
and it steps every record monotonically (`hmono`). Then the log, `io'` in place of `io`, runs to a
state at least the old run's. -/
theorem InvOk.swapLe (H : InvOk M n s t L Ls) (le : σ → σ → Prop) (hrefl : ∀ a, le a a)
    (hmono : ∀ x a a' b, le a a' → M.step a x = some b → ∃ b', M.step a' x = some b' ∧ le b b')
    {c : Nat} {Lc : List (α × w64)} {lr : w64} {io io' : α} {τ : w64}
    (hc : Ls.lookup c = some (Lc ++ [(io, τ)], lr))
    (hio : ∀ a a' b, le a a' → M.step a io = some b → ∃ b', M.step a' io' = some b' ∧ le b b') :
    ∃ s', le s s' ∧
      InvOk M n s' t (L.map (swapRec c Lc.length io')) (Ls.insert c (Lc ++ [(io', τ)], lr)) := by
  obtain ⟨s', hr, hle⟩ := run_mono_map M le LinRec.io (LinRec.io ∘ swapRec c Lc.length io') L
    (fun e he a a' b hle hb => by
      simp only [Function.comp_apply, swapRec]
      split
      · next hj =>
        rw [H.swapRec_io hc he hj] at hb
        exact hio a a' b hle hb
      · exact hmono e.io a a' b hle hb) M.init M.init s (hrefl _) H.runs
  refine ⟨s', hle, H.swapGen hc ?_⟩
  rw [List.map_map]
  exact hr

end ghost

section ghostOk
variable [GooseExts]

/-- A client's trace and records, one operation further. -/
theorem ClientOk.snoc {id : w64} {hc : List Operation} {Lc : List (OpV × w64)}
    (H : ClientOk id hc Lc) (input output : GoInterface) (call τ ret : w64)
    (h1 : sint.Z call ≤ sint.Z τ) (h2 : sint.Z τ ≤ sint.Z ret) :
    ClientOk id (hc ++ [Operation.mk id input call output ret GoInterface.nil ()])
      (Lc ++ [((input, output), τ)]) := by
  obtain ⟨hlen, hj⟩ := H
  refine ⟨by simp [hlen], ?_⟩
  intro j o p ho hp
  rcases Nat.lt_or_ge j hc.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at ho
    rw [List.getElem?_append_left (by omega)] at hp
    exact hj j o p ho hp
  · rw [List.getElem?_append_right hge] at ho
    rw [List.getElem?_append_right (by omega)] at hp
    rcases Nat.lt_or_ge (j - hc.length) 1 with h1' | h1'
    · have h0 : j - hc.length = 0 := by omega
      have h0' : j - Lc.length = 0 := by omega
      rw [h0] at ho
      rw [h0'] at hp
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho hp
      subst ho hp
      exact ⟨rfl, rfl, h1, h2⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at ho
      cases ho

end ghostOk

/-! ## Forgetting the decodings (`LinFam`): the log and the records on `OpV`, at a table's model -/

section proj
variable [GooseExts] {σ D : Type}

/-- A log entry without its decoding. -/
def prjLog (e : LinRec (OpV × D)) : LinRec OpV := ⟨e.c, e.j, e.io.1, e.τ⟩

/-- A client's ghost value without its decodings. -/
def prjV (v : ClientV (OpV × D)) : ClientV OpV := (v.1.map prjRec, v.2)

theorem run_lift (M : SeqModel σ D) (M' : SeqModel σ OpV) : ∀ (l : List (OpV × D)) (s0 : σ),
    (∀ x ∈ l, ∀ s, M'.step s x.1 = M.step s x.2) →
    run M' s0 (l.map Prod.fst) = run (liftM M) s0 l
  | [], _, _ => rfl
  | x :: l, s0, h => by
    simp only [List.map_cons, run, liftM]
    rw [h x (List.mem_cons_self ..) s0]
    cases M.step s0 x.2 with
    | none => rfl
    | some s1 => exact run_lift M M' l s1 (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem toRecs_prj (c : Nat) (Lc : List ((OpV × D) × w64)) :
    (toRecs c Lc).map prjLog = toRecs c (Lc.map prjRec) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, toRecs, clientRecs_getElem?, List.map_map]
  cases Lc[j]? <;> rfl

theorem recsOf_prj (Ls : GMap Nat (ClientV (OpV × D))) (c : Nat) :
    recsOf (Ls.fmap prjV) c = (recsOf Ls c).map prjRec := by
  show (((Ls.lookup c).map prjV).map Prod.fst).getD [] = (((Ls.lookup c).map Prod.fst).getD []).map prjRec
  cases Ls.lookup c <;> rfl

theorem run_fst (M : SeqModel σ (OpV × D)) (M' : SeqModel σ OpV) : ∀ (l : List (OpV × D)) (s0 : σ),
    (∀ x ∈ l, ∀ s, M'.step s x.1 = M.step s x) →
    run M' s0 (l.map Prod.fst) = run M s0 l
  | [], _, _ => rfl
  | x :: l, s0, h => by
    simp only [List.map_cons, run]
    rw [h x (List.mem_cons_self ..) s0]
    cases M.step s0 x with
    | none => rfl
    | some s1 => exact run_fst M M' l s1 (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The invariant on `OpV`, from any model on records** (`prj`, `liftP`): forgetting the decodings,
the log runs at any model `M'` that steps each logged operation as `M` steps its record. -/
theorem InvOk.prjG {M : SeqModel σ (OpV × D)} {M' : SeqModel σ OpV} {n : Nat} {s : σ} {t : w64}
    {L : List (LinRec (OpV × D))} {Ls : GMap Nat (ClientV (OpV × D))}
    (H : InvOk M n s t L Ls) (hinit : M'.init = M.init)
    (hstep : ∀ e ∈ L, ∀ s, M'.step s e.io.1 = M.step s e.io) :
    InvOk M' n s t (L.map prjLog) (Ls.fmap prjV) where
  runs := by
    rw [List.map_map, hinit]
    have h := run_fst M M' (L.map LinRec.io) M.init (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hstep e he)
    rw [List.map_map] at h
    rw [show (LinRec.io ∘ prjLog : LinRec (OpV × D) → OpV) = Prod.fst ∘ LinRec.io from rfl, h]
    exact H.runs
  sorted := by
    rw [List.pairwise_map]
    exact H.sorted
  le_t e he := by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact H.le_t e0 he0
  lr_le c v hv := by
    simp only [GMap.fmap, Option.map_eq_some_iff] at hv
    obtain ⟨v0, hv0, rfl⟩ := hv
    exact H.lr_le c v0 hv0
  dom c v hv := by
    simp only [GMap.fmap, Option.map_eq_some_iff] at hv
    obtain ⟨v0, hv0, -⟩ := hv
    exact H.dom c v0 hv0
  filt c := by
    rw [recsOf_prj, ← toRecs_prj, ← H.filt c, List.filter_map]
    rfl

/-- **The invariant on `OpV`**: forgetting the decodings, the log runs at any model `M'` that steps
each logged operation as `M` steps its decoding. -/
theorem InvOk.prj {M : SeqModel σ D} {M' : SeqModel σ OpV} {n : Nat} {s : σ} {t : w64}
    {L : List (LinRec (OpV × D))} {Ls : GMap Nat (ClientV (OpV × D))}
    (H : InvOk (liftM M) n s t L Ls) (hinit : M'.init = M.init)
    (hstep : ∀ e ∈ L, ∀ s, M'.step s e.io.1 = M.step s e.io.2) :
    InvOk M' n s t (L.map prjLog) (Ls.fmap prjV) :=
  H.prjG hinit hstep

/-- Every logged operation is a record of a client of `ps` (which holds every client below `n`). -/
theorem InvOk.io_mem {α : Type} {M : SeqModel σ α} {n : Nat} {s : σ} {t : w64}
    {L : List (LinRec α)} {Ls : GMap Nat (ClientV α)} (H : InvOk M n s t L Ls)
    {ps : List (Nat × ClientV α)} (hcov : ∀ c < n, ∃ p ∈ ps, p.1 = c)
    (hlook : ∀ p ∈ ps, Ls.lookup p.1 = some p.2) :
    ∀ e ∈ L, e.io ∈ (ps.map fun p => p.2.1.map Prod.fst).flatten := by
  intro e he
  have hm : e ∈ L.filter (fun x => x.c == e.c) := List.mem_filter.2 ⟨he, by simp⟩
  rw [H.filt e.c] at hm
  obtain ⟨q, hq, he'⟩ := mem_clientRecs hm
  cases hl : Ls.lookup e.c with
  | none =>
    simp only [recsOf, hl, Option.map_none, Option.getD_none, List.map_nil] at hq
    cases hq
  | some v =>
    obtain ⟨p, hp, hpc⟩ := hcov e.c (H.dom e.c v hl)
    have hv : p.2 = v := by
      have := hlook p hp
      rw [hpc, hl] at this
      exact (Option.some.inj this).symm
    simp only [recsOf, hl, Option.map_some, Option.getD_some, List.getElem?_map,
      Option.map_eq_some_iff] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    rw [List.mem_flatten]
    refine ⟨p.2.1.map Prod.fst, List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩
    rw [hv, he']
    exact List.mem_map.2 ⟨r, List.mem_of_getElem? hr, rfl⟩

/-! ### `runClient`'s records (`liftP`, `decApplySpec`) -/

section liftP
variable [GooseExts] {σ : Type} {GF : Iris.BundledGFunctors} (F : LinFam GF σ)

/-- `P` with `x` at `k`. -/
def updP {β : Type} (P : Nat → β) (k : Nat) (x : β) : Nat → β :=
  fun k' => if k' = k then x else P k'

theorem updP_self {β : Type} (P : Nat → β) (k : Nat) (x : β) : updP P k x k = x := by
  simp [updP]

theorem updP_ne {β : Type} {P : Nat → β} {k k' : Nat} (h : k' ≠ k) (x : β) :
    updP P k x k' = P k' := by
  simp [updP, h]

/-- Two models agreeing on every logged record keep the invariant. -/
theorem InvOk.model {α : Type} {M M' : SeqModel σ α} {n : Nat} {s : σ} {t : w64}
    {L : List (LinRec α)} {Ls : GMap Nat (ClientV α)} (H : InvOk M n s t L Ls)
    (hinit : M'.init = M.init) (h : ∀ e ∈ L, ∀ a, M'.step a e.io = M.step a e.io) :
    InvOk M' n s t L Ls where
  runs := by
    rw [hinit, ← H.runs]
    exact run_congr M' M (L.map LinRec.io) (fun x hx a => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h e he a) M.init
  sorted := H.sorted
  le_t := H.le_t
  lr_le := H.lr_le
  dom := H.dom
  filt := H.filt

theorem liftP_inr (P : Nat → σ × σ) {a : σ} {k : Nat} (h : F.le (P k).1 a) {io : OpV} :
    (liftP F P).step a (io, .inr k) = some (P k).2 := by
  simp [liftP, h]

/-- `liftP F P` steps a record from a larger state to a larger state. -/
theorem liftP_mono (P : Nat → σ × σ) : ∀ (x : OpV × (F.D ⊕ Nat)) a a' b, F.le a a' →
    (liftP F P).step a x = some b → ∃ b', (liftP F P).step a' x = some b' ∧ F.le b b' := by
  rintro ⟨io, d | k⟩ a a' b hle hb
  · exact F.mono a a' d b hle hb
  · simp only [liftP] at hb ⊢
    split at hb
    · next h =>
      cases hb
      simp only [F.le_trans _ _ _ h hle, ↓reduceIte]
      exact ⟨_, rfl, F.le_refl _⟩
    · cases hb

/-- A pending record `.inr k`, refined by a decoding valid for its commit `P k`. -/
theorem liftP_refine (P : Nat → σ × σ) {k : Nat} {d : F.D} (hd : validFor F (P k) d)
    (io io' : OpV) : ∀ a a' b, F.le a a' → (liftP F P).step a (io, .inr k) = some b →
      ∃ b', (liftP F P).step a' (io', .inl d) = some b' ∧ F.le b b' := by
  intro a a' b haa hb
  obtain ⟨u, hu, hle⟩ := hd
  simp only [liftP] at hb ⊢
  split at hb
  · next h =>
    cases hb
    obtain ⟨u', hu', hle'⟩ := F.mono _ a' d u (F.le_trans _ _ _ h haa) hu
    exact ⟨u', hu', F.le_trans _ _ _ hle hle'⟩
  · cases hb

/-- The keys of a log's pending records. -/
def pendKeys (L : List (LinRec (OpV × (F.D ⊕ Nat)))) : List Nat :=
  L.filterMap fun e => match e.io.2 with
    | .inl _ => none
    | .inr k => some k

theorem mem_pendKeys {L : List (LinRec (OpV × (F.D ⊕ Nat)))} {e : LinRec (OpV × (F.D ⊕ Nat))}
    (he : e ∈ L) {k : Nat} (hk : e.io.2 = .inr k) : k ∈ pendKeys F L := by
  unfold pendKeys
  rw [List.mem_filterMap]
  exact ⟨e, he, by rw [hk]⟩

/-- A key no logged record has: updating `P` there does not change how the log runs. -/
theorem liftP_update_step {L : List (LinRec (OpV × (F.D ⊕ Nat)))} (P : Nat → σ × σ) {k : Nat}
    (hk : k ∉ pendKeys F L) (x : σ × σ) :
    ∀ e ∈ L, ∀ a, (liftP F (updP P k x)).step a e.io = (liftP F P).step a e.io := by
  intro e he a
  rcases hio : e.io with ⟨io, d | k'⟩
  · rfl
  · have hk' : k' ≠ k := by
      rintro rfl
      exact hk (mem_pendKeys F he (by rw [hio]))
    simp only [liftP]
    rw [updP_ne hk']

/-- The records with their decodings. -/
def inlV (v : ClientV (OpV × F.D)) : ClientV (OpV × (F.D ⊕ Nat)) := (v.1.map inlRec, v.2)

/-- A client's index and ghost value, its records with their decodings. -/
def inlP (p : Nat × ClientV (OpV × F.D)) : Nat × ClientV (OpV × (F.D ⊕ Nat)) := (p.1, inlV F p.2)

end liftP

end proj

end lintest
end EtcdGrove
end Perennial
