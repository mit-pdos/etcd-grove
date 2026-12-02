/-
Package `proxy`'s pure lemmas about the replicated state machine (`Pure/Smr.lean`): how the
Go code's two-phase execution of a slot (`executeClientBatches`: the batches not executed yet,
then `residentExecute` over them) is `execIds`.
-/
module

public import QuePaxa.Proof.raxos.Pure.Smr

@[expose] public section

namespace Perennial.raxos.pure

/-- The ids of a slot a replica executes, given the ids `done` executed before: each id not
done yet, once (`executeClientBatches`'s first loop). -/
def freshIds (done : List GoString) : List GoString → List GoString
  | [] => []
  | x :: xs => if x ∈ done then freshIds done xs else x :: freshIds (done ++ [x]) xs

/-- A batch's commands in the registry `B`. -/
def cmdsOf (B : GoString → Option Batch) (x : GoString) : List GoString :=
  (B x).map Batch.cmds |>.getD []

/-- Batches executed in order, each unconditionally. -/
def execSeq (B : GoString → Option Batch) (es : ExecSt) : List GoString → ExecSt
  | [] => es
  | x :: xs =>
    let (st', rs) := execBatch es.store (cmdsOf B x)
    execSeq B ⟨st', es.done ++ [x], fun y => if y = x then some rs else es.results y,
      es.puts ++ (cmdsOf B x).filterMap cmdPut⟩ xs

theorem execIds_eq_execSeq (B : GoString → Option Batch) (ids : List GoString) :
    ∀ es : ExecSt, execIds B es ids = execSeq B es (freshIds es.done ids) := by
  induction ids with
  | nil => intro es; rfl
  | cons x xs ih =>
    intro es
    by_cases hx : x ∈ es.done
    · simp only [execIds, freshIds, hx, ite_true]; exact ih es
    · simp only [execIds, freshIds, hx, ite_false, execSeq, cmdsOf]
      exact ih _

/-- Command lists executed in order on a store: the store after, and each list's results
(`residentExecute` over a list of batches). -/
def runBatches (st : Store) : List (List GoString) → Store × List (List GoString)
  | [] => (st, [])
  | c :: cs =>
    let (st1, r) := execBatch st c
    let (st2, rs) := runBatches st1 cs
    (st2, r :: rs)

theorem execSeq_store (B : GoString → Option Batch) (xs : List GoString) :
    ∀ es : ExecSt, (execSeq B es xs).store = (runBatches es.store (xs.map (cmdsOf B))).1 := by
  induction xs with
  | nil => intro es; rfl
  | cons x xs ih => intro es; simp only [execSeq, List.map_cons, runBatches]; exact ih _

theorem execSeq_done (B : GoString → Option Batch) (xs : List GoString) :
    ∀ es : ExecSt, (execSeq B es xs).done = es.done ++ xs := by
  induction xs with
  | nil => intro es; simp [execSeq]
  | cons x xs ih => intro es; simp only [execSeq]; rw [ih]; simp

theorem execSeq_results_notin (B : GoString → Option Batch) (ys : List GoString) (y : GoString) :
    ∀ (es' : ExecSt), y ∉ ys → (execSeq B es' ys).results y = es'.results y := by
  induction ys with
  | nil => intro es' _; rfl
  | cons z zs ih2 =>
    intro es' hz
    simp only [execSeq]
    rw [ih2 _ (fun h => hz (List.mem_cons_of_mem _ h))]
    simp only [List.mem_cons, not_or] at hz
    simp [hz.1]

theorem execSeq_results (B : GoString → Option Batch) (xs : List GoString) (hnd : xs.Nodup) :
    ∀ (es : ExecSt) (k : Nat) (x : GoString), xs[k]? = some x →
      (execSeq B es xs).results x = (runBatches es.store (xs.map (cmdsOf B))).2[k]? := by
  induction xs with
  | nil => intro es k x h; simp at h
  | cons y ys ih =>
    intro es k x h
    have hnd' := (List.nodup_cons.1 hnd)
    simp only [execSeq, List.map_cons, runBatches]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have := execSeq_results_notin B ys y
      rw [this _ hnd'.1]
      simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [ih hnd'.2 _ k x h]
      simp

theorem freshIds_nodup (ids : List GoString) :
    ∀ done : List GoString, (freshIds done ids).Nodup ∧
      ∀ x ∈ freshIds done ids, x ∉ done ∧ x ∈ ids := by
  induction ids with
  | nil => intro done; simp [freshIds]
  | cons y ys ih =>
    intro done
    by_cases hy : y ∈ done
    · simp only [freshIds, hy, ite_true]
      obtain ⟨h1, h2⟩ := ih done
      exact ⟨h1, fun x hx => ⟨(h2 x hx).1, List.mem_cons_of_mem _ (h2 x hx).2⟩⟩
    · simp only [freshIds, hy, ite_false]
      obtain ⟨h1, h2⟩ := ih (done ++ [y])
      refine ⟨List.nodup_cons.2 ⟨fun hm => (h2 y hm).1 (by simp), h1⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hy, by simp⟩
      · have := h2 x hx
        exact ⟨fun h => this.1 (List.mem_append_left _ h), List.mem_cons_of_mem _ this.2⟩

/-- `execLog` reads the registry only at the log's ids. -/
theorem px_execIds_congr (B B' : GoString → Option Batch) (ids : List GoString)
    (h : ∀ x ∈ ids, B x = B' x) : ∀ es, execIds B es ids = execIds B' es ids := by
  induction ids with
  | nil => intro es; rfl
  | cons x xs ih =>
    intro es
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [execIds, hx]
    split <;> exact ih' _

theorem px_execLog_congr (B B' : GoString → Option Batch) (L : List (List GoString))
    (h : ∀ x ∈ L.flatten, B x = B' x) : execLog B L = execLog B' L := by
  unfold execLog
  suffices ∀ es, L.foldl (execIds B) es = L.foldl (execIds B') es from this _
  induction L with
  | nil => intro es; rfl
  | cons ids L ih =>
    intro es
    simp only [List.foldl_cons]
    rw [px_execIds_congr B B' ids (fun x hx => h x (by simp [hx])) es]
    exact ih (fun x hx => h x (by simp [hx])) _

theorem px_execLog_snoc (B : GoString → Option Batch) (L : List (List GoString)) (ids : List GoString) :
    execLog B (L ++ [ids]) = execIds B (execLog B L) ids := by
  simp [execLog, List.foldl_append]

theorem execBatch_snoc (st : Store) (l : List GoString) (c : GoString) :
    execBatch st (l ++ [c]) =
      ((execCmd (execBatch st l).1 c).1, (execBatch st l).2 ++ [(execCmd (execBatch st l).1 c).2]) := by
  induction l generalizing st with
  | nil => simp [execBatch]
  | cons d ds ih => simp only [List.cons_append, execBatch]; rw [ih]

theorem runBatches_snoc (st : Store) (l : List (List GoString)) (c : List GoString) :
    runBatches st (l ++ [c]) =
      ((execBatch (runBatches st l).1 c).1, (runBatches st l).2 ++ [(execBatch (runBatches st l).1 c).2]) := by
  induction l generalizing st with
  | nil => simp [runBatches]
  | cons d ds ih => simp only [List.cons_append, runBatches]; rw [ih]

theorem runBatches_length (st : Store) (l : List (List GoString)) :
    (runBatches st l).2.length = l.length := by
  induction l generalizing st with
  | nil => rfl
  | cons d ds ih => simp [runBatches, ih]

theorem execBatch_length (st : Store) (l : List GoString) :
    (execBatch st l).2.length = l.length := by
  induction l generalizing st with
  | nil => rfl
  | cons d ds ih => simp [execBatch, ih]

theorem freshIds_snoc (l : List GoString) (x : GoString) :
    ∀ done, freshIds done (l ++ [x]) =
      freshIds done l ++ (if x ∈ done ++ freshIds done l then [] else [x]) := by
  induction l with
  | nil => intro done; simp [freshIds]
  | cons y ys ih =>
    intro done
    by_cases hy : y ∈ done
    · simp only [List.cons_append, freshIds, hy, ite_true]; exact ih done
    · simp only [List.cons_append, freshIds, hy, ite_false]
      rw [ih (done ++ [y])]
      simp [List.append_assoc]


/-! ## The proxy's own batches (sender -1) are not executed

(2026-12-02, plan §7 Q9, the fork's fix) `executeClientBatches` marks every fresh id executed but
skips the batches of sender -1 (the proxy's own: the `"nil"` batch and the epoch summaries), which it
neither executes nor answers. Their commands are reads (none, or a summary id, which starts with
`E`), so the model, which executes them, has the same store; `liveB` says which ids are executed. -/

/-- Whether the id `x`'s batch in the registry `B` is a client's (its sender not -1). -/
def liveB (B : GoString → Option Batch) (x : GoString) : Bool :=
  decide (((B x).getD default).sender ≠ -1)

/-- A batch of reads leaves the store as it was. -/
theorem execBatch_reads (st : Store) (cs : List GoString) (h : ∀ c ∈ cs, c.take 1 ≠ go!"0") :
    (execBatch st cs).1 = st := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have ih' := fun st => ih st (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have he : execCmd st c = (st, (execCmd st c).2) := by
      simp only [execCmd, hc, ↓reduceIte]
    simp only [execBatch]
    rw [he]
    exact ih' st

theorem execBatch_reads_eq (st : Store) (cs : List GoString) (h : ∀ c ∈ cs, c.take 1 ≠ go!"0") :
    execBatch st cs = (st, (execBatch st cs).2) := by
  have h1 := execBatch_reads st cs h
  revert h1
  cases execBatch st cs
  intro h1
  simp only at h1
  rw [h1]

/-- Leaving out batches of reads keeps the store. -/
theorem runBatches_filter_store (B : GoString → Option Batch) (p : GoString → Bool)
    (xs : List GoString) (h : ∀ x ∈ xs, p x = false → ∀ c ∈ cmdsOf B x, c.take 1 ≠ go!"0") :
    ∀ st, (runBatches st ((xs.filter p).map (cmdsOf B))).1 = (runBatches st (xs.map (cmdsOf B))).1 := by
  induction xs with
  | nil => intro st; rfl
  | cons y ys ih =>
    intro st
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hy : p y with
    | true =>
      simp only [List.filter_cons, hy, ↓reduceIte, List.map_cons, runBatches]
      exact ih' _
    | false =>
      simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte, List.map_cons, runBatches]
      rw [execBatch_reads_eq st (cmdsOf B y) (h y (by simp) hy)]
      exact ih' _

/-- The results of the executed batches, when the batches of reads are left out. -/
theorem execSeq_results_filter (B : GoString → Option Batch) (p : GoString → Bool)
    (xs : List GoString) (hnd : xs.Nodup)
    (h : ∀ x ∈ xs, p x = false → ∀ c ∈ cmdsOf B x, c.take 1 ≠ go!"0") :
    ∀ (es : ExecSt) (k : Nat) (x : GoString), (xs.filter p)[k]? = some x →
      (execSeq B es xs).results x = (runBatches es.store ((xs.filter p).map (cmdsOf B))).2[k]? := by
  induction xs with
  | nil => intro es k x hk; simp at hk
  | cons y ys ih =>
    intro es k x hk
    have hnd' := List.nodup_cons.1 hnd
    have ih' := ih hnd'.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hy : p y with
    | true =>
      simp only [List.filter_cons, hy, ↓reduceIte] at hk ⊢
      simp only [execSeq, List.map_cons, runBatches]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        rw [execSeq_results_notin B ys _ _ hnd'.1]
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        rw [ih' _ k x hk]
        simp
    | false =>
      simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      have hr := execBatch_reads_eq es.store (cmdsOf B y) (h y (by simp) hy)
      simp only [execSeq]
      rw [hr]
      exact ih' _ k x hk

end Perennial.raxos.pure
