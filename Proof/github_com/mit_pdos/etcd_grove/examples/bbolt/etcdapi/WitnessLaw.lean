/-
Lean-first (no Rocq counterpart).

# etcdapi: the witness's law (2026-12-06, W2f of `notes/bbolt-etcdapi-proof.md`, §C)

`roundWitness_law_holds : roundWitness.law`: a round's pure facts (`RoundFacts`) make its abstract
history linearizable from the state the last audit read, through `bboltM'_linearizable` with the
witness log `witL`:

- `W := evs.drop es_a.length`, the events after the last audit;
- `witLw`: `W`'s events in log order, each at `tauHat ρ` of its time, with the index of its token's
  record (`recIdx`), when that record's transaction is not a defragmentation (`defr`: read-only, no
  operation) and the event is of its shape (a commit iff the transaction is writable and commits:
  `wc`). Every commit of `W` is selected (`window`, `ev_dec`, `rec_dec`), so the model's state before
  an event of `W` is `stEnd` of the log up to it; a selected known record's event is its `knownEvP`
  event (a token's events of one kind are unique, `LogWf.reads_nodup`/`commits_nodup`), whose
  results are its own;
- `witDs`: every known defragmentation, at its call; it neither changes the state nor has a result,
  so it is inserted (`insT`) where its time falls, keeping the log sorted.

Pure: a defs module, no Go.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Witness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open github_com.anishathalye.porcupine.Theory

/-! ## Generic list facts -/

section generic
variable {α β γ δ : Type}

/-- In a list whose image is duplicate-free, equal images are at equal indices. -/
theorem idx_inj_of_nodup_map {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {i j : Nat} {a b : α}, l[i]? = some a → l[j]? = some b →
      f a = f b → i = j
  | [], _, _, _, _, _, ha, _, _ => by simp at ha
  | c :: t, hnd, i, j, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        simp only [List.getElem?_cons_succ] at hb
        subst ha
        exact absurd (hab ▸ List.mem_map_of_mem (List.mem_of_getElem? hb)) hnd.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        simp only [List.getElem?_cons_succ] at ha
        subst hb
        exact absurd (hab.symm ▸ List.mem_map_of_mem (List.mem_of_getElem? ha)) hnd.1
      | succ j =>
        simp only [List.getElem?_cons_succ] at ha hb
        rw [idx_inj_of_nodup_map hnd.2 ha hb hab]

/-- In a list whose image is duplicate-free, members of equal images are equal. -/
theorem eq_of_nodup_map {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: t, hnd, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (hab ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact eq_of_nodup_map hnd.2 ha' hb' hab

/-- Two splits of a list at elements of equal image (the image duplicate-free) are the same split. -/
theorem split_unique {f : α → β} {P A Q B : List α} {x y : α}
    (hnd : ((P ++ x :: Q).map f).Nodup) (he : P ++ x :: Q = A ++ y :: B) (hxy : f x = f y) :
    P = A := by
  have h1 : (P ++ x :: Q)[P.length]? = some x := by simp
  have h2 : (P ++ x :: Q)[A.length]? = some y := by rw [he]; simp
  have hl := idx_inj_of_nodup_map hnd h1 h2 hxy
  exact (List.append_inj he hl).1

/-- `filterMap` keeps a list duplicate-free when an output determines its input's image. -/
theorem nodup_filterMap {f : α → Option γ} (g : α → β) :
    ∀ {l : List α}, (l.map g).Nodup →
      (∀ a ∈ l, ∀ b ∈ l, ∀ x, f a = some x → f b = some x → g a = g b) → (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | c :: t, hnd, hf => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := nodup_filterMap g hnd.2
      (fun a ha b hb x => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) x)
    rw [List.filterMap_cons]
    cases hc : f c with
    | none => exact ih
    | some x =>
      refine List.nodup_cons.2 ⟨?_, ih⟩
      intro hx
      obtain ⟨b, hb, hbx⟩ := List.mem_filterMap.1 hx
      exact hnd.1 (hf c List.mem_cons_self b (List.mem_cons_of_mem _ hb) x hc hbx ▸
        List.mem_map_of_mem hb)

/-! ### Sorted insertion by time -/

/-- `x` inserted before the first entry of `l` at a time no earlier. -/
def insT (x : Nat × Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [x]
  | y :: ys => if x.2 ≤ y.2 then x :: y :: ys else y :: insT x ys

theorem insT_perm (x : Nat × Int) : ∀ l : List (Nat × Int), (insT x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insT
    split
    · exact List.Perm.refl _
    · exact ((insT_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem insT_sorted (x : Nat × Int) :
    ∀ l : List (Nat × Int), l.Pairwise (fun a b => a.2 ≤ b.2) →
      (insT x l).Pairwise (fun a b => a.2 ≤ b.2)
  | [] => fun _ => List.pairwise_singleton _ _
  | y :: ys => fun hl => by
    rw [List.pairwise_cons] at hl
    unfold insT
    split
    · rename_i hxy
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hl.1 hl.2)
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact Int.le_trans hxy (hl.1 z hz)
    · rename_i hxy
      refine List.Pairwise.cons ?_ (insT_sorted x ys hl.2)
      intro z hz
      rcases List.mem_cons.1 ((insT_perm x ys).mem_iff.1 hz) with rfl | hz
      · omega
      · exact hl.1 z hz

theorem insT_filter (x : Nat × Int) (p : Nat × Int → Bool) (hx : p x = false) :
    ∀ l : List (Nat × Int), (insT x l).filter p = l.filter p
  | [] => by simp [insT, hx]
  | y :: ys => by
    unfold insT
    split
    · simp [hx]
    · rw [List.filter_cons, List.filter_cons, insT_filter x p hx ys]

theorem foldr_insT_perm (D L : List (Nat × Int)) : (D.foldr insT L).Perm (D ++ L) := by
  induction D with
  | nil => exact List.Perm.refl _
  | cons x D ih => exact (insT_perm x _).trans (ih.cons x)

theorem foldr_insT_sorted (D L : List (Nat × Int)) (hL : L.Pairwise (fun a b => a.2 ≤ b.2)) :
    (D.foldr insT L).Pairwise (fun a b => a.2 ≤ b.2) := by
  induction D with
  | nil => exact hL
  | cons x D ih => exact insT_sorted x _ ih

theorem foldr_insT_filter (D L : List (Nat × Int)) (p : Nat × Int → Bool)
    (hD : ∀ x ∈ D, p x = false) : (D.foldr insT L).filter p = L.filter p := by
  induction D with
  | nil => rfl
  | cons x D ih =>
    show (insT x (D.foldr insT L)).filter p = _
    rw [insT_filter x p (hD x List.mem_cons_self)]
    exact ih fun y hy => hD y (List.mem_cons_of_mem _ hy)

/-! ### Runs -/

theorem vals_cons_some {h : List (Op α)} {k : Nat} {o : Op α} (t : List Nat) (ho : h[k]? = some o) :
    vals h (k :: t) = o.val :: vals h t := by
  unfold github_com.anishathalye.porcupine.Theory.vals
  rw [List.filterMap_cons, ho]
  rfl

theorem vals_cons_none {h : List (Op α)} {k : Nat} (t : List Nat) (ho : h[k]? = none) :
    vals h (k :: t) = vals h t := by
  unfold github_com.anishathalye.porcupine.Theory.vals
  rw [List.filterMap_cons, ho]
  rfl

theorem run_cons_some {σ : Type} {M : SeqModel σ α} {s s' : σ} {a : α} (l : List α)
    (hs : M.step s a = some s') : run M s (a :: l) = run M s' l := by
  show (match M.step s a with
    | some s' => run M s' l
    | none => none) = _
  rw [hs]

/-- Operations that leave every state as it is can be left out of a run. -/
theorem run_filter_neutral {σ : Type} {M : SeqModel σ α} {h : List (Op α)} (p : Nat → Bool)
    (hn : ∀ k o, p k = false → h[k]? = some o → ∀ s, M.step s o.val = some s) :
    ∀ (l : List Nat) (s : σ), run M s (vals h l) = run M s (vals h (l.filter p))
  | [], _ => rfl
  | k :: t, s => by
    have ih := run_filter_neutral p hn t
    rw [List.filter_cons]
    cases hk : h[k]? with
    | none =>
      rw [vals_cons_none t hk]
      split
      · rw [vals_cons_none _ hk]; exact ih s
      · exact ih s
    | some o =>
      rw [vals_cons_some t hk]
      split
      · rename_i hp
        rw [vals_cons_some _ hk]
        cases hs : M.step s o.val with
        | none =>
          show (match M.step s o.val with
            | some s' => run M s' (vals h t)
            | none => none) = (match M.step s o.val with
            | some s' => run M s' (vals h (t.filter p))
            | none => none)
          rw [hs]
        | some s' => rw [run_cons_some _ hs, run_cons_some _ hs]; exact ih s'
      · rename_i hp
        rw [run_cons_some _ (hn k o (by simpa using hp) hk s)]
        exact ih s

end generic

/-! ## The witness log -/

section pure
variable [GooseExts]

/-- An event's kind (a commit?) and token: a token has at most one event of each kind. -/
def evKey : Ev → Bool × Tok
  | .commit tok _ _ => (true, tok)
  | .read tok _ => (false, tok)

theorem evKey_eq (e : Ev) : evKey e = ((evKey e).1, evTok e) := by
  cases e <;> rfl

private theorem mem_commitToks {tok : Tok} {t : TxnA} {τ : Clk} :
    ∀ {es : List Ev}, Ev.commit tok t τ ∈ es → tok ∈ commitToks es
  | [], h => by simp at h
  | e :: es, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [commitToks]
    · have := mem_commitToks h
      cases e <;> simp [commitToks, this]

theorem mem_readToks {tok : Tok} {τ : Clk} :
    ∀ {es : List Ev}, Ev.read tok τ ∈ es → tok ∈ readToks es
  | [], h => by simp at h
  | e :: es, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [readToks]
    · have := mem_readToks h
      cases e <;> simp [readToks, this]

/-- **A token's events are unique per kind**. -/
theorem keys_nodup : ∀ (evs : List Ev), (readToks evs).Nodup → (commitToks evs).Nodup →
    (evs.map evKey).Nodup
  | [], _, _ => List.nodup_nil
  | e :: es, hr, hc => by
    rw [List.map_cons, List.nodup_cons]
    cases e with
    | commit tok t τ =>
      simp only [commitToks, List.nodup_cons] at hc
      simp only [readToks] at hr
      refine ⟨?_, keys_nodup es hr hc.2⟩
      intro hm
      obtain ⟨e', he', hk⟩ := List.mem_map.1 hm
      cases e' with
      | commit tok' t' τ' =>
        simp only [evKey, Prod.mk.injEq, true_and] at hk
        subst hk
        exact hc.1 (mem_commitToks he')
      | read tok' τ' => simp [evKey] at hk
    | read tok τ =>
      simp only [readToks, List.nodup_cons] at hr
      simp only [commitToks] at hc
      refine ⟨?_, keys_nodup es hr.2 hc⟩
      intro hm
      obtain ⟨e', he', hk⟩ := List.mem_map.1 hm
      cases e' with
      | read tok' τ' =>
        simp only [evKey, Prod.mk.injEq, true_and] at hk
        subst hk
        exact hr.1 (mem_readToks he')
      | commit tok' t' τ' => simp [evKey] at hk

/-- A transaction that writes and commits (its event is a commit). -/
def wc (t : TxnA) : Bool := t.writable && t.commit

/-- A defragmentation's transaction: read-only, with no operation. -/
def defr (t : TxnA) : Bool := !t.writable && t.ops.isEmpty

/-- The index of the first record of `tok`. -/
def recIdx : List Rec → Tok → Option Nat
  | [], _ => none
  | r :: rs, tok => if r.tok = tok then some 0 else (recIdx rs tok).map (· + 1)

theorem recIdx_some : ∀ {abs : List Rec} {tok : Tok} {k : Nat}, recIdx abs tok = some k →
    ∃ r, abs[k]? = some r ∧ r.tok = tok
  | [], _, _, h => by simp [recIdx] at h
  | r :: rs, tok, k, h => by
    unfold recIdx at h
    split at h
    · rename_i hr
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨r, rfl, hr⟩
    · cases hk : recIdx rs tok with
      | none => rw [hk] at h; cases h
      | some k' =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨r', hr', ht⟩ := recIdx_some hk
        exact ⟨r', by simpa using hr', ht⟩

theorem recIdx_of_mem : ∀ {abs : List Rec} {tok : Tok}, tok ∈ abs.map Rec.tok →
    ∃ k, recIdx abs tok = some k
  | [], _, h => by simp at h
  | r :: rs, tok, h => by
    unfold recIdx
    split
    · exact ⟨0, rfl⟩
    · rename_i hr
      have hm : tok ∈ rs.map Rec.tok := by
        rcases List.mem_cons.1 (List.map_cons ▸ h) with h' | h'
        · exact absurd h'.symm hr
        · exact h'
      obtain ⟨k, hk⟩ := recIdx_of_mem hm
      exact ⟨k + 1, by rw [hk]; rfl⟩

/-- A time's position in round `ρ`'s history is not negative. -/
theorem tauHat_nonneg (ρ : Nat) (τ : Clk) : 0 ≤ tauHat ρ τ := by
  unfold tauHat; split <;> omega

theorem tauHat_mono {ρ : Nat} {a b : Clk} (hab : clkLe a b) (hb : b.1 ≤ ρ) :
    tauHat ρ a ≤ tauHat ρ b := by
  unfold clkLe at hab; unfold tauHat; split <;> split <;> omega

theorem tauHat_le_ret {ρ ret : Nat} {τ : Clk} (h : clkLt τ (ρ, ret)) : tauHat ρ τ ≤ (ret : Int) := by
  unfold clkLt at h; unfold tauHat; split <;> simp at h <;> omega

theorem call_le_tauHat {ρ c : Nat} {τ : Clk} (h : clkLe (ρ, c) τ) (hτ : τ.1 ≤ ρ) :
    (c : Int) ≤ tauHat ρ τ := by
  unfold clkLe at h; unfold tauHat; split <;> simp at h <;> omega

/-- An event of `W` selected for the witness log: its token's record's index, at `tauHat ρ`. -/
def selEv (ρ : Nat) (abs : List Rec) (e : Ev) : Option (Nat × Int) :=
  (recIdx abs (evTok e)).bind fun k => abs[k]?.bind fun r =>
    if (evKey e).1 = wc r.t ∧ defr r.t = false then some (k, tauHat ρ (evClk e)) else none

theorem selEv_some {ρ : Nat} {abs : List Rec} {e : Ev} {x : Nat × Int} (h : selEv ρ abs e = some x) :
    ∃ r, abs[x.1]? = some r ∧ r.tok = evTok e ∧ (evKey e).1 = wc r.t ∧ defr r.t = false ∧
      x.2 = tauHat ρ (evClk e) := by
  unfold selEv at h
  cases hk : recIdx abs (evTok e) with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    obtain ⟨r, hr, ht⟩ := recIdx_some hk
    simp only [Option.bind_some, hr] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨r, hr, ht, hc.1, hc.2, rfl⟩
    · cases h

theorem selEv_of {ρ : Nat} {abs : List Rec} {e : Ev} {k : Nat} {r : Rec}
    (hnd : (abs.map Rec.tok).Nodup) (hr : abs[k]? = some r) (ht : r.tok = evTok e)
    (hw : (evKey e).1 = wc r.t) (hd : defr r.t = false) :
    selEv ρ abs e = some (k, tauHat ρ (evClk e)) := by
  have hm : evTok e ∈ abs.map Rec.tok := ht ▸ List.mem_map_of_mem (List.mem_of_getElem? hr)
  obtain ⟨k', hk'⟩ := recIdx_of_mem hm
  obtain ⟨r', hr', ht'⟩ := recIdx_some hk'
  have hkk : k' = k := idx_inj_of_nodup_map hnd hr' hr (by rw [ht', ht])
  subst hkk
  unfold selEv
  rw [hk']
  simp only [Option.bind_some, hr]
  rw [ite_eq_left ⟨hw, hd⟩]

/-- A known defragmentation's entry: at its call. -/
def dsSel (abs : List Rec) (k : Nat) : Option (Nat × Int) :=
  abs[k]?.bind fun r => if r.out.known = true ∧ defr r.t = true then some (k, (r.call : Int)) else none

theorem dsSel_some {abs : List Rec} {k : Nat} {x : Nat × Int} (h : dsSel abs k = some x) :
    x.1 = k ∧ ∃ r, abs[k]? = some r ∧ r.out.known = true ∧ defr r.t = true ∧ x.2 = r.call := by
  unfold dsSel at h
  cases hr : abs[k]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, r, rfl, hc.1, hc.2, rfl⟩
    · cases h

/-- The selected events of `W`. -/
def witLw (ρ : Nat) (abs : List Rec) (evs es_a : List Ev) : List (Nat × Int) :=
  (evs.drop es_a.length).filterMap (selEv ρ abs)

/-- The known defragmentations, at their calls. -/
def witDs (abs : List Rec) : List (Nat × Int) :=
  (List.range abs.length).filterMap (dsSel abs)

/-- **The witness log**: the known defragmentations inserted into `witLw` at their times. -/
def witL (ρ : Nat) (abs : List Rec) (evs es_a : List Ev) : List (Nat × Int) :=
  (witDs abs).foldr insT (witLw ρ abs evs es_a)

theorem histA_get {abs : List Rec} {k : Nat} {o : Op (TxnA × OutA)} (h : (histA abs)[k]? = some o) :
    ∃ r, abs[k]? = some r ∧ o = ⟨(r.t, r.out), (r.call : Int), (r.ret : Int)⟩ := by
  unfold histA at h
  rw [List.getElem?_map] at h
  cases hr : abs[k]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨r, rfl, h.symm⟩

theorem histA_get' {abs : List Rec} {k : Nat} {r : Rec} (h : abs[k]? = some r) :
    (histA abs)[k]? = some ⟨(r.t, r.out), (r.call : Int), (r.ret : Int)⟩ := by
  unfold histA; rw [List.getElem?_map, h]; rfl

/-- A `knownEvP` event's key. -/
def kEv (tok : Tok) (t : TxnA) (τ : Clk) : Ev :=
  if t.writable && t.commit then Ev.commit tok t τ else Ev.read tok τ

theorem kEv_key (tok : Tok) (t : TxnA) (τ : Clk) : evKey (kEv tok t τ) = (wc t, tok) := by
  unfold kEv wc; split <;> simp_all [evKey]

theorem kEv_clk (tok : Tok) (t : TxnA) (τ : Clk) : evClk (kEv tok t τ) = τ := by
  unfold kEv; split <;> rfl

theorem kEv_tok (tok : Tok) (t : TxnA) (τ : Clk) : evTok (kEv tok t τ) = tok := by
  unfold kEv; split <;> rfl

/-! ## The round's facts at work -/

section facts
variable {ρ : Nat} {abs : List Rec} {evs es_a : List Ev} {callOf : Tok → Clk}
  {decided : Tok → Option TxnA}

/-- A known record was called in the round. -/
theorem RoundFacts.call_known (F : RoundFacts ρ abs evs es_a callOf decided) {r : Rec}
    (hr : r ∈ abs) (hk : r.out.known = true) : callOf r.tok = (ρ, r.call) := by
  rcases F.rec_call r hr with h | h
  · rw [hk] at h; cases h.2
  · exact h

/-- A known record returns after its call. -/
theorem RoundFacts.call_lt (F : RoundFacts ρ abs evs es_a callOf decided) {r : Rec}
    (hr : r ∈ abs) (hk : r.out.known = true) : r.call < r.ret := by
  rcases F.rec_known r hr hk with ⟨es, τ, hes, ⟨es0, -, rfl⟩, hlt⟩ | h
  · have hmem : kEv r.tok r.t τ ∈ evs := hes.subset (by simp [kEv])
    have hc := F.ev_call _ hmem
    rw [kEv_tok, kEv_clk, F.call_known hr hk] at hc
    unfold clkLe at hc; unfold clkLt at hlt; simp at hc hlt; omega
  · exact h.2.2.2

/-- A known defragmentation has no result. -/
theorem RoundFacts.defr_results (F : RoundFacts ρ abs evs es_a callOf decided) {r : Rec}
    (hr : r ∈ abs) (hk : r.out.known = true) (hd : defr r.t = true) : r.out.results = [] := by
  rcases F.rec_known r hr hk with ⟨es, τ, -, ⟨es0, hrs, -⟩, -⟩ | h
  · unfold defr at hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hd
    rw [hrs]; unfold runTxnA; rw [hd.2]; rfl
  · exact h.2.2.1

/-- A known record that is not a defragmentation has its `knownEvP` event. -/
theorem RoundFacts.known_ev (F : RoundFacts ρ abs evs es_a callOf decided) {r : Rec}
    (hr : r ∈ abs) (hk : r.out.known = true) (hd : defr r.t = false) :
    ∃ es τ, es <+: evs ∧ knownEvP r.tok r.t r.out.results es τ ∧ clkLt τ (ρ, r.ret) := by
  rcases F.rec_known r hr hk with h | h
  · exact h
  · unfold defr at hd; rw [h.1, h.2.1] at hd; cases hd

theorem RoundFacts.keys (F : RoundFacts ρ abs evs es_a callOf decided) : (evs.map evKey).Nodup := by
  obtain ⟨δ, w⟩ := F.wf
  exact keys_nodup evs w.reads_nodup w.commits_nodup

/-- A commit of `W` is selected. -/
theorem RoundFacts.sel_commit (F : RoundFacts ρ abs evs es_a callOf decided) {tok : Tok} {t : TxnA}
    {τ : Clk} (hW : Ev.commit tok t τ ∈ evs.drop es_a.length) :
    ∃ r, abs[(recIdx abs tok).getD 0]? = some r ∧ r.t = t ∧ wc t = true ∧
      selEv ρ abs (Ev.commit tok t τ) = some ((recIdx abs tok).getD 0, tauHat ρ τ) := by
  obtain ⟨k, hk⟩ := recIdx_of_mem (F.window tok t τ hW)
  obtain ⟨r, hr, ht⟩ := recIdx_some hk
  have hdec := F.ev_dec tok t τ ((List.drop_sublist _ _).subset hW)
  rcases F.rec_dec r (List.mem_of_getElem? hr) with ⟨hw, hc, hd⟩ | hd
  · rw [ht, hdec] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    rw [hk]
    refine ⟨r, hr, rfl, by simp [wc, hw, hc], ?_⟩
    exact selEv_of F.toks_nodup hr ht (by simp [evKey, wc, hw, hc]) (by simp [defr, hw])
  · rw [ht, hdec] at hd; cases hd

/-- **The run over the selected events**, from the state of the log up to them. -/
theorem RoundFacts.runs_W (F : RoundFacts ρ abs evs es_a callOf decided) (st0 : bbolt.Data) :
    ∀ (Q P : List Ev), P ++ Q = evs → es_a.length ≤ P.length →
      (run (bboltM' st0) (stEnd P) (vals (histA abs) ((Q.filterMap (selEv ρ abs)).map Prod.fst))).isSome
  | [], _, _, _ => rfl
  | e :: Q, P, hPQ, hlen => by
    have hW : e ∈ evs.drop es_a.length := by
      rw [← hPQ, List.drop_append_of_le_length hlen]; simp
    have ih := F.runs_W st0 Q (P ++ [e]) (by rw [← hPQ]; simp) (by simp; omega)
    rw [List.filterMap_cons]
    cases hs : selEv ρ abs e with
    | none =>
      cases e with
      | commit tok t τ =>
        obtain ⟨r, -, -, -, hsel⟩ := F.sel_commit hW
        rw [hs] at hsel; cases hsel
      | read tok τ =>
        rw [← stEnd_snoc_read P tok τ]; exact ih
    | some x =>
      obtain ⟨r, hr, ht, hw, hd, -⟩ := selEv_some hs
      rw [List.map_cons, vals_cons_some _ (histA_get' hr)]
      -- the state after `e`
      have hst : (runTxnA (stEnd P) r.t).1 = stEnd (P ++ [e]) := by
        cases e with
        | commit tok t τ =>
          have hdec := F.ev_dec tok t τ ((List.drop_sublist _ _).subset hW)
          have ht' : r.tok = tok := ht
          rcases F.rec_dec r (List.mem_of_getElem? hr) with ⟨-, -, hd'⟩ | hd'
          · rw [ht', hdec] at hd'
            simp only [Option.some.injEq] at hd'
            subst hd'
            unfold stEnd stAfter
            rw [commitsOf_append]
            simp only [commitsOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
          · rw [ht', hdec] at hd'; cases hd'
        | read tok τ =>
          rw [stEnd_snoc_read]
          unfold runTxnA
          simp only [evKey] at hw
          unfold wc at hw
          have : ¬ (r.t.writable = true ∧ r.t.commit = true) := by
            intro h; rw [h.1, h.2] at hw; cases hw
          simp [this]
      -- the step
      have hstep : (bboltM' st0).step (stEnd P) (r.t, r.out) = some (stEnd (P ++ [e])) := by
        show stepA (stEnd P) (r.t, r.out) = _
        have hcond : r.out.known = false ∨ r.out.results = (runTxnA (stEnd P) r.t).2 := by
          cases hk : r.out.known with
          | false => exact Or.inl rfl
          | true =>
            right
            obtain ⟨es, τ, ⟨B, hB⟩, ⟨es0, hrs, rfl⟩, -⟩ := F.known_ev (List.mem_of_getElem? hr) hk hd
            have hsplit : P ++ e :: Q = es0 ++ kEv r.tok r.t τ :: B := by
              rw [hPQ, ← hB]; simp [kEv]
            have hkey : evKey e = evKey (kEv r.tok r.t τ) := by
              rw [kEv_key, evKey_eq e, hw, ht]
            have hP := split_unique (by rw [hPQ]; exact F.keys) hsplit hkey
            subst hP
            exact hrs
        unfold stepA
        rw [ite_eq_left hcond, hst]
      rw [run_cons_some _ hstep]
      exact ih

end facts

/-- **The witness's law**: a round's facts make its abstract history linearizable from the state the
last audit read (`bboltM'_linearizable` with the witness log `witL`; see the file header). -/
theorem roundWitness_law_holds : roundWitness.law := by
  intro ρ abs evs es_a callOf decided F
  apply bboltM'_linearizable (L := witL ρ abs evs es_a)
  have hperm := foldr_insT_perm (witDs abs) (witLw ρ abs evs es_a)
  have hmemL : ∀ x ∈ witL ρ abs evs es_a, x ∈ witDs abs ∨ x ∈ witLw ρ abs evs es_a :=
    fun x hx => List.mem_append.1 (hperm.mem_iff.1 hx)
  have hDs : ∀ x ∈ witDs abs, ∃ r, abs[x.1]? = some r ∧ r.out.known = true ∧ defr r.t = true ∧
      x.2 = r.call := by
    intro x hx
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hx
    obtain ⟨h1, r, hr, h⟩ := dsSel_some hk
    exact ⟨r, h1 ▸ hr, h⟩
  have hLw : ∀ x ∈ witLw ρ abs evs es_a, ∃ e ∈ evs.drop es_a.length, selEv ρ abs e = some x :=
    fun x hx => List.mem_filterMap.1 hx
  have hevs : ∀ e ∈ evs.drop es_a.length, e ∈ evs := fun e he => (List.drop_sublist _ _).subset he
  have hdisj : ∀ x ∈ witDs abs, ∀ y ∈ witLw ρ abs evs es_a, x.1 ≠ y.1 := by
    intro x hx y hy hxy
    obtain ⟨r, hr, -, hd, -⟩ := hDs x hx
    obtain ⟨e, -, hs⟩ := hLw y hy
    obtain ⟨r', hr', -, -, hd', -⟩ := selEv_some hs
    rw [hxy, hr'] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    rw [hd] at hd'; cases hd'
  have hlen : (histA abs).length = abs.length := by unfold histA; exact List.length_map _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nodup
    unfold witL
    rw [(hperm.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · unfold witDs
      rw [List.map_filterMap]
      refine nodup_filterMap (fun k => k) (by simpa using List.nodup_range) ?_
      intro a _ b _ x ha hb
      obtain ⟨ya, hya, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨yb, hyb, hyab⟩ := Option.map_eq_some_iff.1 hb
      rw [← (dsSel_some hya).1, ← (dsSel_some hyb).1, hyab]
    · unfold witLw
      rw [List.map_filterMap]
      refine nodup_filterMap evKey (F.keys.sublist ((List.drop_sublist _ _).map evKey)) ?_
      intro a _ b _ x ha hb
      obtain ⟨ya, hya, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨yb, hyb, hyab⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨ra, hra, hta, hwa, -⟩ := selEv_some hya
      obtain ⟨rb, hrb, htb, hwb, -⟩ := selEv_some hyb
      rw [hyab, hra] at hrb
      simp only [Option.some.injEq] at hrb
      subst hrb
      rw [evKey_eq a, evKey_eq b, hwa, hwb, ← hta, ← htb]
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact hdisj x hx y hy hab
  · -- lt
    intro x hx
    rw [hlen]
    rcases hmemL x hx with hx | hx
    · obtain ⟨r, hr, -⟩ := hDs x hx
      exact (List.getElem?_eq_some_iff.1 hr).1
    · obtain ⟨e, -, hs⟩ := hLw x hx
      obtain ⟨r, hr, -⟩ := selEv_some hs
      exact (List.getElem?_eq_some_iff.1 hr).1
  · -- sorted
    refine foldr_insT_sorted _ _ ?_
    unfold witLw
    refine List.Pairwise.filterMap (R := fun a b => tauHat ρ (evClk a) ≤ tauHat ρ (evClk b)) _ ?_ ?_
    · intro a a' h b hb b' hb'
      rw [(selEv_some hb).choose_spec.2.2.2.2, (selEv_some hb').choose_spec.2.2.2.2]
      exact h
    · obtain ⟨δ, w⟩ := F.wf
      have hs := (List.pairwise_map.1 w.sorted).sublist (List.drop_sublist es_a.length evs)
      exact hs.imp_of_mem fun ha hb hab => tauHat_mono hab (F.now _ (hevs _ hb))
  · -- call_le
    intro x hx o ho
    obtain ⟨r, hr, rfl⟩ := histA_get ho
    rcases hmemL x hx with hx | hx
    · obtain ⟨r', hr', -, -, h2⟩ := hDs x hx
      rw [hr'] at hr; simp only [Option.some.injEq] at hr; subst hr
      show (r'.call : Int) ≤ x.2
      rw [h2]; exact Int.le_refl _
    · obtain ⟨e, he, hs⟩ := hLw x hx
      obtain ⟨r', hr', ht, -, -, h2⟩ := selEv_some hs
      rw [hr'] at hr; simp only [Option.some.injEq] at hr; subst hr
      show (r'.call : Int) ≤ x.2
      rw [h2]
      rcases F.rec_call r' (List.mem_of_getElem? hr') with h | h
      · rw [h.1]; exact tauHat_nonneg ρ _
      · have hc := F.ev_call e (hevs e he)
        rw [← ht, h] at hc
        exact call_le_tauHat hc (F.now e (hevs e he))
  · -- le_ret
    intro x hx o ho hk
    obtain ⟨r, hr, rfl⟩ := histA_get ho
    simp only at hk
    rcases hmemL x hx with hx | hx
    · obtain ⟨r', hr', -, -, h2⟩ := hDs x hx
      rw [hr'] at hr; simp only [Option.some.injEq] at hr; subst hr
      show x.2 ≤ (r'.ret : Int)
      rw [h2]
      have := F.call_lt (List.mem_of_getElem? hr') hk
      omega
    · obtain ⟨e, he, hs⟩ := hLw x hx
      obtain ⟨r', hr', ht, hw, hd, h2⟩ := selEv_some hs
      rw [hr'] at hr; simp only [Option.some.injEq] at hr; subst hr
      show x.2 ≤ (r'.ret : Int)
      rw [h2]
      obtain ⟨es, τ, hes, ⟨es0, -, rfl⟩, hlt⟩ := F.known_ev (List.mem_of_getElem? hr') hk hd
      have hmem : kEv r'.tok r'.t τ ∈ evs := hes.subset (by simp [kEv])
      have hkey : evKey e = evKey (kEv r'.tok r'.t τ) := by
        rw [kEv_key, evKey_eq e, hw, ht]
      have hee := eq_of_nodup_map F.keys (hevs e he) hmem hkey
      rw [hee, kEv_clk]
      exact tauHat_le_ret hlt
  · -- known_mem
    intro k o ho hk
    obtain ⟨r, hr, rfl⟩ := histA_get ho
    simp only at hk
    have hrm := List.mem_of_getElem? hr
    have hkL : ∀ x, x.1 = k → (x ∈ witDs abs ∨ x ∈ witLw ρ abs evs es_a) →
        k ∈ (witL ρ abs evs es_a).map Prod.fst := by
      intro x hx1 hx
      rw [← hx1]
      exact List.mem_map_of_mem (hperm.mem_iff.2 (List.mem_append.2 hx))
    cases hd : defr r.t with
    | true =>
      refine hkL (k, r.call) rfl (Or.inl ?_)
      refine List.mem_filterMap.2 ⟨k, List.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1, ?_⟩
      unfold dsSel; rw [hr]
      simp [hk, hd]
    | false =>
      obtain ⟨es, τ, ⟨B, hB⟩, ⟨es0, -, rfl⟩, -⟩ := F.known_ev hrm hk hd
      have hmem : kEv r.tok r.t τ ∈ evs := by rw [← hB]; simp [kEv]
      have hW : kEv r.tok r.t τ ∈ evs.drop es_a.length := by
        have hsplit := List.prefix_iff_eq_append.1 F.pre
        rw [← hsplit] at hmem
        rcases List.mem_append.1 hmem with h | h
        · exfalso
          have h1 := F.old _ h
          have h2 := F.ev_call _ (hsplit ▸ List.mem_append_left _ h)
          rw [kEv_tok, kEv_clk, F.call_known hrm hk] at h2
          rw [kEv_clk] at h1
          unfold clkLe at h2; simp at h2; omega
        · exact h
      refine hkL (k, tauHat ρ τ) rfl (Or.inr ?_)
      refine List.mem_filterMap.2 ⟨_, hW, ?_⟩
      rw [selEv_of F.toks_nodup hr (kEv_tok _ _ _).symm (by rw [kEv_key]) hd, kEv_clk]
  · -- runs
    show (run (bboltM' (stEnd es_a)) (stEnd es_a) _).isSome
    have hn : ∀ k o, (fun k => decide (k ∉ (witDs abs).map Prod.fst)) k = false →
        (histA abs)[k]? = some o → ∀ s, (bboltM' (stEnd es_a)).step s o.val = some s := by
      intro k o hp ho s
      simp only [decide_eq_false_iff_not, Classical.not_not] at hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      obtain ⟨r, hr, hk, hd, -⟩ := hDs x hx
      obtain ⟨r', hr', rfl⟩ := histA_get ho
      rw [hr'] at hr; simp only [Option.some.injEq] at hr; subst hr
      have hres := F.defr_results (List.mem_of_getElem? hr') hk hd
      unfold defr at hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hd
      show stepA s (r'.t, r'.out) = some s
      unfold stepA runTxnA
      simp [hd.1, hd.2, hres, runOpsA]
    rw [run_filter_neutral _ hn, List.filter_map]
    unfold witL
    rw [foldr_insT_filter]
    · rw [List.filter_eq_self.2]
      · exact F.runs_W (stEnd es_a) (evs.drop es_a.length) es_a
          (List.prefix_iff_eq_append.1 F.pre) (Nat.le_refl _)
      · intro y hy
        simp only [Function.comp, decide_eq_true_eq]
        intro hm
        obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hm
        exact hdisj x hx y hy hxy
    · intro x hx
      simp only [Function.comp, decide_eq_false_iff_not, Classical.not_not]
      exact List.mem_map_of_mem hx
  · -- never
    intro o ho hk o' ho'
    unfold histA at ho ho'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ho
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 ho'
    simp only at hk ⊢
    have h1 := F.rec_unknown r hr hk
    have h2 := F.rec_bound r' hr'
    omega

end pure

end bbolt_etcdapi
end EtcdGrove
end Perennial
