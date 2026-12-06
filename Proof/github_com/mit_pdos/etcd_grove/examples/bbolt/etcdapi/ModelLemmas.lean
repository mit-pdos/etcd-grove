/-
Lean-first (no Rocq counterpart).

# etcdapi: pure lemmas of the model's proofs

The string order's `≤` (`¬ b < a`), lists sorted by it, and the entries of a map sorted by key:
a list of keys sorted and holding exactly a map's keys, paired with their values, is the map's
`toList` sorted by key (`map_keys_sorted`), so `bktEnts` (`pairs`) and `dumpA` (`dump`) are what
Go's "collect the keys, sort them, look each up" computes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The string order -/

theorem notLt_trans {a b c : GoString} (h1 : ¬ go.GoStringLt b a) (h2 : ¬ go.GoStringLt c b) :
    ¬ go.GoStringLt c a := by
  intro h3
  rcases Classical.em (go.GoStringLt a b) with h | h
  · exact h2 (go.goStringLt_trans h3 h)
  · have e := go.goStringLt_eq_of_not_lt h h1
    subst e; exact h2 h3

theorem lt_of_notLt_ne {a b : GoString} (h1 : ¬ go.GoStringLt b a) (h2 : a ≠ b) :
    go.GoStringLt a b := by
  rcases Classical.em (go.GoStringLt a b) with h | h
  · exact h
  · exact absurd (go.goStringLt_eq_of_not_lt h h1) h2

/-- A list sorted by `≤` with no duplicate is sorted by `<`. -/
theorem pairwise_lt_of_le {l : List GoString} (h : l.Pairwise fun a b => ¬ go.GoStringLt b a)
    (hn : l.Nodup) : l.Pairwise go.GoStringLt :=
  (h.and hn).imp fun ⟨h1, h2⟩ => lt_of_notLt_ne h1 h2

/-! ## Entries sorted by key -/

section sorted
variable {V : Type}

/-- Entries strictly increasing by key. -/
def keySorted (es : List (GoString × V)) : Prop := es.Pairwise fun a b => go.GoStringLt a.1 b.1

/-- A map's entries, sorted by key (`bktEnts`, `dumpA`). -/
abbrev sortedEnts (m : GMap GoString V) : List (GoString × V) :=
  m.toList.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))

theorem sortedEnts_sorted (m : GMap GoString V) : keySorted (sortedEnts m) := by
  unfold sortedEnts keySorted
  have hn : ((m.toList.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).map
      Prod.fst).Nodup :=
    (((List.mergeSort_perm m.toList _).map Prod.fst).nodup_iff).2 (GMap.toList_keys_nodup m)
  have hle : (m.toList.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).Pairwise
      (fun a b => (!decide (go.GoStringLt b.1 a.1)) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at *
      exact notLt_trans h1 h2
    · intro a b
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Bool.or_eq_true]
      rcases Classical.em (go.GoStringLt b.1 a.1) with h | h
      · right; exact go.goStringLt_asymm h
      · left; exact h
  rw [List.Nodup, List.pairwise_map] at hn
  refine (hle.and hn).imp (fun ⟨h1, h2⟩ => ?_)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
  exact lt_of_notLt_ne h1 h2

theorem mem_sortedEnts (m : GMap GoString V) (e : GoString × V) :
    e ∈ sortedEnts m ↔ m !! e.1 = some e.2 := by
  unfold sortedEnts
  rw [(List.mergeSort_perm _ _).mem_iff]
  obtain ⟨k, v⟩ := e
  exact GMap.mem_toList _ _ _

/-- Entry lists sorted by key with the same members are equal. -/
theorem keySorted_ext : ∀ (l1 l2 : List (GoString × V)), keySorted l1 → keySorted l2 →
    (∀ e, e ∈ l1 ↔ e ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: t1, b :: t2, h1, h2, h => by
    unfold keySorted at h1 h2
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      apply Classical.byContradiction
      intro hne
      have ha := (h a).1 List.mem_cons_self
      have hb := (h b).2 List.mem_cons_self
      rcases List.mem_cons.1 ha with e | ha'
      · exact hne e
      rcases List.mem_cons.1 hb with e | hb'
      · exact hne e.symm
      exact go.goStringLt_asymm (h2.1 a ha') (h1.1 b hb')
    subst hab
    congr 1
    apply keySorted_ext t1 t2 h1.2 h2.2
    intro e
    constructor
    · intro he
      rcases List.mem_cons.1 ((h e).1 (List.mem_cons_of_mem _ he)) with e' | he'
      · subst e'; exact absurd (h1.1 _ he) (go.goStringLt_irrefl _)
      · exact he'
    · intro he
      rcases List.mem_cons.1 ((h e).2 (List.mem_cons_of_mem _ he)) with e' | he'
      · subst e'; exact absurd (h2.1 _ he) (go.goStringLt_irrefl _)
      · exact he'

/-- **Go's "collect the keys, sort them, look each up"**: a sorted list of exactly the keys of
`m`, each paired with its value, is `m`'s entries sorted by key. -/
theorem map_keys_sorted (m : GMap GoString V) (ks : List GoString) (g : GoString → V)
    (hmem : ∀ k, k ∈ ks ↔ (m !! k).isSome) (hnd : ks.Nodup)
    (hs : ks.Pairwise fun a b => ¬ go.GoStringLt b a)
    (hg : ∀ k v, m !! k = some v → g k = v) :
    ks.map (fun k => (k, g k)) = sortedEnts m := by
  apply keySorted_ext
  · unfold keySorted
    rw [List.pairwise_map]
    exact pairwise_lt_of_le hs hnd
  · exact sortedEnts_sorted m
  · intro e
    rw [mem_sortedEnts]
    obtain ⟨k, v⟩ := e
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨k', hk', rfl, rfl⟩
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 ((hmem k').1 hk')
      rw [hv', hg k' v' hv']
    · intro hv
      exact ⟨k, (hmem k).2 (by rw [hv]; rfl), rfl, hg k v hv⟩

end sorted

theorem bktEnts_eq_sortedEnts (b : BktData) : bktEnts b = sortedEnts b := rfl

theorem dumpA_eq (D : Data) : dumpA D = (sortedEnts D).map fun p => (p.1, bktEnts p.2) := rfl

/-- A bucket's entries from its sorted keys. -/
theorem bktEnts_of_keys (b : BktData) (ks : List GoString)
    (hmem : ∀ k, k ∈ ks ↔ (b !! k).isSome) (hnd : ks.Nodup)
    (hs : ks.Pairwise fun a b => ¬ go.GoStringLt b a) :
    ks.map (fun k => (k, (b !! k).getD [])) = bktEnts b :=
  map_keys_sorted b ks _ hmem hnd hs fun k v h => by rw [h]; rfl

/-- A state's dump from its sorted bucket names. -/
theorem dumpA_of_keys (D : Data) (ks : List GoString) (g : GoString → BktData)
    (hmem : ∀ k, k ∈ ks ↔ (D !! k).isSome) (hnd : ks.Nodup)
    (hs : ks.Pairwise fun a b => ¬ go.GoStringLt b a)
    (hg : ∀ k v, D !! k = some v → g k = v) :
    ks.map (fun k => (k, bktEnts (g k))) = dumpA D := by
  rw [dumpA_eq, ← map_keys_sorted D ks g hmem hnd hs hg, List.map_map]
  rfl

/-! ## Results -/

theorem resA_eq_iff (ra rb : ResA) : ra = rb ↔ ra.code = rb.code ∧ ra.found = rb.found ∧
    ra.val = rb.val ∧ ra.pairs = rb.pairs ∧ ra.dump = rb.dump := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, _, _, _⟩ := ra
    obtain ⟨_, _, _, _, _⟩ := rb
    rintro ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5; rfl

/-! ## `upTo` -/

/-- `upTo`'s loop over the entries `l`, having collected `acc`. -/
def upLoop (k : GoString) : List BoltEnt → List BoltEnt → List BoltEnt
  | acc, [] => acc
  | acc, p :: l => if p.1 = k then acc ++ [p] else upLoop k (acc ++ [p]) l

open Classical in
theorem upLoop_eq (k : GoString) : ∀ (acc l : List BoltEnt), keySorted l →
    upLoop k acc l = acc ++ (if ∃ v, (k, v) ∈ l then
      l.filter (fun p => decide (¬ go.GoStringLt k p.1)) else l)
  | acc, [], _ => by simp [upLoop]
  | acc, p :: l, hs => by
    unfold keySorted at hs
    rw [List.pairwise_cons] at hs
    unfold upLoop
    by_cases hp : p.1 = k
    · have hex : ∃ v, (k, v) ∈ p :: l := ⟨p.2, by rw [← hp]; exact List.mem_cons_self⟩
      have hf : l.filter (fun p => decide (¬ go.GoStringLt k p.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have := hs.1 q hq
        rw [hp] at this
        simp [this]
      rw [if_pos hp, if_pos hex, List.filter_cons, if_pos (by rw [hp]; simp [go.goStringLt_irrefl]),
        hf]
    · rw [if_neg hp, upLoop_eq k (acc ++ [p]) l hs.2, List.append_assoc]
      congr 1
      have hiff : (∃ v, (k, v) ∈ p :: l) ↔ ∃ v, (k, v) ∈ l := by
        constructor
        · rintro ⟨v, hv⟩
          rcases List.mem_cons.1 hv with h | h
          · exact absurd (by rw [← h]) hp
          · exact ⟨v, h⟩
        · rintro ⟨v, hv⟩; exact ⟨v, List.mem_cons_of_mem _ hv⟩
      by_cases hex : ∃ v, (k, v) ∈ l
      · rw [if_pos (hiff.2 hex), if_pos hex, List.filter_cons]
        obtain ⟨v, hv⟩ := hex
        have hlt := hs.1 _ hv
        rw [if_pos (by simp only at hlt; simp [go.goStringLt_asymm hlt])]
        rfl
      · rw [if_neg (fun h => hex (hiff.1 h)), if_neg hex]
        rfl

theorem upLoop_upToA [GooseExts] (b : BktData) (op : EOp) : upLoop op.Key' [] (bktEnts b) = upToA b op := by
  rw [upLoop_eq _ _ (bktEnts b) (sortedEnts_sorted b), List.nil_append]
  unfold upToA
  have hiff : (∃ v, (op.Key', v) ∈ bktEnts b) ↔ (b !! op.Key').isSome := by
    constructor
    · rintro ⟨v, hv⟩
      rw [bktEnts_eq_sortedEnts, mem_sortedEnts] at hv
      simp [hv]
    · intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
      exact ⟨v, by rw [bktEnts_eq_sortedEnts, mem_sortedEnts]; exact hv⟩
  by_cases h : (b !! op.Key').isSome
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem drop_map_cons {α β : Type} (f : α → β) (l : List α) (j : Nat) (x : α)
    (h : l[j]? = some x) : (l.drop j).map f = f x :: (l.drop (j + 1)).map f := by
  have hj : j < l.length := (List.getElem?_eq_some_iff.1 h).1
  rw [List.drop_eq_getElem_cons hj, List.map_cons]
  rw [List.getElem?_eq_getElem hj] at h
  rw [Option.some.inj h]

/-! ## `rangeOf` -/

section range
variable [GooseExts]

/-- `rangeOf`'s loop over the entries `l`, having collected `acc` (Go's loop, case for case). -/
def rangeLoop (op : EOp) : List BoltEnt → List BoltEnt → List BoltEnt
  | acc, [] => acc
  | acc, p :: l =>
    if go.GoStringLt p.1 op.Key' then rangeLoop op acc l
    else if (op.End' = [] ∧ p.1 ≠ op.Key') ∨ (op.End' ≠ [] ∧ ¬ go.GoStringLt p.1 op.End') then acc
    else if op.End' = [] ∨ (acc ++ [p]).length = op.Limit'.toNat then acc ++ [p]
    else rangeLoop op (acc ++ [p]) l

theorem rangeLoop_noEnd (op : EOp) (hE : op.End' = []) : ∀ (acc l : List BoltEnt), keySorted l →
    rangeLoop op acc l = acc ++ (match l.find? (fun p => decide (p.1 = op.Key')) with
      | some p => [p] | none => [])
  | acc, [], _ => by simp [rangeLoop]
  | acc, p :: l, hs => by
    unfold keySorted at hs
    rw [List.pairwise_cons] at hs
    unfold rangeLoop
    by_cases h1 : go.GoStringLt p.1 op.Key'
    · rw [if_pos h1, rangeLoop_noEnd op hE acc l hs.2, List.find?_cons_of_neg]
      intro h; simp only [decide_eq_true_eq] at h; rw [h] at h1; exact go.goStringLt_irrefl _ h1
    · rw [if_neg h1]
      by_cases h2 : p.1 = op.Key'
      · rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> contradiction), if_pos (Or.inl hE),
          List.find?_cons_of_pos (by simp [h2])]
      · have hn : l.find? (fun p => decide (p.1 = op.Key')) = none := by
          rw [List.find?_eq_none]
          intro q hq hqk
          simp only [decide_eq_true_eq] at hqk
          have hlt := hs.1 q hq
          rw [hqk] at hlt
          exact h1 hlt
        rw [if_pos (Or.inl ⟨hE, h2⟩), List.find?_cons_of_neg (by simp [h2]), hn]
        simp

/-- The entries a range with an `End` keeps. -/
abbrev rangeF (op : EOp) (l : List BoltEnt) : List BoltEnt :=
  l.filter fun p => decide (¬ go.GoStringLt p.1 op.Key' ∧ go.GoStringLt p.1 op.End')

theorem rangeLoop_end (op : EOp) (hE : op.End' ≠ []) : ∀ (acc l : List BoltEnt), keySorted l →
    (op.Limit' = 0 ∨ acc.length < op.Limit'.toNat) →
    rangeLoop op acc l = acc ++ (if op.Limit' = 0 then rangeF op l
      else (rangeF op l).take (op.Limit'.toNat - acc.length))
  | acc, [], _, _ => by simp [rangeLoop]
  | acc, p :: l, hs, hl => by
    unfold keySorted at hs
    rw [List.pairwise_cons] at hs
    unfold rangeLoop
    by_cases h1 : go.GoStringLt p.1 op.Key'
    · rw [if_pos h1, rangeLoop_end op hE acc l hs.2 hl, rangeF, rangeF,
        List.filter_cons_of_neg (by simp [h1])]
    · rw [if_neg h1]
      by_cases h3 : go.GoStringLt p.1 op.End'
      · rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> contradiction),
          rangeF, List.filter_cons_of_pos (by simp [h1, h3])]
        by_cases h4 : (acc ++ [p]).length = op.Limit'.toNat
        · have hL : op.Limit' ≠ 0 := by
            intro h; rw [h] at h4; simp at h4
          rw [if_pos (Or.inr h4), if_neg hL]
          simp only [List.length_append, List.length_singleton] at h4
          rw [← h4, show acc.length + 1 - acc.length = 0 + 1 by omega, List.take_succ_cons,
            List.take_zero]
        · rw [if_neg (by rintro (h | h) <;> contradiction)]
          have hl' : op.Limit' = 0 ∨ (acc ++ [p]).length < op.Limit'.toNat := by
            rcases hl with h | h
            · exact Or.inl h
            · right; simp only [List.length_append, List.length_singleton] at h4 ⊢; omega
          rw [rangeLoop_end op hE (acc ++ [p]) l hs.2 hl', List.append_assoc]
          congr 1
          by_cases hL : op.Limit' = 0
          · simp [hL, rangeF]
          · rw [if_neg hL, if_neg hL]
            have hlt : acc.length < op.Limit'.toNat := hl.resolve_left hL
            simp only [List.length_append, List.length_singleton]
            rw [show op.Limit'.toNat - acc.length = (op.Limit'.toNat - (acc.length + 1)) + 1 by
              simp only [List.length_append, List.length_singleton] at h4; omega,
              List.take_succ_cons]
            rfl
      · have hn : rangeF op (p :: l) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq hqd
          simp only [decide_eq_true_eq] at hqd
          rcases List.mem_cons.1 hq with rfl | hq
          · exact h3 hqd.2
          · exact h3 (go.goStringLt_trans (hs.1 q hq) hqd.2)
        rw [if_pos (Or.inr ⟨hE, h3⟩), hn]
        simp

theorem rangeLoop_rangeA (b : BktData) (op : EOp) : rangeLoop op [] (bktEnts b) = rangeA b op := by
  unfold rangeA
  by_cases hE : op.End' = []
  · rw [if_pos hE, rangeLoop_noEnd op hE [] (bktEnts b) (sortedEnts_sorted b), List.nil_append]
    cases hb : b !! op.Key' with
    | none =>
      rw [show (bktEnts b).find? (fun p => decide (p.1 = op.Key')) = none by
        rw [List.find?_eq_none]
        intro q hq hqk
        simp only [decide_eq_true_eq] at hqk
        rw [bktEnts_eq_sortedEnts, mem_sortedEnts, hqk, hb] at hq
        cases hq]
    | some v =>
      cases hf : (bktEnts b).find? (fun p => decide (p.1 = op.Key')) with
      | none =>
        exfalso
        rw [List.find?_eq_none] at hf
        exact hf (op.Key', v) (by rw [bktEnts_eq_sortedEnts, mem_sortedEnts]; exact hb) (by simp)
      | some q =>
        have hq := List.mem_of_find?_eq_some hf
        have hqk := List.find?_some hf
        simp only [decide_eq_true_eq] at hqk
        rw [bktEnts_eq_sortedEnts, mem_sortedEnts, hqk, hb] at hq
        obtain ⟨q1, q2⟩ := q
        simp only at hqk hq
        rw [hqk, Option.some.inj hq]
  · rw [if_neg hE, rangeLoop_end op hE [] (bktEnts b) (sortedEnts_sorted b) (by
      by_cases hL : op.Limit' = 0
      · exact Or.inl hL
      · right; simp only [List.length_nil]
        rcases Nat.eq_zero_or_pos op.Limit'.toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hL
        · exact h), List.nil_append, List.length_nil, Nat.sub_zero]

theorem not_lt_of_le' {a b : GoString} (h : go.GoStringLe a b) : ¬ go.GoStringLt b a := by
  rcases h with rfl | h
  · exact go.goStringLt_irrefl _
  · exact go.goStringLt_asymm h

theorem lt_of_not_le' {a b : GoString} (h : ¬ go.GoStringLe a b) : go.GoStringLt b a :=
  lt_of_notLt_ne (fun h' => h (Or.inr h')) (fun e => h (Or.inl e.symm))

theorem len_eq_limit (x L : w64) (hx : 0 ≤ sint.Z x) : sint.nat x = L.toNat ↔ x = L := by
  constructor
  · intro h; word
  · intro h; subst h; word

theorem rangeLoop_cons_stop (op : EOp) (acc l : List BoltEnt) (p : BoltEnt)
    (h1 : ¬ go.GoStringLt p.1 op.Key')
    (h2 : (op.End' = [] ∧ p.1 ≠ op.Key') ∨ (op.End' ≠ [] ∧ ¬ go.GoStringLt p.1 op.End')) :
    rangeLoop op acc (p :: l) = acc := by
  rw [rangeLoop, if_neg h1, if_pos h2]

theorem rangeLoop_cons_last (op : EOp) (acc l : List BoltEnt) (p : BoltEnt)
    (h1 : ¬ go.GoStringLt p.1 op.Key')
    (h2 : ¬ ((op.End' = [] ∧ p.1 ≠ op.Key') ∨ (op.End' ≠ [] ∧ ¬ go.GoStringLt p.1 op.End')))
    (h3 : op.End' = [] ∨ (acc ++ [p]).length = op.Limit'.toNat) :
    rangeLoop op acc (p :: l) = acc ++ [p] := by
  rw [rangeLoop, if_neg h1, if_neg h2, if_pos h3]

theorem rangeLoop_cons_next (op : EOp) (acc l : List BoltEnt) (p : BoltEnt)
    (h1 : ¬ go.GoStringLt p.1 op.Key')
    (h2 : ¬ ((op.End' = [] ∧ p.1 ≠ op.Key') ∨ (op.End' ≠ [] ∧ ¬ go.GoStringLt p.1 op.End')))
    (h3 : ¬ (op.End' = [] ∨ (acc ++ [p]).length = op.Limit'.toNat)) :
    rangeLoop op acc (p :: l) = rangeLoop op (acc ++ [p]) l := by
  rw [rangeLoop, if_neg h1, if_neg h2, if_neg h3]

end range

/-! ## `apply` -/

section applyS
variable [GooseExts]

/-- `applyA` once its operation is allowed. -/
def applyOkA (D : Data) (op : EOp) : Data × ResA :=
  if op.Kind' = kHash ∨ op.Kind' = kSnapshot then (D, { dump := dumpA D })
  else if op.Kind' = kCreateBucket then
    if (D !! op.Bucket').isSome then (D, {}) else (GMap.insert op.Bucket' ∅ D, {})
  else if op.Kind' = kDeleteBucket then
    if (D !! op.Bucket').isSome then (GMap.delete op.Bucket' D, { found := true }) else (D, {})
  else
    match D !! op.Bucket' with
    | none => (D, { code := cNoBucket })
    | some b =>
      if op.Kind' = kGet then (D, { found := (b !! op.Key').isSome, val := (b !! op.Key').getD [] })
      else if op.Kind' = kRange then (D, { pairs := rangeA b op })
      else if op.Kind' = kUpTo then (D, { pairs := upToA b op })
      else if op.Kind' = kForEach then (D, { pairs := bktEnts b })
      else if op.Kind' = kPut then (GMap.insert op.Bucket' (GMap.insert op.Key' op.Val' b) D, {})
      else if op.Kind' = kDelete then (GMap.insert op.Bucket' (GMap.delete op.Key' b) D, {})
      else (D, { code := cBad })

theorem applyA_bad (D : Data) (w : Bool) (op : EOp)
    (h : (writesA op.Kind' = true ∧ w = false) ∨ (op.Kind' = kSnapshot ∧ w = true)) :
    applyA D w op = (D, { code := cBad }) := by
  unfold applyA; rw [if_pos h]

theorem applyA_ok (D : Data) (w : Bool) (op : EOp)
    (h : ¬((writesA op.Kind' = true ∧ w = false) ∨ (op.Kind' = kSnapshot ∧ w = true))) :
    applyA D w op = applyOkA D op := by
  unfold applyA applyOkA; rw [if_neg h]; rfl

/-- The whole-database read (`audit`'s one `opHash`, the other fields empty). -/
def hashOp : EOp := { Kind' := W8 4, Bucket' := [], Key' := [], Val' := [], End' := [], Limit' := 0 }

/-- `audit`'s view reads the dump of the state. -/
theorem runTxnA_hash (D : Data) : (runTxnA D ⟨false, [hashOp], false⟩).2 = [{ dump := dumpA D }] := by
  simp [runTxnA, runOpsA, applyA, hashOp, writesA, kHash, kSnapshot, kPut, kDelete, kCreateBucket,
    kDeleteBucket]

end applyS

section resLits
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- A fresh `Result` with nil slices. -/
theorem resOwn_plain (r : EResult) (ra : ResA) :
    (⌜r.Code' = ra.code ∧ r.Found' = ra.found ∧ r.Val' = ra.val ∧ r.Pairs' = slice.nil ∧
      r.Dump' = slice.nil ∧ ra.pairs = [] ∧ ra.dump = []⌝ : IProp GF) ⊢ resOwn (DFrac.own 1) r ra := by
  unfold resOwn pairsOwn dumpOwn
  iintro %h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [h4, h5, h6, h7]
  isplitr
  · ipureintro; exact ⟨h1, h2, h3⟩
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    · ipureintro; rfl
  · iexists []
    isplitr
    · iapply ownSlice_nil
    · iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- A fresh `Result` holding entries. -/
theorem resOwn_pairs (r : EResult) (ra : ResA) :
    (⌜r.Code' = ra.code ∧ r.Found' = ra.found ∧ r.Val' = ra.val ∧
      r.Dump' = slice.nil ∧ ra.dump = []⌝ ∗ pairsOwn (DFrac.own 1) r.Pairs' ra.pairs : IProp GF) ⊢
      resOwn (DFrac.own 1) r ra := by
  unfold resOwn dumpOwn
  iintro ⟨%h, Hp⟩
  obtain ⟨h1, h2, h3, h5, h7⟩ := h
  rw [h5, h7]
  isplitr
  · ipureintro; exact ⟨h1, h2, h3⟩
  isplitl [Hp]
  · iexact Hp
  · iexists []
    isplitr
    · iapply ownSlice_nil
    · iapply BigSepL2.bigSepL2_nil.2; iempintro

/-- A fresh `Result` holding a dump. -/
theorem resOwn_dump (r : EResult) (ra : ResA) :
    (⌜r.Code' = ra.code ∧ r.Found' = ra.found ∧ r.Val' = ra.val ∧
      r.Pairs' = slice.nil ∧ ra.pairs = []⌝ ∗ dumpOwn (DFrac.own 1) r.Dump' ra.dump : IProp GF) ⊢
      resOwn (DFrac.own 1) r ra := by
  unfold resOwn pairsOwn
  iintro ⟨%h, Hd⟩
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  rw [h4, h6]
  isplitr
  · ipureintro; exact ⟨h1, h2, h3⟩
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    · ipureintro; rfl
  · iexact Hd

/-- A state value after inserting the bucket `b` (a read-only map `ml`) as `n`. -/
theorem stateOwn_insert (c : Loc) (M : GMap GoString GoMap) (D : Data) (n : GoString) (ml : GoMap)
    (b : BktData) :
    (⌜∀ k, (M !! k).isSome = (D !! k).isSome⌝ ∗ c ↦$□ (GMap.insert n ml M) ∗ ml ↦$□ b ∗
      □ (∀ (k : GoString) (ml' : GoMap), ⌜M !! k = some ml'⌝ → ∃ b', ⌜D !! k = some b'⌝ ∗ ml' ↦$□ b') :
      IProp GF) ⊢ stateOwn DFrac.discard c (GMap.insert n b D) := by
  unfold stateOwn
  iintro ⟨%Hd, #Hc, #Hml, #Hb⟩
  iexists (GMap.insert n ml M)
  isplitr; · iexact Hc
  isplitr
  · ipureintro
    intro k
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases h : n = k
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; exact Hd k
  imodintro
  iintro %k %ml' %hk
  rw [GMap.lookup_insert_eq_iff] at hk
  by_cases h : n = k
  · rw [if_pos h] at hk
    cases hk
    iexists b
    isplitr
    · ipureintro; rw [GMap.lookup_insert_eq_iff, if_pos h]
    iexact Hml
  · rw [if_neg h] at hk
    ihave Hx := Hb $$ %k %ml' %hk
    icases Hx with ⟨%b', %hb', Hx⟩
    iexists b'
    isplitr
    · ipureintro; rw [GMap.lookup_insert_eq_iff, if_neg h]; exact hb'
    iexact Hx

/-- A state value after deleting the bucket `n`. -/
theorem stateOwn_delete (c : Loc) (M : GMap GoString GoMap) (D : Data) (n : GoString) :
    (⌜∀ k, (M !! k).isSome = (D !! k).isSome⌝ ∗ c ↦$□ (GMap.delete n M) ∗
      □ (∀ (k : GoString) (ml' : GoMap), ⌜M !! k = some ml'⌝ → ∃ b', ⌜D !! k = some b'⌝ ∗ ml' ↦$□ b') :
      IProp GF) ⊢ stateOwn DFrac.discard c (GMap.delete n D) := by
  unfold stateOwn
  iintro ⟨%Hd, #Hc, #Hb⟩
  iexists (GMap.delete n M)
  isplitr; · iexact Hc
  isplitr
  · ipureintro
    intro k
    rw [GMap.lookup_delete_iff, GMap.lookup_delete_iff]
    by_cases h : n = k
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; exact Hd k
  imodintro
  iintro %k %ml' %hk
  rw [GMap.lookup_delete_iff] at hk
  by_cases h : n = k
  · rw [if_pos h] at hk; cases hk
  · rw [if_neg h] at hk
    ihave Hx := Hb $$ %k %ml' %hk
    icases Hx with ⟨%b', %hb', Hx⟩
    iexists b'
    isplitr
    · ipureintro; rw [GMap.lookup_delete_iff, if_neg h]; exact hb'
    iexact Hx

end resLits

/-! ## `runTxn` -/

theorem runOpsA_snoc [GooseExts] (w : Bool) (op : EOp) : ∀ (D : Data) (l : List EOp),
    runOpsA D w (l ++ [op]) = ((applyA (runOpsA D w l).1 w op).1,
      (runOpsA D w l).2 ++ [(applyA (runOpsA D w l).1 w op).2])
  | D, [] => by simp [runOpsA]
  | D, x :: l => by simp only [List.cons_append, runOpsA]; rw [runOpsA_snoc w op _ l]

/-! ## `stateOf` -/

theorem bktOfA_take_succ (es : List BoltEnt) (k : Nat) (p : BoltEnt) (h : es[k]? = some p) :
    bktOfA (es.take (k + 1)) = GMap.insert p.1 p.2 (bktOfA (es.take k)) := by
  unfold bktOfA; rw [List.take_add_one, h]; simp [List.foldl_append]

theorem stateOfA_take_succ (d : List (GoString × List BoltEnt)) (j : Nat)
    (e : GoString × List BoltEnt) (h : d[j]? = some e) :
    stateOfA (d.take (j + 1)) = GMap.insert e.1 (bktOfA e.2) (stateOfA (d.take j)) := by
  unfold stateOfA; rw [List.take_add_one, h]; simp [List.foldl_append]

section foldIns
variable {V W : Type}

/-- Inserting a list's entries leaves a key none of them has as it was. -/
theorem foldl_insert_lookup_nmem (f : V → W) (k : GoString) :
    ∀ (l : List (GoString × V)) (m0 : GMap GoString W), k ∉ l.map Prod.fst →
    (l.foldl (fun m p => GMap.insert p.1 (f p.2) m) m0) !! k = m0 !! k
  | [], _, _ => rfl
  | p :: l, m0, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_insert_lookup_nmem f k l _ h.2]
    exact GMap.lookup_insert_ne m0 (f p.2) (fun e => h.1 e.symm)

/-- Inserting a list's entries, its keys distinct, maps each key to its entry's value. -/
theorem foldl_insert_lookup_mem (f : V → W) (k : GoString) (v : V) :
    ∀ (l : List (GoString × V)) (m0 : GMap GoString W), (l.map Prod.fst).Nodup → (k, v) ∈ l →
    (l.foldl (fun m p => GMap.insert p.1 (f p.2) m) m0) !! k = some (f v)
  | [], _, _, h => absurd h List.not_mem_nil
  | p :: l, m0, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with e | h'
    · subst e
      rw [foldl_insert_lookup_nmem f k l _ hnd.1]
      exact GMap.lookup_insert _ _ _
    · exact foldl_insert_lookup_mem f k v l _ hnd.2 h'

/-- Rebuilding a map from its sorted entries, each value through `f`. -/
theorem lookup_foldl_sortedEnts (f : V → W) (m : GMap GoString V) (k : GoString) :
    ((sortedEnts m).foldl (fun s p => GMap.insert p.1 (f p.2) s) ∅) !! k = (m !! k).map f := by
  have hnd : ((sortedEnts m).map Prod.fst).Nodup :=
    (((List.mergeSort_perm m.toList _).map Prod.fst).nodup_iff).2 (GMap.toList_keys_nodup m)
  cases h : m !! k with
  | some v => exact foldl_insert_lookup_mem f k v _ ∅ hnd ((mem_sortedEnts m (k, v)).2 h)
  | none =>
    rw [foldl_insert_lookup_nmem f k _ ∅ ?_]
    · rfl
    · intro hk
      obtain ⟨e, he, hek⟩ := List.mem_map.1 hk
      have := (mem_sortedEnts m e).1 he
      rw [hek, h] at this
      cases this

end foldIns

/-- A bucket rebuilt from its entries is the bucket. -/
theorem bktOfA_bktEnts (b : BktData) : bktOfA (bktEnts b) = b := by
  apply GMap.map_eq; intro k
  unfold bktOfA
  exact (lookup_foldl_sortedEnts id b k).trans Option.map_id'

/-- **A state rebuilt from its dump is the state** (`stateOf(dump(D))`). -/
theorem stateOfA_dumpA (D : Data) : stateOfA (dumpA D) = D := by
  apply GMap.map_eq; intro k
  unfold stateOfA
  rw [dumpA_eq, List.foldl_map]
  refine (lookup_foldl_sortedEnts (fun b => bktOfA (bktEnts b)) D k).trans ?_
  cases D !! k <;> simp [bktOfA_bktEnts]

/-! ## Maps -/

/-- A map included in another of the same size is equal to it. -/
theorem gmap_eq_of_sub_size {V : Type} (m1 m2 : GMap GoString V)
    (hsub : ∀ k v, m1 !! k = some v → m2 !! k = some v) (hs : GMap.size m1 = GMap.size m2) :
    m1 = m2 := by
  apply GMap.map_eq; intro k
  cases h1 : m1 !! k with
  | some v => exact (hsub k v h1).symm
  | none =>
    cases h2 : m2 !! k with
    | none => rfl
    | some v =>
      exfalso
      have hsubl : m1.domList ⊆ m2.domList := fun x hx => by
        rw [GMap.mem_dom_list] at hx ⊢
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hx
        rw [hsub x w hw]; rfl
      have hp := (List.subperm_of_subset (GMap.nodup_dom_list m1) hsubl).perm_of_length_le
        (by rw [← GMap.size_eq_dom_list_length, ← GMap.size_eq_dom_list_length, hs]; exact Nat.le_refl _)
      have hk : k ∈ m2.domList := by rw [GMap.mem_dom_list, h2]; rfl
      have := (GMap.mem_dom_list m1 k).1 (hp.mem_iff.2 hk)
      rw [h1] at this; exact Bool.false_ne_true this

/-- Maps with the same keys have the same size. -/
theorem gmap_size_eq {V W : Type} (m1 : GMap GoString V) (m2 : GMap GoString W)
    (h : ∀ k, (m1 !! k).isSome = (m2 !! k).isSome) : GMap.size m1 = GMap.size m2 := by
  rw [GMap.size_eq_dom_list_length m1]
  exact (GMap.size_eq_length m2 m1.domList (GMap.nodup_dom_list m1)
    (fun k => by rw [GMap.mem_dom_list, h k])).symm

theorem w64_size_inj (n m : Nat) (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) (h : W64 (n : Int) = W64 m) :
    n = m := by
  have := congrArg BitVec.toNat h
  simp [W64] at this
  omega

/-! ## Go values -/

theorem map_entOf_inj [GooseExts] : ∀ {pa pb : List EPair}, pa.map entOf = pb.map entOf → pa = pb
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: pa, q :: pb, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hpq : p = q := by
      cases p; cases q; simp only [entOf, Prod.mk.injEq] at h; rw [h.1.1, h.1.2]
    rw [hpq, map_entOf_inj h.2]

theorem w64_eq_of_nat (x y : w64) (hx : 0 ≤ sint.Z x) (hy : 0 ≤ sint.Z y)
    (h : sint.nat x = sint.nat y) : x = y := by word

theorem set_self_of_get {α : Type} (l : List α) (i : Nat) (v : α) (h : l[i]? = some v) :
    l.set i v = l := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have hi : i < l.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, Option.some.injEq]
    rw [List.getElem?_eq_getElem hi] at h; exact (Option.some.inj h).symm
  · simp [hij]

section acc
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- A `Bkt`'s `Name` field, through its points-to. -/
theorem bktName_acc (l : Loc) (v : EBkt) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊢
      l.[github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt, go!"Name"] ↦{dq} v.Name' ∗
      (l.[github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt, go!"Name"] ↦{dq} v.Name' -∗
        l ↦{dq} v) :=
  AccessStrict.access_strict

/-- A `Bkt`'s `Pairs` field, through its points-to. -/
theorem bktPairs_acc (l : Loc) (v : EBkt) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊢
      l.[github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt, go!"Pairs"] ↦{dq} v.Pairs' ∗
      (l.[github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt, go!"Pairs"] ↦{dq} v.Pairs' -∗
        l ↦{dq} v) :=
  AccessStrict.access_strict

/-- A `Result`'s `Dump` field, through its points-to. -/
theorem resDump_acc (l : Loc) (v : EResult) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊢
      l.[github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Result, go!"Dump"] ↦{dq} v.Dump' ∗
      (l.[github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Result, go!"Dump"] ↦{dq} v.Dump' -∗
        l ↦{dq} v) :=
  AccessStrict.access_strict

end acc

/-! ## Insertion sort -/

/-- The string order's `≤`. -/
abbrev strLe (a b : GoString) : Prop := ¬ go.GoStringLt b a

/-- The inner loop is done: `x` sorts after every element of `L`. -/
theorem sorted_insert_done (L R : List GoString) (x : GoString) (hL : L.Pairwise strLe)
    (hR : R.Pairwise strLe) (hLR : ∀ a ∈ L, ∀ c ∈ R, strLe a c) (hxR : ∀ c ∈ R, strLe x c)
    (hLx : ∀ a ∈ L, strLe a x) : (L ++ x :: R).Pairwise strLe := by
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨hL, ⟨hxR, hR⟩, ?_⟩
  intro a ha c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hLx a ha
  · exact hLR a ha c hc

/-- `x` sorts after the last element of a sorted `L`, so after all of them. -/
theorem le_last_all (L0 : List GoString) (b x : GoString) (hL : (L0 ++ [b]).Pairwise strLe)
    (hbx : strLe b x) : ∀ a ∈ L0 ++ [b], strLe a x := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact notLt_trans ((List.pairwise_append.1 hL).2.2 a ha b (by simp)) hbx
  · simp only [List.mem_singleton] at ha; subst ha; exact hbx

/-- The inner loop's swap keeps its invariant. -/
theorem swap_step (L0 R : List GoString) (b x : GoString) (hL : (L0 ++ [b]).Pairwise strLe)
    (hR : R.Pairwise strLe) (hLR : ∀ a ∈ L0 ++ [b], ∀ c ∈ R, strLe a c)
    (hxR : ∀ c ∈ R, strLe x c) (hlt : go.GoStringLt x b) :
    L0.Pairwise strLe ∧ (b :: R).Pairwise strLe ∧ (∀ a ∈ L0, ∀ c ∈ b :: R, strLe a c) ∧
      (∀ c ∈ b :: R, strLe x c) := by
  have hL' := List.pairwise_append.1 hL
  refine ⟨hL'.1, List.pairwise_cons.2 ⟨hLR b (by simp), hR⟩, ?_, ?_⟩
  · intro a ha c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hL'.2.2 a ha c (by simp)
    · exact hLR a (List.mem_append_left _ ha) c hc
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact go.goStringLt_asymm hlt
    · exact hxR c hc

/-- Swapping two adjacent elements. -/
theorem set_swap_adj {α : Type} (L : List α) (b a : α) (T : List α) :
    ((L ++ b :: a :: T).set (L.length + 1) b).set L.length a = L ++ a :: b :: T := by
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  simp

theorem set_swap_adj' {α : Type} (L : List α) (b a : α) (T : List α) :
    ((L ++ b :: a :: T).set L.length a).set (L.length + 1) b = L ++ a :: b :: T := by
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  simp


section persist
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- A result's entries made read-only for good. -/
theorem pairsOwn_persist (sl : GoSlice) (es : List BoltEnt) :
    pairsOwn (GF := GF) (DFrac.own 1) sl es ⊢ |==> pairsOwn DFrac.discard sl es := by
  unfold pairsOwn
  iintro ⟨%ps, Hs, %h⟩
  imod ownSlice_persist _ _ _ $$ Hs with Hs
  imodintro
  iexists ps
  iframe Hs
  ipureintro; exact h

theorem bktOwns_persist : ∀ (bs : List EBkt) (d : List (GoString × List BoltEnt)),
    ([∗list] b;e ∈ bs;d, bktOwn (GF := GF) (DFrac.own 1) b e) ⊢
      |==> [∗list] b;e ∈ bs;d, bktOwn DFrac.discard b e
  | [], [] => by iintro -; imodintro; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _ => by iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | b :: bs, e :: d => by
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨H1, H2⟩
    ihave ⟨%h1, Hp⟩ : (⌜b.Name' = e.1⌝ ∗ pairsOwn (DFrac.own 1) b.Pairs' e.2 : IProp GF) $$ [H1]
    · unfold bktOwn; iexact H1
    imod pairsOwn_persist _ _ $$ Hp with Hp
    imod bktOwns_persist bs d $$ H2 with H2
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe H2
    unfold bktOwn
    iframe Hp
    ipureintro; exact h1

theorem dumpOwn_persist (sl : GoSlice) (d : List (GoString × List BoltEnt)) :
    dumpOwn (GF := GF) (DFrac.own 1) sl d ⊢ |==> dumpOwn DFrac.discard sl d := by
  unfold dumpOwn
  iintro ⟨%bs, Hs, Hb⟩
  imod ownSlice_persist _ _ _ $$ Hs with Hs
  imod bktOwns_persist bs d $$ Hb with Hb
  imodintro
  iexists bs
  iframe

theorem resOwn_persist (r : EResult) (ra : ResA) :
    resOwn (GF := GF) (DFrac.own 1) r ra ⊢ |==> resOwn DFrac.discard r ra := by
  unfold resOwn
  iintro ⟨%h, Hp, Hd⟩
  imod pairsOwn_persist _ _ $$ Hp with Hp
  imod dumpOwn_persist _ _ $$ Hd with Hd
  imodintro
  iframe
  ipureintro; exact h

theorem resOwns_persist : ∀ (xs : List EResult) (ras : List ResA),
    ([∗list] r;ra ∈ xs;ras, resOwn (GF := GF) (DFrac.own 1) r ra) ⊢
      |==> [∗list] r;ra ∈ xs;ras, resOwn DFrac.discard r ra
  | [], [] => by iintro -; imodintro; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _ => by iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | x :: xs, y :: ys => by
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨H1, H2⟩
    imod resOwn_persist _ _ $$ H1 with H1
    imod resOwns_persist xs ys $$ H2 with H2
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

instance pairsOwn_discard_persistent sl es : Persistent (pairsOwn (GF := GF) DFrac.discard sl es) := by
  unfold pairsOwn; infer_instance
instance bktOwn_discard_persistent b e : Persistent (bktOwn (GF := GF) DFrac.discard b e) := by
  unfold bktOwn; infer_instance
instance dumpOwn_discard_persistent sl d : Persistent (dumpOwn (GF := GF) DFrac.discard sl d) := by
  unfold dumpOwn; infer_instance
instance resOwn_discard_persistent r ra : Persistent (resOwn (GF := GF) DFrac.discard r ra) := by
  unfold resOwn; infer_instance
instance resultsOwn_discard_persistent sl rs : Persistent (resultsOwn (GF := GF) DFrac.discard sl rs) := by
  unfold resultsOwn; infer_instance
instance outOwn_discard_persistent y out : Persistent (outOwn (GF := GF) DFrac.discard y out) := by
  unfold outOwn; infer_instance

end persist

end bbolt_etcdapi
end EtcdGrove
end Perennial
