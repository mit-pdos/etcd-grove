/-
**The naming workload's checks on its model** (#102 item 7, 2026-12-22), pure: the updates the watch channel
reports, matched one by one against those sent (`namingHistory`), are the service's history (`NmRun`: an order the
updates can take effect in, each after every update that had returned before it was sent), and a set of endpoints
read at a point of that history is found in what `namingHistory` returns (`namingFind`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris client go_etcd_io.etcd.server.v3.etcdserver naming
open etcd_dist

variable [GooseExts]

/-- The first of an update's changes. -/
def NmId.first : NmId → EpUp
  | .add i => nmAddUp (.a i)
  | .repl i => nmDelUp (.a i)
  | .del i => nmDelUp (.b i)
  | .last => nmAddUp .last

theorem NmId.ups_first (d : NmId) : ∃ l, d.ups = d.first :: l := by
  cases d <;> simp [NmId.ups, NmId.dels, NmId.adds, NmId.first]

theorem NmId.first_inj {d e : NmId} (h : d.first = e.first) : d = e := by
  cases d <;> cases e <;> simp only [NmId.first, nmAddUp, nmDelUp, EpUp.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, and_true, reduceCtorEq] at h
  all_goals first
    | (exact h.elim)
    | rfl
    | (have := nmKey_inj h.1; cases this <;> rfl)
    | (have := nmKey_inj h; cases this <;> rfl)

/-- **The updates sent, `ops` (whether each returned without an error), and the order `is` some took effect in**:
each once, one of those sent, and after every update that had returned before it was sent. -/
structure NmRun (ops : List (NmId × Bool)) (is : List NmId) : Prop where
  seq : NmSeq is
  nodup : (ops.map Prod.fst).Nodup
  sent : ∀ d ∈ is, d ∈ ops.map Prod.fst
  order : ∀ n d, is[n]? = some d → ∀ (i j : Nat) (ok : Bool) (e : NmId), ops[i]? = some (d, ok) → j < i →
    ops[j]? = some (e, true) → e ∈ is.take n

theorem NmRun.take {ops : List (NmId × Bool)} {is : List NmId} (h : NmRun ops is) (k : Nat) : NmRun ops (is.take k) := by
  refine ⟨h.seq.take k, h.nodup, fun d hd => h.sent d (List.mem_of_mem_take hd), ?_⟩
  intro n d hd i j ok e h1 h2 h3
  have hn : n < k := by
    have := (List.getElem?_eq_some_iff.1 hd).1
    simp only [List.length_take] at this; omega
  rw [List.getElem?_take_of_lt hn] at hd
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact h.order n d hd i j ok e h1 h2 h3

/-- The updates left to match. -/
abbrev nmRest (is : List NmId) (n : Nat) : List EpUp := ((is.drop n).map NmId.ups).flatten

theorem nmRest_cons {is : List NmId} {n : Nat} {d : NmId} (h : is[n]? = some d) :
    nmRest is n = d.ups ++ nmRest is (n + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  unfold nmRest
  rw [List.drop_eq_getElem_cons hlt]
  simp only [List.map_cons, List.flatten_cons]

theorem nmRest_nil {is : List NmId} {n : Nat} : nmRest is n = [] ↔ is.length ≤ n := by
  constructor
  · intro h
    by_cases hn : n < is.length
    · rw [nmRest_cons (List.getElem?_eq_getElem hn)] at h
      obtain ⟨l, hl⟩ := (is[n]).ups_first
      rw [hl] at h; simp at h
    · omega
  · intro h; simp [nmRest, List.drop_eq_nil_of_le h]

/-- **The update matched is the next of the history.** -/
theorem nmRest_same {is : List NmId} {n : Nat} {d e : NmId} (h : is[n]? = some d) (hp : e.ups <+: nmRest is n) :
    e = d := by
  rw [nmRest_cons h] at hp
  obtain ⟨l1, h1⟩ := d.ups_first
  obtain ⟨l2, h2⟩ := e.ups_first
  obtain ⟨t, ht⟩ := hp
  rw [h1, h2] at ht
  simp only [List.cons_append, List.cons.injEq] at ht
  exact NmId.first_inj ht.1

/-- **An unused match exists**, the next update of the history. -/
theorem NmRun.next {ops : List (NmId × Bool)} {is : List NmId} (h : NmRun ops is) {n : Nat} {d : NmId}
    (hn : is[n]? = some d) : ∃ (i : Nat) (ok : Bool), ops[i]? = some (d, ok) ∧ d ∉ is.take n ∧ d.ups <+: nmRest is n := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (h.sent d (List.mem_of_getElem? hn))
  rw [List.getElem?_map] at hi
  cases ho : ops[i]? with
  | none => rw [ho] at hi; simp at hi
  | some p =>
    rw [ho] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    refine ⟨i, p.2, by rw [← hi]; exact ho, (h.seq n d hn).1, ?_⟩
    rw [nmRest_cons hn]
    exact List.prefix_append _ _

/-- The history's endpoints before each of the first `n` updates, and after them. -/
def nmHist (is : List NmId) (n : Nat) : List (List GoString) :=
  (List.range (n + 1)).map fun k => (nmLive (is.take k)).map NmAd.str

theorem nmHist_succ (is : List NmId) (n : Nat) :
    nmHist is (n + 1) = nmHist is n ++ [(nmLive (is.take (n + 1))).map NmAd.str] := by
  unfold nmHist
  rw [List.range_succ, List.map_append]
  rfl

theorem nmHist_getElem (is : List NmId) (n k : Nat) (h : k ≤ n) :
    (nmHist is n)[k]? = some ((nmLive (is.take k)).map NmAd.str) := by
  unfold nmHist
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem nmHist_length (is : List NmId) (n : Nat) : (nmHist is n).length = n + 1 := by simp [nmHist]

/-- **`namingFind`'s match**: the same endpoints, in any order (`addrs` without repetition). -/
def nmMatch (h addrs : List GoString) : Prop := h.length = addrs.length ∧ ∀ a ∈ h, a ∈ addrs

theorem nmMatch_of_mem {h addrs : List GoString} (h1 : h.Nodup) (h2 : addrs.Nodup) (he : ∀ a, a ∈ h ↔ a ∈ addrs) :
    nmMatch h addrs :=
  ⟨((List.perm_ext_iff_of_nodup h1 h2).2 he).length_eq, fun a ha => (he a).1 ha⟩

theorem nmStr_nodup {l : List NmAd} (h : l.Nodup) : (l.map NmAd.str).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact h.1 (NmAd.str_inj he ▸ hy)

/-! ## What the watch channel reported up to the last registration -/

/-- **A prefix of the history's updates that ends with the last registration** is the history up to it. -/
theorem nmLast_prefix : ∀ {is : List NmId}, is.Nodup → ∀ {g : List EpUp},
    g ++ [nmAddUp .last] <+: (is.map NmId.ups).flatten →
    ∃ q, is[q]? = some .last ∧ g ++ [nmAddUp .last] = ((is.take (q + 1)).map NmId.ups).flatten
  | [], _, g, h => by simp at h
  | d :: is, hn, g, h => by
    rw [List.nodup_cons] at hn
    have hmem : ∀ (e : NmId), nmAddUp .last ∈ e.ups → e = .last := by
      intro e he
      cases e <;> simp only [NmId.ups, NmId.dels, NmId.adds, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false, nmAddUp, nmDelUp, EpUp.mk.injEq, Bool.false_eq_true,
        false_and, false_or, true_and] at he
      · exact absurd (nmKey_inj he.1) (by simp)
      · exact absurd (nmKey_inj he.1) (by simp)
      · rfl
    simp only [List.map_cons, List.flatten_cons] at h
    by_cases hd : d = .last
    · subst hd
      refine ⟨0, rfl, ?_⟩
      have hg : g = [] := by
        cases g with
        | nil => rfl
        | cons u g =>
          exfalso
          simp only [NmId.ups, NmId.dels, NmId.adds, List.map_nil, List.map_cons, List.nil_append, List.cons_append] at h
          obtain ⟨t, ht⟩ := h
          simp only [List.cons_append, List.cons.injEq] at ht
          have hm : nmAddUp .last ∈ (is.map NmId.ups).flatten := by rw [← ht.2]; simp
          obtain ⟨l, hl, hl'⟩ := List.mem_flatten.1 hm
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
          exact hn.1 (hmem e hl' ▸ he)
      subst hg
      simp [NmId.ups, NmId.dels, NmId.adds]
    · have hnd : nmAddUp .last ∉ d.ups := fun hm => hd (hmem d hm)
      -- `d`'s updates come first
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append d.ups _) h with hp | hp
      · obtain ⟨t, ht⟩ := hp
        rcases List.eq_nil_or_concat t with rfl | ⟨t', u, rfl⟩
        · exfalso; apply hnd; rw [List.append_nil] at ht; rw [ht]; simp
        · rw [List.concat_eq_append, ← List.append_assoc] at ht
          obtain ⟨hg, hu⟩ := List.append_inj' ht rfl
          simp only [List.cons.injEq, and_true] at hu
          subst hu
          have h' : t' ++ [nmAddUp .last] <+: (is.map NmId.ups).flatten := by
            rw [← ht, List.append_assoc] at h
            exact (List.prefix_append_right_inj _).1 h
          obtain ⟨q, hq, he⟩ := nmLast_prefix hn.2 h'
          refine ⟨q + 1, by simpa using hq, ?_⟩
          rw [← hg, List.append_assoc, he]
          simp
      · exfalso; exact hnd (hp.subset (by simp))

/-- A point of the history without the last registration is before it. -/
theorem nmLast_before {is is' : List NmId} (hn : is.Nodup) {q : Nat} (hq : is[q]? = some .last) (hp : is' <+: is)
    (hl : NmId.last ∉ is') : is' = is.take is'.length ∧ is'.length ≤ q := by
  have he := List.prefix_iff_eq_take.1 hp
  refine ⟨he, ?_⟩
  by_cases h : q < is'.length
  · exfalso; apply hl
    rw [List.mem_iff_getElem?]
    exact ⟨q, by rw [he, List.getElem?_take_of_lt h, hq]⟩
  · omega

end etcd_dist_client
end EtcdGrove
end Perennial
