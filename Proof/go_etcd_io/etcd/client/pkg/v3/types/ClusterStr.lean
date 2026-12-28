/-
**The text of an initial cluster** (etcd's `--initial-cluster`): the entries `name=url`, joined by `,`, what
`types.NewURLsMap` parses (`client/pkg/types/urlsmap.go`). Pure. (real start-up, 2026-12-24)
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- An entry's text, `name=url`. -/
def types.entryStr (e : GoString × GoString) : GoString := e.1 ++ go!"=" ++ e.2

/-- **The cluster's text**: its entries `(name, url)`, joined by `,`. -/
def types.clusterStr (es : List (GoString × GoString)) : GoString :=
  (go!"," : GoString).intercalate (es.map types.entryStr)

/-- The URLs of the entries named `n`, in order (a member with several URLs has an entry for each). -/
def types.urlsAt (es : List (GoString × GoString)) (n : GoString) : List GoString :=
  (es.filter (fun e => decide (e.1 = n))).map (·.2)

/-- An entry the text can carry: no `,` in it, no `=` in its name. -/
def types.entryOk (e : GoString × GoString) : Prop := W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ W8 44 ∉ e.2

/-- A string joined by `sep` is at most its pieces, each with one `sep`. -/
theorem types.intercalate_length_le (sep : GoString) :
    ∀ (l : List GoString), (sep.intercalate l).length ≤ (l.map (fun x => x.length + sep.length)).sum
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    have ih := types.intercalate_length_le sep (b :: l)
    rw [List.intercalate_cons_cons]
    simp only [List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem types.clusterStr_nil : types.clusterStr [] = [] := rfl

theorem types.clusterStr_single (e : GoString × GoString) : types.clusterStr [e] = types.entryStr e := by
  simp [types.clusterStr]

theorem types.clusterStr_cons (e f : GoString × GoString) (es : List (GoString × GoString)) :
    types.clusterStr (e :: f :: es) = types.entryStr e ++ W8 44 :: types.clusterStr (f :: es) := by
  simp only [types.clusterStr, List.map_cons, List.intercalate_cons_cons, List.append_assoc]
  rfl

theorem types.entryStr_ne_nil (e : GoString × GoString) : types.entryStr e ≠ [] := by
  simp [types.entryStr]

theorem types.clusterStr_ne_nil (e : GoString × GoString) (es : List (GoString × GoString)) :
    types.clusterStr (e :: es) ≠ [] := by
  cases es with
  | nil => rw [types.clusterStr_single]; exact types.entryStr_ne_nil e
  | cons f es => rw [types.clusterStr_cons]; simp

theorem types.entryStr_noComma (e : GoString × GoString) (h : types.entryOk e) : W8 44 ∉ types.entryStr e := by
  intro hc
  simp only [types.entryStr, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact h.1 hc
  · revert hc; decide
  · exact h.2.2 hc

/-- `strings.IndexAny(s, ",")` in the last entry's text: none. -/
theorem types.commaIndex_single (e : GoString × GoString) (h : types.entryOk e) :
    strings.indexAnyByte (types.entryStr e) go!"," = -1 := by
  apply strings.indexAnyByte_eq_neg
  intro j b hb hm
  have hh : b ∈ types.entryStr e := List.mem_of_getElem? hb
  change b ∈ [W8 44] at hm
  obtain rfl := List.mem_singleton.mp hm
  exact types.entryStr_noComma e h hh

/-- `strings.IndexAny(s, ",")` in a text of several entries: the first entry's end. -/
theorem types.commaIndex_cons (e : GoString × GoString) (h : types.entryOk e) (t : GoString) :
    strings.indexAnyByte (types.entryStr e ++ W8 44 :: t) go!"," = ((types.entryStr e).length : Int) := by
  change strings.indexAnyByte (types.entryStr e ++ W8 44 :: t) [W8 44] = _
  rw [strings.indexAnyByte_single]
  apply internal.bytealg.indexByte_eq_of
  · rw [List.getElem?_append_right (by omega), Nat.sub_self]
    rfl
  · intro j hj he
    rw [List.getElem?_append_left hj] at he
    exact types.entryStr_noComma e h (List.mem_of_getElem? he)

/-- `strings.Index(entry, "=")`: the name's end. -/
theorem types.eqIndex (e : GoString × GoString) (h : types.entryOk e) :
    internal.bytealg.index (types.entryStr e) go!"=" = (e.1.length : Int) := by
  change internal.bytealg.indexByte ((e.1 ++ [W8 61]) ++ e.2) (W8 61) = _
  rw [List.append_assoc]
  apply internal.bytealg.indexByte_eq_of
  · rw [List.getElem?_append_right (by omega), Nat.sub_self]
    rfl
  · intro j hj he
    rw [List.getElem?_append_left hj] at he
    exact h.2.1 (List.mem_of_getElem? he)

theorem types.urlsAt_append (es : List (GoString × GoString)) (e : GoString × GoString) (n : GoString) :
    types.urlsAt (es ++ [e]) n = if e.1 = n then types.urlsAt es n ++ [e.2] else types.urlsAt es n := by
  unfold types.urlsAt
  rw [List.filter_append, List.map_append]
  by_cases h : e.1 = n <;> simp [h]

/-- A name of no entry has no URL. -/
theorem types.urlsAt_none (es : List (GoString × GoString)) (n : GoString) (h : n ∉ es.map (·.1)) :
    types.urlsAt es n = [] := by
  unfold types.urlsAt
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hd
  exact h (by rw [← of_decide_eq_true hd]; exact List.mem_map_of_mem he)

theorem types.urlsAt_ne_nil (es : List (GoString × GoString)) (n : GoString) (h : n ∈ es.map (·.1)) :
    types.urlsAt es n ≠ [] := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  intro h0
  unfold types.urlsAt at h0
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h0
  exact h0 e he (by simp)

theorem types.urlsAt_mem (es : List (GoString × GoString)) (n u : GoString) (h : u ∈ types.urlsAt es n) :
    (n, u) ∈ es := by
  unfold types.urlsAt at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨he, hn⟩ := List.mem_filter.1 he
  rw [← of_decide_eq_true hn]; exact he

/-- **With distinct names, an entry's name has its one URL.** -/
theorem types.urlsAt_nodup : ∀ (es : List (GoString × GoString)), (es.map (·.1)).Nodup →
    ∀ e ∈ es, types.urlsAt es e.1 = [e.2]
  | [], _, e, he => by simp at he
  | f :: es, hnd, e, he => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcons : ∀ n, types.urlsAt (f :: es) n = if f.1 = n then f.2 :: types.urlsAt es n else types.urlsAt es n := by
      intro n; unfold types.urlsAt; by_cases h : f.1 = n <;> simp [h]
    rw [hcons]
    rcases List.mem_cons.1 he with rfl | he
    · simp only [↓reduceIte]
      rw [types.urlsAt_none es _ hnd.1]
    · have hne : f.1 ≠ e.1 := fun h => hnd.1 (by rw [h]; exact List.mem_map_of_mem he)
      simp only [hne, ↓reduceIte]
      exact types.urlsAt_nodup es hnd.2 e he

end EtcdGrove
end Perennial
