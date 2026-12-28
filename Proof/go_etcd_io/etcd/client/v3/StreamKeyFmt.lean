/-
**The stream key is what `fmt` prints**: `streamKeyOf` of a map's view is the text of Perennial's printed value
(`fmt.Tree`) of the map, its entries in the order of the keys. For `streamKeyFromCtx`'s proof. Lean-first
(2026-12-28; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.StreamKey
public import Perennial.Proof.fmt.ValueTree
public import Perennial.Golang.Theory.String

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open _root_.Perennial.fmt (Tree spaced)

/-- Lean's order on byte strings is Go's. -/
theorem goString_le_iff (a b : GoString) : a ≤ b ↔ go.GoStringLe a b := by
  have h : (fun x y : w8 => x < y) = fun x y => uint.Z x < uint.Z y := by
    funext x y
    simp only [uint.Z, BitVec.lt_def, eq_iff_iff]
    omega
  rw [go.goStringLe_iff_not_lt]
  show ¬ List.Lex (fun x y : w8 => x < y) b a ↔ _
  rw [h]; rfl

/-- The sorted keys of a map with a finite support: its support, in Go's order. -/
theorem mdSortedKeys_spec (f : GoString → Option (List GoString))
    (h : ∃ l : List GoString, ∀ k, (f k).isSome → k ∈ l) :
    ∃ ks, mdSortedKeys f = some ks ∧ (∀ k, k ∈ ks ↔ (f k).isSome) ∧ ks.Pairwise go.GoStringLt := by
  classical
  unfold mdSortedKeys
  rw [dite_eq_left_of_eq_true (eq_true h)]
  refine ⟨_, rfl, fun k => ?_, ?_⟩
  · rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_filter]
    exact ⟨fun hk => hk.2, fun hk => ⟨Classical.choose_spec h k hk, hk⟩⟩
  · have hs := List.pairwise_mergeSort (le := fun a b : GoString => decide (a ≤ b))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq, goString_le_iff] at h1 h2 ⊢
        exact go.goStringLe_trans h1 h2)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq, goString_le_iff]
        exact go.goStringLe_total a b)
      (((Classical.choose h).filter (fun k => (f k).isSome)).eraseDups)
    have hn : ((((Classical.choose h).filter (fun k => (f k).isSome)).eraseDups).mergeSort
        (fun a b => decide (a ≤ b))).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.2 List.nodup_eraseDups
    refine (hs.and hn).imp fun {a b} hab => ?_
    have h1 := hab.1
    simp only [decide_eq_true_eq, goString_le_iff] at h1
    exact h1.resolve_left hab.2

theorem spaced_eq_intercalate : ∀ xs : List GoString, spaced xs = [W8 32].intercalate xs
  | [] => by simp [spaced]
  | [x] => by simp [spaced]
  | x :: y :: xs => by
      rw [spaced, spaced_eq_intercalate (y :: xs), List.intercalate_cons_cons]
      simp

/-- `streamKeyOf` of a map's view is the printed map's text. -/
theorem streamKeyOf_text (f : GoString → Option (List GoString)) (ks : List GoString)
    (h : mdSortedKeys f = some ks) :
    (Tree.map (ks.map fun k => (Tree.str k, Tree.slice (((f k).getD []).map .str)))).textV true =
      streamKeyOf (some f) := by
  have hs : ∀ xs : List GoString, Tree.texts true (xs.map .str) = xs := by
    intro xs
    rw [_root_.Perennial.fmt.Tree.texts_eq, List.map_map]
    have : (Tree.textV true ∘ Tree.str) = id := by funext x; simp [Tree.textV]
    rw [this, List.map_id]
  have he : Tree.entryTexts true
      (ks.map fun k => (Tree.str k, Tree.slice (((f k).getD []).map .str))) = ks.map (fmtMdEntry f) := by
    rw [_root_.Perennial.fmt.Tree.entryTexts_eq, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, Tree.textV, hs, fmtMdEntry, fmtStrSlice, spaced_eq_intercalate]
    simp
  simp only [streamKeyOf, h, Tree.textV, he, spaced_eq_intercalate]
  simp

end EtcdGrove
end Perennial
