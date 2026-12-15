/- Lean-first (no Rocq counterpart).

**Laws of the ordered successor list** (`succList`, `vnodeId`, `ptrsSorted`; `Api.lean`): what the
readers of a vnode's successors need of `succList` (each entry nil or `ok`, the shape `succShape`),
the empty list a new vnode starts with, and the answer of `FindSuccessors` (its successors from a
key in `(vn, succ₀]` are sorted from the key: `succList_ptrsSorted`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

/-! ## Pure list facts -/

/-- Non-nils then nils: a window of the list, its nils dropped, is the same window of the non-nils. -/
theorem filter_window_nonnull (A B : List Loc) (hA : ∀ p ∈ A, p ≠ null) (hB : ∀ p ∈ B, p = null)
    (i n : Nat) :
    (((A ++ B).drop i).take n).filter (fun p => decide (p ≠ null)) = (A.drop i).take n := by
  rw [List.drop_append, List.take_append, List.filter_append]
  have h1 : ((A.drop i).take n).filter (fun p => decide (p ≠ null)) = (A.drop i).take n := by
    rw [List.filter_eq_self]
    intro p hp
    have := hA p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
    simpa using this
  have h2 : (((B.drop (i - A.length)).take (n - (A.drop i).length)).filter
      (fun p => decide (p ≠ null))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have := hB p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
    simp [this]
  rw [h1, h2, List.append_nil]

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- A vnode's id is unique: two `vnodeId` of one pointer agree. -/
theorem vnodeId_agree (p : Loc) (a b : List w8) :
    vnodeId (GF := GF) p a ∗ vnodeId p b ⊢ ⌜a = b⌝ := by
  unfold vnodeId
  iintro ⟨⟨%v1, #Hp1, #Hi1⟩, ⟨%v2, #Hp2, #Hi2⟩⟩
  icombine Hp1 Hp2 gives %Heq
  subst Heq
  iapply ownSlice_agree $$ Hi1 Hi2

/-- An `ok` vnode has an id. -/
theorem vnodePtr_vnodeId (ok : VnodeV → Prop) (p : Loc) :
    vnodePtr (GF := GF) ok p ⊢ ∃ id, vnodeId p id := by
  unfold vnodePtr vnodeId
  iintro ⟨%v, %id, %_, #Hp, #Hi, %_⟩
  iexists id, v
  isplitl
  · iexact Hp
  · iexact Hi

/-- A window of a two-list conjunction of persistent facts. -/
theorem bigSepL2_window {A B : Type} (Φ : A → B → IProp GF) [∀ a b, Persistent (Φ a b)]
    (l1 : List A) (l2 : List B) (i n : Nat) :
    ([∗list] x;y ∈ l1;l2, Φ x y) ⊢ [∗list] x;y ∈ (l1.drop i).take n;(l2.drop i).take n, Φ x y := by
  iintro #H
  ihave %hlen := BigSepL2.bigSepL2_length $$ H
  iapply (BigSepL2.bigSepL2_forall (Φ := fun _ x y => Φ x y) (fun _ _ _ => inferInstance)).2
  isplit
  · ipureintro; simp [hlen]
  · iintro %k %x %y %hx %hy
    have hx' : l1[i + k]? = some x := by
      simp only [List.getElem?_take, List.getElem?_drop] at hx
      split at hx
      · exact hx
      · cases hx
    have hy' : l2[i + k]? = some y := by
      simp only [List.getElem?_take, List.getElem?_drop] at hy
      split at hy
      · exact hy
      · cases hy
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ x y => Φ x y) hx' hy') $$ H

/-- `succList` opened: its own id, its non-nil prefix's ids and their facts. -/
theorem succList_open (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    succList (GF := GF) ok lv succs ⊢ ∃ (myId : List w8) (ids : List (List w8)),
      vnodeId (lv.[localVnode, go!"Vnode"]) myId ∗
      ⌜ids.length ≤ succs.length ∧ (∀ p ∈ succs.drop ids.length, p = null) ∧
        ringSorted myId (myId :: ids) ∧ ∀ p ∈ succs.take ids.length, p ≠ null⌝ ∗
      ([∗list] p ∈ succs.take ids.length, vnodePtr ok p) ∗
      [∗list] p;id ∈ succs.take ids.length;ids, vnodeId p id := by
  unfold succList
  iintro ⟨%myId, %ids, #Hme, %hp, #Hl⟩
  ihave ⟨#Ha, #Hb⟩ := (BigSepL2.bigSepL2_sep_sepL_left (Φ := fun _ p => vnodePtr (GF := GF) ok p)
    (Ψ := fun _ p id => vnodeId (GF := GF) p id)).1 $$ Hl
  ihave %hnn := vnodePtrs_nonnull ok _ $$ Ha
  iexists myId, ids
  iframe Hme
  isplitr
  · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2, hnn⟩
  isplitl
  · iexact Ha
  · iexact Hb

/-- Every successor is nil or `ok`. -/
theorem succList_opt (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    succList (GF := GF) ok lv succs ⊢ [∗list] p ∈ succs, optVnodePtr ok p := by
  iintro #H
  ihave ⟨%myId, %ids, -, %hp, #Ha, -⟩ := succList_open ok lv succs $$ H
  obtain ⟨_, hnull, _, _⟩ := hp
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hk
  unfold optVnodePtr
  by_cases hkK : k < ids.length
  · have h1 : (succs.take ids.length)[k]? = some x := by
      rw [List.getElem?_take]; simp [hkK, hk]
    iright
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => vnodePtr (GF := GF) ok p) h1) $$ Ha
  · ileft
    ipureintro
    apply hnull
    have : (succs.drop ids.length)[k - ids.length]? = some x := by
      rw [List.getElem?_drop]; rw [show ids.length + (k - ids.length) = k by omega]; exact hk
    exact List.mem_of_getElem? this

/-- The successors are non-nils then nils. -/
theorem succList_shape (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    succList (GF := GF) ok lv succs ⊢ ⌜succShape succs⌝ := by
  iintro #H
  ihave ⟨%myId, %ids, -, %hp, -, -⟩ := succList_open ok lv succs $$ H
  obtain ⟨_, hnull, _, hnn⟩ := hp
  ipureintro
  right
  exact ⟨succs.take ids.length, succs.drop ids.length, (List.take_append_drop _ _).symm, hnn, hnull⟩

/-- All nil: a vnode's successors before it joins a ring. -/
theorem succList_nulls (ok : VnodeV → Prop) (lv : Loc) (myId : List w8) (k : Nat) :
    vnodeId (GF := GF) (lv.[localVnode, go!"Vnode"]) myId ⊢ succList ok lv (List.replicate k null) := by
  iintro #H
  unfold succList
  iexists myId, []
  iframe H
  isplitr
  · ipureintro
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · intro p hp
      simp only [List.length_nil, List.drop_zero] at hp
      exact List.eq_of_mem_replicate hp
    · unfold ringSorted; simp
  · simp only [List.length_nil, List.take_zero]
    iapply BigSepL2.bigSepL2_nil.2
    itrivial

/-- **`FindSuccessors`' answer**: with the successor `p₀` at `i` (id `s₀`) not nil and the key `k`
in `(myId, s₀]` (`betweenRightIncl`), the successors from `i` on, and any prefix of them, are sorted
from `k` (`succs[:n]` at `i = 0`; `succs[i:]` and `succs[i:][:n]` past it). -/
theorem succList_ptrsSorted (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (myId s0 k : List w8)
    (p0 : Loc) (i n : Nat) (hd : succs[i]? = some p0) (hp0 : p0 ≠ null) (hk : ringBetweenRI myId s0 k) :
    succList (GF := GF) ok lv succs ∗ vnodeId (lv.[localVnode, go!"Vnode"]) myId ∗ vnodeId p0 s0 ⊢
      ptrsSorted k ((succs.drop i).take n) := by
  iintro ⟨#H, #Hme, #H0⟩
  ihave ⟨%myId', %ids, #Hme', %hp, -, #Hb⟩ := succList_open ok lv succs $$ H
  obtain ⟨hlen, hnull, hsort, hnn⟩ := hp
  ihave %hme := vnodeId_agree _ _ _ $$ [Hme Hme']
  · isplitl; iexact Hme; iexact Hme'
  subst hme
  have hiK : i < ids.length := by
    rcases Nat.lt_or_ge i ids.length with h | hge
    · exact h
    exfalso
    have : p0 ∈ succs.drop ids.length := by
      have h' : (succs.drop ids.length)[i - ids.length]? = some p0 := by
        rw [List.getElem?_drop, show ids.length + (i - ids.length) = i by omega]; exact hd
      exact List.mem_of_getElem? h'
    exact hp0 (hnull p0 this)
  have h1 : (succs.take ids.length)[i]? = some p0 := by
    rw [List.getElem?_take]; simp [hiK, hd]
  have h2 : ids[i]? = some ids[i] := List.getElem?_eq_getElem hiK
  ihave #Hi := (BigSepL2.bigSepL2_lookup (Φ := fun _ p id => vnodeId (GF := GF) p id) h1 h2) $$ Hb
  ihave %hs0 := vnodeId_agree _ _ _ $$ [Hi H0]
  · isplitl; iexact Hi; iexact H0
  unfold ptrsSorted
  iexists (ids.drop i).take n
  isplitr
  · ipureintro
    have hdrop : ids.drop i = s0 :: ids.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hiK, hs0]
    have hsub : ringSorted myId (myId :: s0 :: ids.drop (i + 1)) := by
      rw [← hdrop]
      exact hsort.sublist (List.Sublist.cons_cons _ (List.drop_sublist _ _))
    have := ringSorted_rebase hsub hk
    rw [hdrop]
    exact ringSorted_take this n
  · have hsplit : succs = succs.take ids.length ++ succs.drop ids.length :=
      (List.take_append_drop _ _).symm
    have hf : ((succs.drop i).take n).filter (fun p => decide (p ≠ null)) =
        ((succs.take ids.length).drop i).take n := by
      conv => lhs; rw [hsplit]
      exact filter_window_nonnull _ _ hnn hnull i n
    rw [hf]
    iapply (bigSepL2_window (fun p id => vnodeId (GF := GF) p id) _ _ i n) $$ Hb

/-- A sorted answer stays sorted after trailing nils are trimmed (any prefix). -/
theorem ptrsSorted_take (h : List w8) (ps : List Loc) (n : Nat) :
    ptrsSorted (GF := GF) h ps ⊢ ptrsSorted h (ps.take n) := by
  unfold ptrsSorted
  iintro ⟨%ids, %hs, #Hl⟩
  have hpre : (ps.take n).filter (fun p => decide (p ≠ null)) <+:
      ps.filter (fun p => decide (p ≠ null)) := (List.take_prefix n ps).filter _
  obtain ⟨m, hm⟩ : ∃ m, (ps.take n).filter (fun p => decide (p ≠ null)) =
      (ps.filter (fun p => decide (p ≠ null))).take m :=
    ⟨_, List.prefix_iff_eq_take.1 hpre⟩
  iexists ids.take m
  isplitr
  · ipureintro; exact ringSorted_take hs m
  · rw [hm]
    have hw := bigSepL2_window (GF := GF) (fun p id => vnodeId (GF := GF) p id)
      (ps.filter (fun p => decide (p ≠ null))) ids 0 m
    simp only [List.drop_zero] at hw
    iapply hw $$ Hl

end laws

end github_com.armon.go_chord

end Perennial
