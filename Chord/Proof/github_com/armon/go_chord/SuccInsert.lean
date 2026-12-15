/- Lean-first (no Rocq counterpart).

**Writing the ordered successor list** (`succList`, `Api.lean`): its zip form `succZ` (the list is
the pointers of `zs`, a list of pointer–id pairs sorted from the vnode's id, then nils), and what
`insertSuccessor` and `removeSuccessor` (and `dropFirstSuccessor`, `SkipSuccessor`, which remove the
first entry) do to it: an insertion at the first position whose entry is nil or strictly after the
new id (`succZ_insert`), a removal (`succZ_eraseIdx`); and the lists Go's `copy` and stores give
(`goShiftRight_eq`, `goRemoveAt_eq`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

/-! ## Pure -/

/-- Inserting `x` into a pairwise-sorted list, after every element before it and before the one it
precedes, keeps it sorted (`R` transitive). -/
theorem pairwise_insertAt {α : Type} {R : α → α → Prop} (tr : ∀ {a b c}, R a b → R b c → R a c)
    (l : List α) (i : Nat) (x : α) (hl : l.Pairwise R) (hb : ∀ y ∈ l.take i, R y x)
    (ha : ∀ y, l[i]? = some y → R x y) : (l.take i ++ x :: l.drop i).Pairwise R := by
  have hl' : (l.take i ++ l.drop i).Pairwise R := by rw [List.take_append_drop]; exact hl
  rw [List.pairwise_append] at hl'
  obtain ⟨h1, h2, h3⟩ := hl'
  have hx : ∀ y ∈ l.drop i, R x y := by
    intro y hy
    cases hd : l.drop i with
    | nil => rw [hd] at hy; simp at hy
    | cons z zs =>
      have hz : l[i]? = some z := by
        rw [← List.head?_drop, hd]; rfl
      rw [hd] at hy h2
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha _ hz
      · exact tr (ha _ hz) ((List.pairwise_cons.1 h2).1 y hy)
  rw [List.pairwise_append]
  refine ⟨h1, List.pairwise_cons.2 ⟨hx, h2⟩, ?_⟩
  intro a ha' b hb'
  rcases List.mem_cons.1 hb' with rfl | hb'
  · exact hb a ha'
  · exact h3 a ha' b hb'

/-- An id that is neither an entry's nor strictly between the vnode and that entry comes after it. -/
theorem ringBefore_of_not_between {h e s : List w8} (hne : e ≠ s) (hsh : s ≠ h)
    (hb : ¬ ringBetween h e s) : ringBefore h e s := by
  rcases ringBefore_total h e s hne with H | H
  · exact H
  · exact absurd (H.2.resolve_left hsh) hb

/-- An id strictly between the vnode and an entry comes before the entry. -/
theorem ringBefore_of_between {h e s : List w8} (hne : s ≠ e) (hb : ringBetween h e s) :
    ringBefore h s e := ⟨hne, Or.inr hb⟩

theorem eraseIdx_map' {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [ih]

/-- Non-nils then nils, the non-nils `A`: storing `s` at the first nil is inserting it there. -/
theorem set_eq_insert_null (A : List Loc) (m : Nat) (s : Loc) (hm : 0 < m) :
    (A ++ List.replicate m null).set A.length s =
      ((A ++ List.replicate m null).take A.length ++ s ::
        (A ++ List.replicate m null).drop A.length).take (A ++ List.replicate m null).length := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [List.replicate_succ, List.set_append_right, List.take_append, List.length_append,
    List.length_cons, List.length_replicate, Nat.le_refl, List.take_of_length_le, List.drop_append,
    Nat.sub_self, List.drop_zero, List.take_zero, List.append_nil, List.drop_length,
    List.nil_append, List.set_cons_zero]
  rw [List.take_of_length_le (by omega)]
  have : (A.length + (m + 1) - A.length) = m + 1 := by omega
  rw [this, List.take_succ_cons, ← List.replicate_succ, List.take_replicate]
  simp

/-- Go's `copy(s[i+1:], s[i:len-1])` then `s[i] = x`, on 8 entries: `x` inserted at `i`, the last
entry dropped. -/
theorem goShiftRight_eq (vs : List Loc) (x : Loc) (i : Nat) (h : vs.length = 8) (hi : i < 8) :
    (List.take (i + 1) vs ++ (List.take (8 - (i + 1)) (subslice i 7 vs) ++
        List.drop (7 - i) (subslice (i + 1) 8 vs)) ++ List.drop 8 vs).set i x =
      (vs.take i ++ x :: vs.drop i).take 8 := by
  match vs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [subslice]

/-- Go's `copy(s[i:], s[i+1:])` then `s[len-1] = nil`, on 8 entries: the entry at `i` removed, a nil
appended. -/
theorem goRemoveAt_eq (vs : List Loc) (i : Nat) (h : vs.length = 8) (hi : i < 8) :
    (List.take i vs ++ (List.take (8 - i) (subslice (i + 1) 8 vs) ++
        List.drop (8 - (i + 1)) (subslice i 8 vs)) ++ List.drop 8 vs).set 7 null =
      vs.eraseIdx i ++ [null] := by
  match vs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [subslice]

/-- Inserting into the non-nils of a list of non-nils then nils, and keeping the length. -/
theorem insert_nonnull_eq (zs : List (Loc × List w8)) (L i : Nat) (x : Loc × List w8)
    (hn : zs.length ≤ L) (hi : i ≤ zs.length) :
    ((zs.map Prod.fst ++ List.replicate (L - zs.length) null).take i ++ x.1 ::
        (zs.map Prod.fst ++ List.replicate (L - zs.length) null).drop i).take L =
      ((zs.take i ++ x :: zs.drop i).take L).map Prod.fst ++
        List.replicate (L - ((zs.take i ++ x :: zs.drop i).take L).length) null := by
  have hil : i ≤ (zs.map Prod.fst).length := by simpa using hi
  rw [List.take_append_of_le_length hil, List.drop_append_of_le_length hil]
  have e1 : (zs.map Prod.fst).take i ++ x.1 :: ((zs.map Prod.fst).drop i ++
      List.replicate (L - zs.length) null) =
      (zs.take i ++ x :: zs.drop i).map Prod.fst ++ List.replicate (L - zs.length) null := by
    simp [List.map_take, List.map_drop]
  rw [e1, List.take_append, List.map_take]
  have hZ : (zs.take i ++ x :: zs.drop i).length = zs.length + 1 := by
    simp; omega
  congr 1
  rw [List.take_replicate, List.length_take, hZ]
  congr 1
  simp only [List.length_map, hZ]
  omega

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The successor list in zip form** (persistent): `succs` is the pointers of `zs` then nils, and
`zs` pairs each with its id, sorted from the vnode's id `myId`. -/
def succZ (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (myId : List w8)
    (zs : List (Loc × List w8)) : IProp GF :=
  iprop(vnodeId (lv.[localVnode, go!"Vnode"]) myId ∗
    ⌜zs.length ≤ succs.length ∧
      succs = zs.map Prod.fst ++ List.replicate (succs.length - zs.length) null ∧
      ringSorted myId (myId :: zs.map Prod.snd)⌝ ∗
    [∗list] z ∈ zs, vnodePtr ok z.1 ∗ vnodeId z.1 z.2)

instance succZ_persistent ok lv succs myId zs : Persistent (succZ (GF := GF) ok lv succs myId zs) := by
  unfold succZ; infer_instance

theorem succList_zip (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    succList (GF := GF) ok lv succs ⊢ ∃ myId zs, succZ ok lv succs myId zs := by
  unfold succList succZ
  iintro ⟨%myId, %ids, #Hme, %Hp, #Hl⟩
  obtain ⟨hk, hnull, hs⟩ := Hp
  have hT : (succs.take ids.length).length = ids.length := by simp; omega
  iexists myId, (succs.take ids.length).zip ids
  ihave #Hz := (BigSepL2.bigSepL2_alt (Φ := fun _ p id => iprop(vnodePtr (GF := GF) ok p ∗ vnodeId p id))).1 $$ Hl
  icases Hz with ⟨-, #Hz⟩
  iframe Hme
  isplitr
  · ipureintro
    have hfst : ((succs.take ids.length).zip ids).map Prod.fst = succs.take ids.length :=
      List.map_fst_zip (by omega)
    have hsnd : ((succs.take ids.length).zip ids).map Prod.snd = ids := List.map_snd_zip (by omega)
    refine ⟨by simp; omega, ?_, by rw [hsnd]; exact hs⟩
    rw [hfst]
    conv => lhs; rw [← List.take_append_drop ids.length succs]
    congr 1
    rw [List.eq_replicate_iff]
    exact ⟨by simp [Nat.min_eq_left hk], hnull⟩
  iexact Hz

theorem succList_of_zip (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (myId : List w8)
    (zs : List (Loc × List w8)) :
    succZ (GF := GF) ok lv succs myId zs ⊢ succList ok lv succs := by
  unfold succList succZ
  iintro ⟨#Hme, %Hp, #Hl⟩
  obtain ⟨hk, heq, hs⟩ := Hp
  iexists myId, zs.map Prod.snd
  iframe Hme
  have htake : succs.take (zs.map Prod.snd).length = zs.map Prod.fst := by
    rw [heq]; simp
  isplitr
  · ipureintro
    refine ⟨by simpa using hk, ?_, hs⟩
    intro p hp
    rw [heq] at hp
    simp only [List.length_map] at hp
    rw [List.drop_append_of_le_length (by simp)] at hp
    simp at hp
    rcases hp with hp | hp
    · exact absurd hp (by rw [List.drop_eq_nil_of_le (by simp)]; simp)
    · exact hp.2
  rw [htake]
  iapply (BigSepL2.bigSepL2_alt (Φ := fun _ p id => iprop(vnodePtr (GF := GF) ok p ∗ vnodeId p id))).2
  isplit
  · ipureintro; simp
  have hz : (zs.map Prod.fst).zip (zs.map Prod.snd) = zs := by
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  rw [hz]
  iexact Hl

/-- The pairs of a list whose pairs are pairs of `zs` or `x` are, as `zs`'s are, `ok` with ids. -/
theorem zsPtrs_of_mem (ok : VnodeV → Prop) (zs zs' : List (Loc × List w8)) (x : Loc × List w8)
    (h : ∀ z ∈ zs', z ∈ zs ∨ z = x) :
    ([∗list] z ∈ zs, vnodePtr (GF := GF) ok z.1 ∗ vnodeId z.1 z.2) ⊢
      (vnodePtr ok x.1 ∗ vnodeId x.1 x.2) -∗ [∗list] z ∈ zs', vnodePtr ok z.1 ∗ vnodeId z.1 z.2 := by
  iintro #Hl #Hx
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %z %hz
  rcases h z (List.mem_of_getElem? hz) with hm | rfl
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    iapply (BigSepL.bigSepL_lookup
      (Φ := fun _ z => iprop(vnodePtr (GF := GF) ok z.1 ∗ vnodeId z.1 z.2)) hi) $$ Hl
  · iexact Hx

/-- **Removing an entry** (the `i`-th of the non-nils) and appending a nil. -/
theorem succZ_eraseIdx (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (myId : List w8)
    (zs : List (Loc × List w8)) (i : Nat) (hi : i < zs.length) :
    succZ (GF := GF) ok lv succs myId zs ⊢
      succZ ok lv (succs.eraseIdx i ++ [null]) myId (zs.eraseIdx i) := by
  unfold succZ
  iintro ⟨#Hme, %Hp, #Hl⟩
  obtain ⟨hk, heq, hs⟩ := Hp
  iframe Hme
  isplitr
  · ipureintro
    have hil : i < succs.length := by omega
    have hlen : (succs.eraseIdx i ++ [null]).length = succs.length := by
      simp [List.length_eraseIdx, hil]; omega
    have hzl : (zs.eraseIdx i).length = zs.length - 1 := by simp [List.length_eraseIdx, hi]
    refine ⟨by rw [hlen, hzl]; omega, ?_, ?_⟩
    · rw [hlen, hzl]
      conv => lhs; rw [heq]
      rw [List.eraseIdx_append_of_lt_length (by simpa using hi), eraseIdx_map']
      rw [List.append_assoc]
      congr 1
      have : succs.length - (zs.length - 1) = (succs.length - zs.length) + 1 := by omega
      rw [this, List.replicate_succ']
    · refine hs.sublist (List.Sublist.cons_cons _ ?_)
      exact (List.eraseIdx_sublist zs i).map _
  iapply zsPtrs_of_mem ok zs (zs.eraseIdx i) (zs[i]'hi) (fun z hz => Or.inl (List.mem_of_mem_eraseIdx hz)) $$ Hl
  iapply (BigSepL.bigSepL_lookup
    (Φ := fun _ z => iprop(vnodePtr (GF := GF) ok z.1 ∗ vnodeId z.1 z.2))
    (List.getElem?_eq_getElem hi)) $$ Hl

/-- **Inserting** `s` (id `sid`, not the vnode's) at `i` among the non-nils, every entry before it
before `sid` and the one at `i` after it; the last entry falls off a full list. -/
theorem succZ_insert (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (myId : List w8)
    (zs : List (Loc × List w8)) (i : Nat) (s : Loc) (sid : List w8) (hi : i ≤ zs.length)
    (hsh : sid ≠ myId)
    (hbefore : ∀ j z, j < i → zs[j]? = some z → ringBefore myId z.2 sid)
    (hafter : ∀ z, zs[i]? = some z → ringBefore myId sid z.2) :
    succZ (GF := GF) ok lv succs myId zs ⊢ vnodePtr ok s -∗ vnodeId s sid -∗
      succZ ok lv ((succs.take i ++ s :: succs.drop i).take succs.length) myId
        ((zs.take i ++ (s, sid) :: zs.drop i).take succs.length) := by
  unfold succZ
  iintro ⟨#Hme, %Hp, #Hl⟩ #Hs #Hsid
  obtain ⟨hk, heq, hs⟩ := Hp
  iframe Hme
  have hL : ((succs.take i ++ s :: succs.drop i).take succs.length).length = succs.length := by
    simp; omega
  isplitr
  · ipureintro
    refine ⟨by rw [hL]; simp only [List.length_take]; exact Nat.min_le_left _ _, ?_, ?_⟩
    · rw [hL]
      have := insert_nonnull_eq zs succs.length i (s, sid) hk hi
      refine Eq.trans ?_ this
      rw [← heq]
    · have hmap : (zs.take i ++ (s, sid) :: zs.drop i).map Prod.snd =
          (zs.map Prod.snd).take i ++ sid :: (zs.map Prod.snd).drop i := by
        simp [List.map_take, List.map_drop]
      have hfull : ringSorted myId (myId :: (zs.take i ++ (s, sid) :: zs.drop i).map Prod.snd) := by
        rw [hmap]
        have := pairwise_insertAt (R := ringBefore myId) ringBefore_trans (myId :: zs.map Prod.snd)
          (i + 1) sid hs ?_ ?_
        · have e : (myId :: zs.map Prod.snd).take (i + 1) ++ sid :: (myId :: zs.map Prod.snd).drop (i + 1) =
              myId :: ((zs.map Prod.snd).take i ++ sid :: (zs.map Prod.snd).drop i) := by simp
          unfold ringSorted; rw [← e]; exact this
        · intro y hy
          rw [List.take_succ_cons] at hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨hsh.symm, Or.inl rfl⟩
          · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
            have hji : j < i := by
              have := (List.getElem?_eq_some_iff.1 hj).1; simp at this; omega
            rw [List.getElem?_take_of_lt hji, List.getElem?_map] at hj
            obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hj
            exact hbefore j z hji hz
        · intro y hy
          simp only [List.getElem?_cons_succ, List.getElem?_map] at hy
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
          exact hafter z hz
      refine hfull.sublist (List.Sublist.cons_cons _ ?_)
      rw [List.map_take]
      exact List.take_sublist _ _
  have hmem : ∀ z ∈ (zs.take i ++ (s, sid) :: zs.drop i).take succs.length, z ∈ zs ∨ z = (s, sid) := by
    intro z hz
    have hz' := List.mem_of_mem_take hz
    rcases List.mem_append.1 hz' with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_of_mem_drop h)
  iapply zsPtrs_of_mem ok zs _ (s, sid) hmem $$ Hl
  iframe Hs Hsid

/-- **Dropping the first entry**, non-nil, and appending a nil (`dropFirstSuccessor`,
`SkipSuccessor`). -/
theorem succList_dropFirst (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (x : Loc)
    (hx : succs.head? = some x) (hxn : x ≠ null) :
    succList (GF := GF) ok lv succs ⊢ succList ok lv (succs.drop 1 ++ [null]) := by
  iintro #H
  ihave ⟨%myId, %zs, #Hz⟩ := succList_zip ok lv succs $$ H
  ihave #Hz2 : succZ (GF := GF) ok lv succs myId zs $$ []
  · iexact Hz
  iunfold succZ at Hz
  icases Hz with ⟨-, %Hp, -⟩
  obtain ⟨-, heq, -⟩ := Hp
  have hz : 0 < zs.length := by
    cases zs with
    | nil =>
      exfalso; rw [heq] at hx
      simp only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero] at hx
      cases hl : succs.length with
      | zero => rw [hl] at hx; simp at hx
      | succ n => rw [hl] at hx; simp [List.replicate_succ] at hx; exact hxn hx.symm
    | cons _ _ => simp
  have e : succs.drop 1 = succs.eraseIdx 0 := by simp
  rw [e]
  iapply succList_of_zip
  iapply (succZ_eraseIdx ok lv succs myId zs 0 hz) $$ Hz2

end iris

end github_com.armon.go_chord

end Perennial
