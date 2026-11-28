/-
Lean-first (no Rocq counterpart).
# k8s-dist K8: a successful list's items are bounded by the model (coordinator decision (2), K8-40)

`notes/k8s-dist-k8-scope.md`, "K8-39 task A", option (2). Every configuration the model with foreign
revisions (`pMF g0 decOp`) may reach keeps its stores (the current one and every past one) **within**
a key list `K` (`StoreIn`: no key twice, every key in `K`), provided the seeded store `g0` is and every
write of the history writes a key of `K` (`WriteIn`): creates and updates insert their key once
(`setItemL_in`), deletes remove one, foreign revisions keep the items (`CfgIn` preserved by `SSilent`,
`PStep`). So, in a history linearizable by that model, a successful list's answer is the model's
(`PStep.ok`: `mlistL` at a reachable configuration), whose items are those in scope of a store within
`K`: `Items' = encItemsL os` with `os.length ≤ K.length` (`lin_list_items`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SharedPend
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open k8s_etcd3
open github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)

section go
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- The keys of a store's items. -/
def keysL (its : List item) : List GoString := its.map (fun it : item => it.key')

theorem keysL_append (a b : List item) : keysL (a ++ b) = keysL a ++ keysL b := by simp [keysL]

/-- **A store within the keys `K`**: no key twice, every key in `K`. -/
def StoreIn (K : List GoString) (g : GSt) : Prop :=
  (keysL g.items).Nodup ∧ ∀ a ∈ keysL g.items, a ∈ K

/-- A store and its history within `K`. -/
def HStIn (K : List GoString) (h : HSt) : Prop := StoreIn K h.st ∧ ∀ g ∈ h.hist, StoreIn K g

/-- A write of a key of `K` (no constraint on other operations). -/
def WriteIn (K : List GoString) (x : Input) : Prop := isWriteL x = true → x.Key' ∈ K

/-- A configuration within `K`: its store and history, and its pending writes. -/
def CfgIn (K : List GoString) (c : GCfg) : Prop := HStIn K c.st ∧ ∀ x ∈ c.pend, WriteIn K x

/-! ## `setItemL` inserts its key once -/

/-- `setItem`'s loop state, with `L` the keys still to come: no key twice, none of `L` but `k`, done
iff `k` is in. -/
def SInv (k : GoString) (L : List GoString) (st : List item × Bool) : Prop :=
  (keysL st.1).Nodup ∧ (∀ a ∈ keysL st.1, a ∈ L → a = k) ∧ (st.2 = true ↔ k ∈ keysL st.1)

theorem SInv.addIt {k : GoString} {L : List GoString} {out : List item} {it : item}
    (hk : it.key' = k) (h : SInv k L (out, false)) : SInv k L (out ++ [it], true) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : k ∉ keysL out := fun hm => by simpa using h3.2 hm
  refine ⟨?_, ?_, ?_⟩
  · rw [keysL_append]; simp only [keysL, List.map_cons, List.map_nil] at h1 hn ⊢
    rw [List.nodup_append]; refine ⟨h1, by simp, ?_⟩
    intro a ha b hb; simp at hb; subst hb; rw [hk]; rintro rfl; exact hn ha
  · intro a ha hL; rw [keysL_append] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h2 a ha hL
    · simp [keysL] at ha; rw [ha, hk]
  · simp [keysL, hk]

theorem SInv.mono {k : GoString} {L L' : List GoString} {st : List item × Bool}
    (hL : ∀ a ∈ L', a ∈ L) (h : SInv k L st) : SInv k L' st :=
  ⟨h.1, fun a ha hl => h.2.1 a ha (hL a hl), h.2.2⟩

theorem SInv.addE {k : GoString} {L : List GoString} {out : List item} {d : Bool} {e : item}
    (h : SInv k (e.key' :: L) (out, d)) (hne : e.key' ≠ k) (hnL : e.key' ∉ L) :
    SInv k L (out ++ [e], d) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : e.key' ∉ keysL out := fun hm => hne (h2 _ hm (List.mem_cons_self ..))
  refine ⟨?_, ?_, ?_⟩
  · rw [keysL_append, List.nodup_append]
    refine ⟨h1, by simp [keysL], ?_⟩
    intro a ha b hb; simp [keysL] at hb; subst hb; rintro rfl; exact hn ha
  · intro a ha hL; rw [keysL_append] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h2 a ha (List.mem_cons_of_mem _ hL)
    · simp [keysL] at ha; subst ha; exact absurd hL hnL
  · rw [h3, keysL_append]; simp [keysL]; intro h; exact absurd h.symm hne

/-- One step of `setItem`'s loop keeps `SInv` (one key fewer to come) and adds only `k` or `e`'s key. -/
theorem setStepI_inv (it : item) (e : item) (L : List GoString) (st : List item × Bool)
    (hnL : e.key' ∉ L) (h : SInv it.key' (e.key' :: L) st) :
    SInv it.key' L (setStepI it st e) ∧
      ∀ a ∈ keysL (setStepI it st e).1, a = it.key' ∨ a ∈ keysL st.1 ∨ a = e.key' := by
  obtain ⟨out, d⟩ := st
  -- the insertion before `e`
  have h1 : ∃ st' : List item × Bool, (if (out, d).2 = false ∧ go.GoStringLt it.key' e.key' then
      ((out, d).1 ++ [it], true) else (out, d)) = st' ∧ SInv it.key' (e.key' :: L) st' ∧
      ∀ a ∈ keysL st'.1, a = it.key' ∨ a ∈ keysL out := by
    split
    · next hc =>
      simp only at hc
      refine ⟨_, rfl, SInv.addIt rfl (by rw [← hc.1]; exact h), ?_⟩
      intro a ha; rw [keysL_append] at ha
      rcases List.mem_append.1 ha with ha | ha
      · exact Or.inr ha
      · simp [keysL] at ha; exact Or.inl ha
    · exact ⟨_, rfl, h, fun a ha => Or.inr ha⟩
  obtain ⟨⟨o', d'⟩, he, hi, hsub⟩ := h1
  unfold setStepI
  simp only [he]
  split
  · next hk =>
    have hkL : it.key' ∉ L := hk ▸ hnL
    split
    · next hd =>
      refine ⟨(SInv.addIt rfl (by rw [← hd]; exact hi)).mono (fun a ha => List.mem_cons_of_mem _ ha), ?_⟩
      intro a ha; rw [keysL_append] at ha
      rcases List.mem_append.1 ha with ha | ha
      · rcases hsub a ha with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · simp [keysL] at ha; exact Or.inl ha
    · exact ⟨hi.mono (fun a ha => List.mem_cons_of_mem _ ha),
        fun a ha => (hsub a ha).imp id Or.inl⟩
  · next hk =>
    refine ⟨SInv.addE hi hk hnL, ?_⟩
    intro a ha; rw [keysL_append] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (hsub a ha).imp id Or.inl
    · simp [keysL] at ha; exact Or.inr (Or.inr ha)

theorem setFold_inv (it : item) : ∀ (l : List item) (st : List item × Bool),
    (keysL l).Nodup → SInv it.key' (keysL l) st →
    SInv it.key' [] (l.foldl (setStepI it) st) ∧
      ∀ a ∈ keysL (l.foldl (setStepI it) st).1, a = it.key' ∨ a ∈ keysL st.1 ∨ a ∈ keysL l
  | [], st, _, h => ⟨h.mono (by simp), fun a ha => Or.inr (Or.inl ha)⟩
  | e :: l, st, hl, h => by
    simp only [List.foldl_cons]
    have hl' : (e.key' :: keysL l).Nodup := by simpa [keysL] using hl
    obtain ⟨hs, hsub⟩ := setStepI_inv it e (keysL l) st (List.nodup_cons.1 hl').1 (by simpa [keysL] using h)
    obtain ⟨r, rsub⟩ := setFold_inv it l _ (List.nodup_cons.1 hl').2 hs
    refine ⟨r, fun a ha => ?_⟩
    rcases rsub a ha with h' | h' | h'
    · exact Or.inl h'
    · rcases hsub a h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · right; right; simp [keysL, h'']
    · right; right; simp only [keysL, List.map_cons, List.mem_cons] at h' ⊢; exact Or.inr h'

/-- **`setItem` keeps a store within `K`** when it sets a key of `K`. -/
theorem setItemL_in {K : List GoString} {its : List item} {it : item}
    (hn : (keysL its).Nodup) (hK : ∀ a ∈ keysL its, a ∈ K) (hk : it.key' ∈ K) :
    (keysL (setItemL its it)).Nodup ∧ ∀ a ∈ keysL (setItemL its it), a ∈ K := by
  have h0 : SInv it.key' (keysL its) ([], false) := ⟨by simp [keysL], by simp [keysL], by simp [keysL]⟩
  obtain ⟨⟨r1, -, r3⟩, rsub⟩ := setFold_inv it its _ hn h0
  have hsub : ∀ a ∈ keysL (its.foldl (setStepI it) ([], false)).1, a ∈ K := fun a ha => by
    rcases rsub a ha with h | h | h
    · exact h ▸ hk
    · simp [keysL] at h
    · exact hK a h
  unfold setItemL
  generalize its.foldl (setStepI it) ([], false) = r at r1 r3 hsub
  obtain ⟨o, d⟩ := r
  cases d
  · have hn' : it.key' ∉ keysL o := fun hm => by simpa using r3.2 hm
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [keysL_append]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨r1, by simp [keysL], ?_⟩
      intro a ha b hb; simp [keysL] at hb; subst hb; rintro rfl; exact hn' ha
    · intro a ha; rcases List.mem_append.1 ha with ha | ha
      · exact hsub a ha
      · simp [keysL] at ha; exact ha ▸ hk
  · exact ⟨r1, hsub⟩

theorem delItemL_in {K : List GoString} {its : List item} (k : GoString)
    (hn : (keysL its).Nodup) (hK : ∀ a ∈ keysL its, a ∈ K) :
    (keysL (delItemL its k)).Nodup ∧ ∀ a ∈ keysL (delItemL its k), a ∈ K := by
  have hs : (keysL (delItemL its k)).Sublist (keysL its) := List.Sublist.map _ List.filter_sublist
  exact ⟨hs.nodup hn, fun a ha => hK a (hs.subset ha)⟩

/-! ## The model's steps keep configurations within `K` -/

theorem mstepL_in {K : List GoString} {x : Input} {st : GSt} (hx : WriteIn K x) (hs : StoreIn K st) :
    StoreIn K (mstepL x st).1 := by
  have hw : x.Kind' = W64 0 ∨ x.Kind' = W64 1 ∨ x.Kind' = W64 2 → x.Key' ∈ K := fun h =>
    hx (by unfold isWriteL; rcases h with h | h | h <;> simp [h])
  unfold mstepL
  split
  · next h0 =>
    unfold mcreateL; split
    · exact hs
    · refine setItemL_in hs.1 hs.2 ?_; exact hw (Or.inl h0)
  split
  · unfold mdeleteL; simp only
    repeat' split
    all_goals first | exact hs | exact delItemL_in _ hs.1 hs.2
  split
  · next h2 =>
    unfold mupdateL; simp only
    repeat' split
    all_goals first | exact hs | (refine setItemL_in hs.1 hs.2 ?_; exact hw (Or.inr (Or.inr h2)))
  · exact hs

theorem kstepL_in {K : List GoString} {x : Input} {h : HSt} (hx : WriteIn K x) (hh : HStIn K h) :
    HStIn K (kstepL x h).1 := by
  unfold kstepL
  split
  · exact hh
  · have hs := mstepL_in hx hh.1
    unfold advanceL; split
    · exact ⟨hs, fun g hg => by
        rcases List.mem_append.1 hg with hg | hg
        · exact hh.2 g hg
        · simp at hg; exact hg ▸ hs⟩
    · exact ⟨hs, hh.2⟩

theorem SSilent_in {K : List GoString} {g0 : HSt} {c c' : GCfg} (h : SSilent g0 c c')
    (hc : CfgIn K c) : CfgIn K c' := by
  cases h with
  | pend _ hp =>
    cases hp with
    | apply i hi =>
      exact ⟨kstepL_in (hc.2 i hi) hc.1, fun x hx => hc.2 x (List.mem_of_mem_erase hx)⟩
    | perm p hp => exact ⟨hc.1, fun x hx => hc.2 x (hp.subset hx)⟩
  | foreign _ =>
    refine ⟨⟨hc.1.1, fun g hg => ?_⟩, hc.2⟩
    rcases List.mem_append.1 hg with hg | hg
    · exact hc.1.2 g hg
    · simp at hg; subst hg; exact hc.1.1

theorem SReach_in {K : List GoString} {g0 : HSt} {c c' : GCfg} (h : SReach g0 c c')
    (hc : CfgIn K c) : CfgIn K c' := by
  induction h with
  | refl => exact hc
  | step hs _ ih => exact ih (SSilent_in hs hc)

theorem PStep_in {K : List GoString} {g0 : HSt} {c c' : GCfg} {x : Input} {a : linkv.Ans Output}
    (h : linkv.PStep (kSpec g0) c x a c') (hx : WriteIn K x) (hc : CfgIn K c) : CfgIn K c' := by
  cases h with
  | ok => exact ⟨kstepL_in hx hc.1, hc.2⟩
  | errW => exact ⟨hc.1, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hc.2 y hy⟩
  | errR => exact hc
  | obs => exact hc

/-- The model's states whose configurations are all within `K`. -/
def SetIn (K : List GoString) (S : linkv.PSet HSt Input) : Prop := ∀ c, S c → CfgIn K c

/-- A history whose writes all write keys of `K`. -/
def OpsIn (K : List GoString) (h : List (Op github_com.anishathalye.porcupine.OpV)) : Prop :=
  ∀ op ∈ h, ∀ x a, decOp op.val = some (x, a) → WriteIn K x

theorem pMF_step_in {K : List GoString} {g0 : HSt} {S S' : linkv.PSet HSt Input}
    {v : github_com.anishathalye.porcupine.OpV}
    (hv : ∀ x a, decOp v = some (x, a) → WriteIn K x) (hS : SetIn K S)
    (h : (pMF g0 decOp).step S v = some S') : SetIn K S' := by
  simp only [pMF] at h
  rcases hd : decOp v with _ | ⟨x, a⟩ <;> rw [hd] at h
  · simp at h
  simp only [Option.bind_some, pSeqF] at h
  split at h
  · cases h
    rintro c ⟨c₀, c₁, c₂, h0, hr, -, hp, hr'⟩
    exact SReach_in hr' (PStep_in hp (hv x a hd) (SReach_in hr (hS c₀ h0)))
  · simp at h

/-- Along a run of a model that keeps `Inv` (on the operations meeting `Ok`), every operation is
taken from a state meeting `Inv`. -/
theorem run_inv {σ α : Type} (M : SeqModel σ α) (Inv : σ → Prop) (Ok : α → Prop)
    (hstep : ∀ s a s', Inv s → Ok a → M.step s a = some s' → Inv s') :
    ∀ (l : List α) (s : σ), Inv s → (∀ a ∈ l, Ok a) → (run M s l).isSome →
      ∀ a ∈ l, ∃ s', Inv s' ∧ (M.step s' a).isSome
  | [], _, _, _, _ => by simp
  | b :: l, s, hs, hok, hr => by
    intro a ha
    simp only [run] at hr
    rcases hb : M.step s b with _ | s' <;> rw [hb] at hr
    · simp at hr
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨s, hs, by simp [hb]⟩
    · exact run_inv M Inv Ok hstep l s' (hstep s b s' hs (hok b (List.mem_cons_self ..)) hb)
        (fun a ha => hok a (List.mem_cons_of_mem _ ha)) hr a ha

/-! ## A successful list's items -/

theorem histAtL_in {K : List GoString} {hs : List GSt} (h : ∀ g ∈ hs, StoreIn K g) (r : w64) :
    StoreIn K (histAtL hs r) := by
  unfold histAtL
  rcases hl : (hs.take (uint.nat r)).getLast? with _ | g
  · exact ⟨by simp [zSt, keysL], by simp [zSt, keysL]⟩
  · exact h g (List.mem_of_mem_take (List.mem_of_getLast? hl))

theorem loop_items_length {α O : Type} (sel : O → Bool) (limit : Nat) :
    ∀ (l : List (List α × O)) (s : ListModel.LState α O),
      (l.foldl (ListModel.lstep sel limit) s).items.length ≤ s.items.length + l.length
  | [], s => by simp
  | ko :: l, s => by
    simp only [List.foldl_cons, List.length_cons]
    have := loop_items_length sel limit l (ListModel.lstep sel limit s ko)
    have h1 : (ListModel.lstep sel limit s ko).items.length ≤ s.items.length + 1 := by
      unfold ListModel.lstep; dsimp only; split
      · simp
      · split <;> simp
    omega

/-- **A successful list of a store within `K`** answers the items of at most `K.length` objects. -/
theorem mlistL_items {K : List GoString} {x : Input} {h : HSt} (hh : HStIn K h)
    (he : (mlistL x h).Err' = W64 0) :
    ∃ os : List Obj, (mlistL x h).Items' = encItemsL os ∧ os.length ≤ K.length := by
  have hO : otherL.Err' ≠ W64 0 := by simp [otherL, errOutL]
  have hT : tooLargeL.Err' ≠ W64 0 := by simp [tooLargeL, errOutL]
  unfold mlistL at he ⊢
  split at he
  · exact absurd he hO
  next req _ =>
  split at he
  · exact absurd he hT
  split at he
  · exact absurd he hO
  next prepared _ =>
  simp only [*, ↓reduceIte]
  generalize hg : listStL x h req = g
  have hgin : StoreIn K g := by
    rw [← hg]; unfold listStL; split
    · exact histAtL_in hh.2 req
    · exact hh.1
  have hlen : (listLoopL x g.items).items.reverse.length ≤ K.length := by
    have h1 := loop_items_length (selOkL x) (limitN x) (scopeL x g.items) ⟨[], none, false, 0⟩
    have h2 : (scopeL x g.items).length ≤ g.items.length := by
      unfold scopeL; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have h3 : g.items.length ≤ K.length := by
      have := (List.subperm_of_subset hgin.1 hgin.2).length_le
      simpa [keysL] using this
    simp only [listLoopL, ListModel.loop, List.length_reverse] at h1 ⊢
    simp at h1; omega
  rw [hg] at he
  unfold listOutL at he ⊢
  simp only at he ⊢
  split at he <;> rename_i hm
  · split at he <;> rename_i hk
    · simp only [hm, hk, ↓reduceIte]; exact ⟨_, rfl, hlen⟩
    · exact absurd he hO
  · simp only [hm]; exact ⟨_, rfl, hlen⟩

/-- **(2) A successful list's items, by linearizability**: in a history the model with foreign
revisions linearizes, from a seeded store within `K` and with every write writing a key of `K`, the
decoded answer of a successful list is the items of at most `K.length` objects. -/
theorem lin_list_items {K : List GoString} {g0 : HSt} {h : List (Op github_com.anishathalye.porcupine.OpV)}
    (hg0 : HStIn K g0) (hops : OpsIn K h) (hlin : Linearizable (pMF g0 decOp) h)
    {op : Op github_com.anishathalye.porcupine.OpV} (hop : op ∈ h) {x : Input} {y : Output}
    (hd : decOp op.val = some (x, .ok y)) (hk : x.Kind' = W64 4) (he : y.Err' = W64 0) :
    ∃ os : List Obj, y.Items' = encItemsL os ∧ os.length ≤ K.length := by
  obtain ⟨π, -, hπ, hrun, -⟩ := hlin
  have hinit : SetIn K (pMF g0 decOp).init := fun c hc =>
    SReach_in hc ⟨hg0, fun _ hx => by cases hx⟩
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hop
  have hmem : op.val ∈ vals h π :=
    List.mem_filterMap.2 ⟨i, (hπ i).2 ⟨hi, id⟩, by simp [List.getElem?_eq_getElem hi, hget]⟩
  have hok : ∀ v ∈ vals h π, ∀ x a, decOp v = some (x, a) → WriteIn K x := fun v hv => by
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hv
    rcases hj' : h[j]? with _ | o <;> rw [hj'] at hj
    · simp at hj
    · simp at hj; subst hj; exact hops o (List.mem_of_getElem? hj')
  obtain ⟨S, hS, hsome⟩ := run_inv (pMF g0 decOp) (SetIn K)
    (fun v => ∀ x a, decOp v = some (x, a) → WriteIn K x)
    (fun _ v _ hs hv hst => pMF_step_in hv hs hst) _ _ hinit hok hrun _ hmem
  simp only [pMF, hd, Option.bind_some, pSeqF] at hsome
  split at hsome
  · next hex =>
    obtain ⟨_, c₀, c₁, c₂, h0, hr, -, hp, -⟩ := hex
    have hc₁ := SReach_in hr (hS c₀ h0)
    cases hp with
    | ok ho =>
      simp only [kstepL, hk, ↓reduceIte] at he ⊢
      exact mlistL_items hc₁.1 he
    | obs _ hobs _ => simp [hk] at hobs
  · simp at hsome

end go

end k8s_dist
end EtcdGrove
end Perennial
