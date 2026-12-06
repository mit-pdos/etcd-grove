/-
Lean-first (no Rocq counterpart).

# txnwork: the pure lemmas of `closure`'s proof

- an operation keeps a store good (`mrunL_good`: sorted, of workload keys, as its input puts only
  workload keys, `WorkIn`) and moves its revision by at most one (`mrunL_rev`);
- a configuration's successors (`succAt`: a pending input takes effect) are reached from it
  (`reach_succAt`) and keep its bound (`succAt_bounded`); a list holding its configurations'
  successors is closed (`closed_of_succ`);
- `CloInv`, `closure`'s loop invariant on `out` and `work`, and its steps (`cloInv_init`,
  `cloInv_skip`, `cloInv_add`, `cloInv_congr`, `cloInv_done`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ResLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Steps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.anishathalye.porcupine.Theory
open Classical

section pure
variable [GooseExts]

/-! ## A good store stays good -/

theorem mem_setKeyL {es : List entry} {k : GoString} {r : VR} {e : entry} (h : e ∈ setKeyL es k r) :
    e.key' = k ∨ e ∈ es := by
  unfold setKeyL at h
  simp only [List.mem_append, List.mem_cons] at h
  rcases h with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl (by rw [h])
  · exact Or.inr (List.mem_of_mem_drop h)

theorem mem_putIgnL {es : List entry} {r : w64} {k v : GoString} {ign : w64} {e : entry}
    (h : e ∈ putIgnL es r k v ign) : e.key' = k ∨ e ∈ es := by
  unfold putIgnL putL at h
  split at h <;> exact mem_setKeyL h

/-- Every transaction operation of an input, at every level. -/
def allOps (x : InM) : List TOp := x.thn ++ x.els ++ x.subs.flatMap nodeOps

theorem putKey_wks (x : InM) (hw : WorkIn x) (op : TOp) (hop : op ∈ allOps x)
    (hk : op.Kind' = W64 1) : op.Key' ∈ wksL := by
  apply hw.2.2
  unfold putKeys
  apply List.mem_append_right
  apply List.mem_map.2
  exact ⟨op, List.mem_filter.2 ⟨hop, by simp [hk]⟩, rfl⟩

/-- A transaction's operations are its input's. -/
def TxOps (x : InM) (t : TxM) : Prop := ∀ op ∈ t.thn ++ t.els, op ∈ allOps x

theorem txOps_top (x : InM) : TxOps x (topTxL x) := by
  intro op h; unfold allOps; exact List.mem_append_left _ h

theorem txOps_node (x : InM) (fr s : Int) : TxOps x (nodeTxL x fr s) := by
  intro op h
  unfold nodeTxL at h
  split at h
  · by_cases hl : s.toNat < x.subs.length
    · unfold allOps
      apply List.mem_append_right
      refine List.mem_flatMap.2 ⟨x.subs.getD s.toNat ⟨[], [], []⟩, ?_, h⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.getElem_mem _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at h
      simp at h
  · simp at h

/-- A run writes only workload keys. -/
theorem runTxL_keys (x : InM) (hw : WorkIn x) (pre : List entry) (r : w64) :
    ∀ (t : TxM), TxOps x t → ∀ (kvs : List entry), (∀ e ∈ kvs, e.key' ∈ wksL) →
      ∀ e ∈ (runTxL x pre kvs r t).1, e.key' ∈ wksL := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro ht kvs hk
  rw [runTxL_unfold]
  simp only
  apply foldl_inv (fun b : RunAcc => ∀ e ∈ b.1, e.key' ∈ wksL)
  · exact hk
  intro b op hmem hb
  have hop : op ∈ allOps x := ht op (by split at hmem <;> simp [hmem])
  unfold runStepL
  split
  · rename_i h1
    intro e he
    rcases mem_putIgnL he with h | h
    · rw [h]; exact putKey_wks x hw op hop h1
    · exact hb e h
  split
  · intro e he; exact hb e (List.mem_filter.1 he).1
  split
  · exact hb
  split
  · have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    exact IH _ hlt _ rfl (txOps_node x _ _) b.1 hb
  · exact hb

/-- **An operation keeps a store good.** -/
theorem mrunL_good (x : InM) (hw : WorkIn x) (st : GSt) (hg : GoodSt st) : GoodSt (mrunL x st).1 := by
  unfold mrunL
  split
  · exact hg
  split
  · rename_i h1
    split
    · exact hg
    · exact And.intro (keysSorted_putIgn _ _ _ _ _ hg.1).1 (fun e he => by
        rcases mem_putIgnL he with h | h
        · rw [h]
          exact hw.2.2 _ (by
            unfold putKeys; rw [if_pos h1]; exact List.mem_append_left _ (List.mem_singleton_self _))
        · exact hg.2 e h)
  split
  · (try simp only)
    split
    · exact And.intro (keysSorted_delRange _ _ _ hg.1).1 (fun e he => hg.2 e (List.mem_filter.1 he).1)
    · exact hg
  (try simp only)
  split
  · exact hg
  split
  · exact hg
  split
  · exact hg
  · exact And.intro (runTxL_inv x st.kvs (st.rev + W64 1) (topTxL x) st.kvs hg.1).1
      (runTxL_keys x hw st.kvs (st.rev + W64 1) (topTxL x) (txOps_top x) st.kvs hg.2)

/-- An operation moves the revision by at most one. -/
theorem mrunL_rev (x : InM) (st : GSt) :
    (mrunL x st).1.rev = st.rev ∨ (mrunL x st).1.rev = st.rev + W64 1 := by
  unfold mrunL
  split
  · exact Or.inl rfl
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  split
  · (try simp only)
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  (try simp only)
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem mstepL_rev_le (x : InM) (st : GSt) (h : uint.nat st.rev + 1 < 2 ^ 64) :
    uint.nat (mstepL x st).1.rev ≤ uint.nat st.rev + 1 := by
  show uint.nat (mrunL x st).1.rev ≤ _
  rcases mrunL_rev x st with e | e
  · rw [e]; omega
  · rw [e]; word

/-! ## Successors -/

theorem CfgEquiv.refl (c : MC) : CfgEquiv c c := ⟨rfl, List.Perm.refl _⟩

theorem CfgEquiv.trans {a b c : MC} (h1 : CfgEquiv a b) (h2 : CfgEquiv b c) : CfgEquiv a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Equivalent configurations reach each other. -/
theorem CfgEquiv.reach {a b : MC} (h : CfgEquiv a b) : linkv.PReach TS a b := by
  have hs := linkv.PSilent.perm (P := TS) a b.pend h.2.symm
  rw [h.1] at hs
  exact linkv.PReach.single hs

theorem perm_getElem_cons_removeAt {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.Perm (l[i] :: (l.take i ++ l.drop (i + 1))) := by
  have e2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons h
  have e3 : l.take i ++ l[i] :: l.drop (i + 1) = l := by
    rw [← e2]; exact List.take_append_drop i l
  have hm := @List.perm_middle _ l[i] (l.take i) (l.drop (i + 1))
  rw [e3] at hm
  exact hm

theorem pendAt_eq (g : GCfg) (i : Nat) (hi : i < g.pend.length) : pendAt g i = g.pend[i] := by
  unfold pendAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- `removeAt` of the `i`-th, against `erase`, up to order. -/
theorem removeAt_perm (g : GCfg) (i : Nat) (hi : i < g.pend.length) (l : List InM)
    (hl : g.pend.Perm l) (hm : pendAt g i ∈ l) :
    (removeAtL g.pend i).Perm (l.erase (pendAt g i)) := by
  have h1 := perm_getElem_cons_removeAt g.pend i hi
  rw [← pendAt_eq g i hi] at h1
  have h2 := List.perm_cons_erase hm
  exact List.Perm.cons_inv (h1.symm.trans (hl.trans h2))

theorem mem_removeAtL {es : List InM} {i : Nat} {p : InM} (h : p ∈ removeAtL es i) : p ∈ es := by
  rcases List.mem_append.1 h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop h

theorem length_removeAtL (es : List InM) (i : Nat) (h : i < es.length) :
    (removeAtL es i).length = es.length - 1 := by
  simp only [removeAtL, List.length_append, List.length_take, List.length_drop]
  omega

/-- A configuration's successor keeps its bound. -/
theorem succAt_bounded (n : Nat) (g : GCfg) (i : Nat) (hb : Bounded n g) (hn : n < 2 ^ 63)
    (hi : i < g.pend.length) : Bounded n (succAt g i) := by
  have hw : WorkIn (pendAt g i) := by
    rw [pendAt_eq g i hi]; exact hb.2.1 _ (List.getElem_mem hi)
  have hb3 := hb.2.2
  have hr := mstepL_rev_le (pendAt g i) g.st (by omega)
  have hl := length_removeAtL g.pend i hi
  refine ⟨mrunL_good _ hw _ hb.1, fun p hp => hb.2.1 p (mem_removeAtL hp), ?_⟩
  show uint.nat (mstepL (pendAt g i) g.st).1.rev + (removeAtL g.pend i).length ≤ n
  omega

/-- `succAt g i` is reached from `g`: its pending input takes effect. -/
theorem reach_succAt (g : GCfg) (i : Nat) (hi : i < g.pend.length) :
    linkv.PReach TS (absCfg g) (absCfg (succAt g i)) := by
  have hm : pendAt g i ∈ (absCfg g).pend := by
    show pendAt g i ∈ g.pend
    rw [pendAt_eq g i hi]; exact List.getElem_mem hi
  refine .step (.apply _ _ hm) (CfgEquiv.reach ⟨rfl, ?_⟩)
  exact (removeAt_perm g i hi _ (List.Perm.refl _) hm).symm

/-! ## `closure`: a closed list -/

/-- A list whose configurations' successors are in it is closed. -/
theorem closed_of_succ (out : List GCfg)
    (hs : ∀ g ∈ out, ∀ i < g.pend.length, succAt g i ∈ out) : GClosed out := by
  intro g hg c hr
  suffices H : ∀ a b, linkv.PReach TS a b → ∀ g ∈ out, CfgEquiv (absCfg g) a →
      ∃ g' ∈ out, CfgEquiv (absCfg g') b from H _ _ hr g hg (CfgEquiv.refl _)
  intro a b hr
  induction hr with
  | refl => exact fun g hg he => ⟨g, hg, he⟩
  | @step c₀ c₁ c₂ hs1 _ ih =>
    intro g hg he
    cases hs1 with
    | apply j hm =>
      have hm' : j ∈ g.pend := he.2.mem_iff.2 hm
      obtain ⟨m, hmi, hgi⟩ := List.getElem_of_mem hm'
      have hpi : pendAt g m = j := by rw [pendAt_eq g m hmi, hgi]
      refine ih (succAt g m) (hs g hg m hmi) ⟨?_, ?_⟩
      · show (mstepL (pendAt g m) g.st).1 = (TS.step j c₀.st).1
        rw [hpi, show g.st = c₀.st from he.1] <;> rfl
      · have := removeAt_perm g m hmi c₀.pend he.2 (by rw [hpi]; exact hm)
        rw [hpi] at this
        exact this
    | perm p hp =>
      exact ih g hg ⟨he.1, he.2.trans hp.symm⟩

theorem succsUpTo_succ (g : GCfg) (j : Nat) :
    succsUpTo g (j + 1) = succsUpTo g j ++ [succAt g j] := by
  simp [succsUpTo, List.range_succ]

theorem mem_succsUpTo (g h : GCfg) (j : Nat) :
    h ∈ succsUpTo g j ↔ ∃ i < j, succAt g i = h := by
  simp [succsUpTo]

/-- `closure`'s loop invariant, on `out` and `work` (see `closure.lean`). -/
def CloInv (gs : List GCfg) (n : Nat) (out work : List GCfg) : Prop :=
  (∀ g ∈ out ++ work, (∃ g₀ ∈ gs, linkv.PReach TS (absCfg g₀) (absCfg g)) ∧ Bounded n g) ∧
  (∀ g₀ ∈ gs, g₀ ∈ out ++ work) ∧
  (∀ g ∈ out, ∀ i < g.pend.length, succAt g i ∈ out ++ work)

theorem cloInv_init (gs : List GCfg) (n : Nat) (hb : ∀ g ∈ gs, Bounded n g) :
    CloInv gs n [] gs := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [List.nil_append] at hg
    exact ⟨⟨g, hg, .refl _⟩, hb g hg⟩
  · intro g hg; simpa using hg
  · intro g hg; cases hg

/-- A configuration already in `out`: dropped. -/
theorem cloInv_skip (gs : List GCfg) (n : Nat) (out work : List GCfg) (h : GCfg)
    (hI : CloInv gs n out (work ++ [h])) (hm : h ∈ out) : CloInv gs n out work := by
  obtain ⟨h1, h2, h3⟩ := hI
  have sub : ∀ g, g ∈ out ++ (work ++ [h]) → g ∈ out ++ work := by
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hg | hg | rfl
    · exact Or.inl hg
    · exact Or.inr hg
    · exact Or.inl hm
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    refine h1 g ?_
    simp only [List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hg | hg
    · exact Or.inl hg
    · exact Or.inr (Or.inl hg)
  · intro g₀ hg₀; exact sub _ (h2 g₀ hg₀)
  · intro g hg i hi; exact sub _ (h3 g hg i hi)

/-- A configuration not yet in `out`: added, and its successors pushed. -/
theorem cloInv_add (gs : List GCfg) (n : Nat) (hn : n < 2 ^ 63) (out work : List GCfg)
    (h : GCfg) (hI : CloInv gs n out (work ++ [h])) (hm : h ∉ out) :
    CloInv gs n (out ++ [h]) (work ++ succsUpTo h h.pend.length) := by
  obtain ⟨h1, h2, h3⟩ := hI
  have hh := h1 h (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg | hg
    · exact h1 g (by simp [hg])
    · exact hh
    · exact h1 g (by simp [hg])
    · obtain ⟨i, hi, rfl⟩ := (mem_succsUpTo h g _).1 hg
      obtain ⟨⟨g₀, hg₀, hr⟩, hb⟩ := hh
      exact ⟨⟨g₀, hg₀, hr.trans (reach_succAt h i hi)⟩, succAt_bounded n h i hb hn hi⟩
  · intro g₀ hg₀
    have := h2 g₀ hg₀
    simp only [List.mem_append, List.mem_singleton] at this ⊢
    rcases this with h' | h' | rfl
    · exact Or.inl (Or.inl h')
    · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr rfl)
  · intro g hg i hi
    simp only [List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hg | rfl
    · have := h3 g hg i hi
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h' | h' | rfl
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr ((mem_succsUpTo _ _ _).2 ⟨i, hi, rfl⟩))

/-- `closure`'s loop invariant is about `out`'s members only (`addConfig` inserts in order). -/
theorem cloInv_congr (gs : List GCfg) (n : Nat) (out out' work : List GCfg)
    (he : ∀ g, g ∈ out' ↔ g ∈ out) (hI : CloInv gs n out work) : CloInv gs n out' work := by
  obtain ⟨h1, h2, h3⟩ := hI
  have sub : ∀ g, g ∈ out ++ work ↔ g ∈ out' ++ work := by
    intro g; simp only [List.mem_append, he]
  refine ⟨fun g hg => h1 g ((sub g).2 hg), fun g₀ hg₀ => (sub g₀).1 (h2 g₀ hg₀),
    fun g hg i hi => (sub _).1 (h3 g ((he g).1 hg) i hi)⟩

/-- At the end of `closure`'s loop (`work` empty): `ClosureOk`, closed, bounded. -/
theorem cloInv_done (gs : List GCfg) (n : Nat) (out : List GCfg) (hI : CloInv gs n out []) :
    ClosureOk gs out ∧ GClosed out ∧ ∀ g ∈ out, Bounded n g := by
  obtain ⟨h1, h2, h3⟩ := hI
  simp only [List.append_nil] at h1 h2 h3
  have hc : GClosed out := closed_of_succ out h3
  exact ⟨⟨fun g hg => (h1 g hg).1, fun g₀ hg₀ c hr => hc g₀ (h2 g₀ hg₀) c hr⟩, hc,
    fun g hg => (h1 g hg).2⟩

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
