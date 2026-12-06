/-
Lean-first (no Rocq counterpart).

# txnwork: the pure lemmas of `closure`'s proof

- an operation keeps a store good (`mrunL_good`: sorted, of workload keys, as its input puts only
  workload keys, `WorkIn`) and moves its revision by at most one (`mrunL_rev`);
- a configuration's successors (`succAt`: a pending input takes effect) are reached from it
  (`reach_succAt`) and keep its bound (`succAt_bounded`); a list holding its configurations'
  successors at a revision at most a bound holds every configuration reached at such a revision
  (`closedB_of_succ`: late effects never lower the revision, `reach_rev`);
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

/-! ## `closure`: every configuration reached up to the bound -/

/-- Late effects never lower the revision, and keep `rev + pending ≤ n` (so the revision never
wraps). -/
theorem reach_rev {a b : MC} (h : linkv.PReach TS a b) (n : Nat) (hn : n < 2 ^ 62) :
    uint.nat a.st.rev + a.pend.length ≤ n →
    uint.nat a.st.rev ≤ uint.nat b.st.rev ∧ uint.nat b.st.rev + b.pend.length ≤ n := by
  induction h with
  | refl => exact fun ha => ⟨Nat.le_refl _, ha⟩
  | @step c₀ c₁ c₂ hs _ ih =>
    intro ha
    have h1 : uint.nat c₀.st.rev ≤ uint.nat c₁.st.rev ∧
        uint.nat c₁.st.rev + c₁.pend.length ≤ n := by
      cases hs with
      | apply i hm =>
        have hl : (c₀.pend.erase i).length = c₀.pend.length - 1 := List.length_erase_of_mem hm
        have hp : 0 < c₀.pend.length := List.length_pos_of_mem hm
        show uint.nat c₀.st.rev ≤ uint.nat (mrunL i c₀.st).1.rev ∧
          uint.nat (mrunL i c₀.st).1.rev + (c₀.pend.erase i).length ≤ n
        rw [hl]
        rcases mrunL_rev i c₀.st with e | e
        · rw [e]; omega
        · rw [e]
          have : uint.nat (c₀.st.rev + W64 1) = uint.nat c₀.st.rev + 1 := by word
          omega
      | perm p hp =>
        show uint.nat c₀.st.rev ≤ uint.nat c₀.st.rev ∧ uint.nat c₀.st.rev + p.length ≤ n
        rw [hp.length_eq]; exact ⟨Nat.le_refl _, ha⟩
    obtain ⟨h2, h3⟩ := ih h1.2
    exact ⟨Nat.le_trans h1.1 h2, h3⟩

/-- A revision below `2 ^ 63` is the same signed. -/
theorem sint_rev (r : w64) (h : uint.nat r < 2 ^ 63) : sint.Z r = uint.nat r := by word

/-- Within a list whose configurations' successors at a revision at most `m` are in it, every
configuration reached at a revision at most `m` is in it (up to equivalence): the revisions on
the way are at most the last's. -/
theorem closedB_of_succ (out : List GCfg) (m : w64) (n : Nat) (hn : n < 2 ^ 62)
    (hb : ∀ g ∈ out, Bounded n g)
    (hs : ∀ g ∈ out, ∀ i < g.pend.length, RevLe m (absCfg (succAt g i)) → succAt g i ∈ out) :
    ∀ g ∈ out, ∀ c, linkv.PReach TS (absCfg g) c → RevLe m c →
      ∃ g' ∈ out, CfgEquiv (absCfg g') c := by
  intro g hg c hr hm
  suffices H : ∀ a b, linkv.PReach TS a b → RevLe m b → ∀ g ∈ out, CfgEquiv (absCfg g) a →
      ∃ g' ∈ out, CfgEquiv (absCfg g') b from H _ _ hr hm g hg (CfgEquiv.refl _)
  intro a b hr
  induction hr with
  | refl => exact fun _ g hg he => ⟨g, hg, he⟩
  | @step c₀ c₁ c₂ hs1 hr2 ih =>
    intro hm2 g hg he
    cases hs1 with
    | apply j hm =>
      have hm' : j ∈ g.pend := he.2.mem_iff.2 hm
      obtain ⟨k, hki, hgi⟩ := List.getElem_of_mem hm'
      have hpi : pendAt g k = j := by rw [pendAt_eq g k hki, hgi]
      have he1 : CfgEquiv (absCfg (succAt g k)) ⟨(TS.step j c₀.st).1, c₀.pend.erase j⟩ := by
        refine ⟨?_, ?_⟩
        · show (mstepL (pendAt g k) g.st).1 = (TS.step j c₀.st).1
          rw [hpi, show g.st = c₀.st from he.1] <;> rfl
        · have := removeAt_perm g k hki c₀.pend he.2 (by rw [hpi]; exact hm)
          rw [hpi] at this
          exact this
      have hbs : Bounded n (succAt g k) := succAt_bounded n g k (hb g hg) (by omega) hki
      have hr1 := reach_rev hr2 n hn (by rw [← he1.1, ← he1.2.length_eq]; exact hbs.2.2)
      have hlem : RevLe m (absCfg (succAt g k)) := by
        unfold RevLe at hm2 ⊢
        have e1 : (absCfg (succAt g k)).st.rev = (succAt g k).st.rev := rfl
        rw [e1, sint_rev _ (by have := hbs.2.2; omega)]
        rw [sint_rev _ (by omega)] at hm2
        have : (succAt g k).st.rev = (⟨(TS.step j c₀.st).1, c₀.pend.erase j⟩ : MC).st.rev :=
          congrArg GSt.rev he1.1
        rw [this]; omega
      exact ih hm2 (succAt g k) (hs g hg k hki hlem) he1
    | perm p hp =>
      exact ih hm2 g hg ⟨he.1, he.2.trans hp.symm⟩

theorem succsUpTo_succ (g : GCfg) (j : Nat) :
    succsUpTo g (j + 1) = succsUpTo g j ++ [succAt g j] := by
  simp [succsUpTo, List.range_succ]

theorem mem_succsUpTo (g h : GCfg) (j : Nat) :
    h ∈ succsUpTo g j ↔ ∃ i < j, succAt g i = h := by
  simp [succsUpTo]

/-- The successors `closure` pushes for `g`'s first `j` pending inputs: those at a revision at
most `m`. -/
def succsB (g : GCfg) (j : Nat) (m : w64) : List GCfg :=
  (succsUpTo g j).filter fun h => decide (RevLe m (absCfg h))

theorem succsB_zero (g : GCfg) (m : w64) : succsB g 0 m = [] := by
  simp [succsB, succsUpTo]

theorem succsB_succ (g : GCfg) (j : Nat) (m : w64) :
    succsB g (j + 1) m =
      succsB g j m ++ (if RevLe m (absCfg (succAt g j)) then [succAt g j] else []) := by
  unfold succsB
  rw [succsUpTo_succ, List.filter_append]
  congr 1
  by_cases h : RevLe m (absCfg (succAt g j)) <;> simp [h]

theorem mem_succsB (g h : GCfg) (j : Nat) (m : w64) :
    h ∈ succsB g j m ↔ ∃ i < j, succAt g i = h ∧ RevLe m (absCfg h) := by
  unfold succsB
  rw [List.mem_filter, mem_succsUpTo]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hd⟩; exact ⟨i, hi, rfl, of_decide_eq_true hd⟩
  · rintro ⟨i, hi, rfl, hd⟩; exact ⟨⟨i, hi, rfl⟩, decide_eq_true hd⟩

/-- `closure`'s loop invariant, on `out` and `work` (see `closure.lean`). -/
def CloInv (gs : List GCfg) (n : Nat) (m : w64) (out work : List GCfg) : Prop :=
  (∀ g ∈ out ++ work, (∃ g₀ ∈ gs, linkv.PReach TS (absCfg g₀) (absCfg g)) ∧ Bounded n g) ∧
  (∀ g₀ ∈ gs, g₀ ∈ out ++ work) ∧
  (∀ g ∈ out, ∀ i < g.pend.length, RevLe m (absCfg (succAt g i)) → succAt g i ∈ out ++ work)

theorem cloInv_init (gs : List GCfg) (n : Nat) (m : w64) (hb : ∀ g ∈ gs, Bounded n g) :
    CloInv gs n m [] gs := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [List.nil_append] at hg
    exact ⟨⟨g, hg, .refl _⟩, hb g hg⟩
  · intro g hg; simpa using hg
  · intro g hg; cases hg

/-- A configuration already in `out`: dropped. -/
theorem cloInv_skip (gs : List GCfg) (n : Nat) (m : w64) (out work : List GCfg) (h : GCfg)
    (hI : CloInv gs n m out (work ++ [h])) (hm : h ∈ out) : CloInv gs n m out work := by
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
  · intro g hg i hi hr; exact sub _ (h3 g hg i hi hr)

/-- A configuration not yet in `out`: added, and its successors at a revision at most `m`
pushed. -/
theorem cloInv_add (gs : List GCfg) (n : Nat) (m : w64) (hn : n < 2 ^ 63) (out work : List GCfg)
    (h : GCfg) (hI : CloInv gs n m out (work ++ [h])) (hm : h ∉ out) :
    CloInv gs n m (out ++ [h]) (work ++ succsB h h.pend.length m) := by
  obtain ⟨h1, h2, h3⟩ := hI
  have hh := h1 h (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg | hg
    · exact h1 g (by simp [hg])
    · exact hh
    · exact h1 g (by simp [hg])
    · obtain ⟨i, hi, rfl, -⟩ := (mem_succsB h g _ m).1 hg
      obtain ⟨⟨g₀, hg₀, hr⟩, hb⟩ := hh
      exact ⟨⟨g₀, hg₀, hr.trans (reach_succAt h i hi)⟩, succAt_bounded n h i hb hn hi⟩
  · intro g₀ hg₀
    have := h2 g₀ hg₀
    simp only [List.mem_append, List.mem_singleton] at this ⊢
    rcases this with h' | h' | rfl
    · exact Or.inl (Or.inl h')
    · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr rfl)
  · intro g hg i hi hr
    simp only [List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hg | rfl
    · have := h3 g hg i hi hr
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h' | h' | rfl
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr ((mem_succsB _ _ _ m).2 ⟨i, hi, rfl, hr⟩))

/-- `closure`'s loop invariant is about `out`'s members only (`addConfig` inserts in order). -/
theorem cloInv_congr (gs : List GCfg) (n : Nat) (m : w64) (out out' work : List GCfg)
    (he : ∀ g, g ∈ out' ↔ g ∈ out) (hI : CloInv gs n m out work) : CloInv gs n m out' work := by
  obtain ⟨h1, h2, h3⟩ := hI
  have sub : ∀ g, g ∈ out ++ work ↔ g ∈ out' ++ work := by
    intro g; simp only [List.mem_append, he]
  refine ⟨fun g hg => h1 g ((sub g).2 hg), fun g₀ hg₀ => (sub g₀).1 (h2 g₀ hg₀),
    fun g hg i hi hr => (sub _).1 (h3 g ((he g).1 hg) i hi hr)⟩

/-- At the end of `closure`'s loop (`work` empty): `ClosureOk`, bounded. -/
theorem cloInv_done (gs : List GCfg) (n : Nat) (m : w64) (hn : n < 2 ^ 62) (out : List GCfg)
    (hI : CloInv gs n m out []) : ClosureOk gs out m ∧ ∀ g ∈ out, Bounded n g := by
  obtain ⟨h1, h2, h3⟩ := hI
  simp only [List.append_nil] at h1 h2 h3
  have hb : ∀ g ∈ out, Bounded n g := fun g hg => (h1 g hg).2
  have hc := closedB_of_succ out m n hn hb h3
  exact ⟨⟨fun g hg => (h1 g hg).1, fun g₀ hg₀ c hr hm => hc g₀ (h2 g₀ hg₀) c hr hm⟩, hb⟩

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
