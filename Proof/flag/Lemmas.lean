/-
Lemmas of `flag`'s own proofs: reading a map that may be nil (`ownMapN`), and the pure facts of a set's two
maps when a flag is added or set. (Real start-up, 2026-12-24.)
-/
module

public import Proof.flag.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

namespace flag

section maps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

open _root_.Perennial.flag

/-- A two-value read of a `map[string]*Flag` that may be nil. -/
theorem wp_lookup2N (r : Loc) (m : GMap GoString Loc) (k : GoString) :
    {{ ownMapN (GF := GF) r m }}
      (App (App (Val (map.lookup2 go.string (go.GoType.PointerType Flag.ty))) (Val #r)) (Val #k))
    {{ RET (PairV #((m !! k).getD (zero_val Loc)) #(decide ((m !! k).isSome))); ownMapN r m }} := by
  iintro %Φ H HΦ
  unfold ownMapN
  icases H with (⟨%hr, %hm⟩ | H)
  · subst hr hm
    simp only [GMap.lookup_empty, Option.getD_none, Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_pures
    iapply HΦ $$ []
    ileft
    ipureintro; simp
  · iapply wp_map_lookup2 $$ H
    inext
    iintro H
    iapply HΦ
    iright
    iexact H

/-- A one-value read of a `map[string]*Flag` that may be nil. -/
theorem wp_lookup1N (r : Loc) (m : GMap GoString Loc) (k : GoString) :
    {{ ownMapN (GF := GF) r m }}
      (App (App (Val (map.lookup1 go.string (go.GoType.PointerType Flag.ty))) (Val #r)) (Val #k))
    {{ RET #((m !! k).getD (zero_val Loc)); ownMapN r m }} := by
  iintro %Φ H HΦ
  unfold ownMapN
  icases H with (⟨%hr, %hm⟩ | H)
  · subst hr hm
    simp only [GMap.lookup_empty, Option.getD_none, Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_pures
    iapply HΦ $$ []
    ileft
    ipureintro; simp
  · iapply wp_map_lookup1 $$ H
    inext
    iintro H
    iapply HΦ
    iright
    iexact H

/-- A points-to made read-only. -/
theorem typedPointsto_persist {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢ |==> typedPointsto l v DFrac.discard :=
  (typedPointsto_dfractional (GF := GF) l v).dfractional_persist dq

/-- Storing into a map that may have been made just now. -/
theorem ownMapN_not_nil (r : Loc) (m : GMap GoString Loc) (h : r ≠ map.nil) :
    ownMapN (GF := GF) r m ⊢ r ↦$ m := by
  unfold ownMapN
  iintro (⟨%hr, -⟩ | H)
  · exact absurd hr h
  · iexact H

theorem ownMapN_nil (m : GMap GoString Loc) : ownMapN (GF := GF) map.nil m ⊢ ⌜m = ∅⌝ := by
  unfold ownMapN
  iintro (⟨-, %h⟩ | H)
  · ipureintro; exact h
  · ihave %h := ownMap_not_nil _ _ _ $$ H
    exact absurd rfl h

end maps

section pure
variable [GooseExts]

open _root_.Perennial.flag

theorem wf_add {st : FlagSetSt} {fl : Flag} (h : st.wf) (h1 : nameOk fl.Name')
    (h2 : fl.Name' ∉ st.flags.map (·.Name')) : (st.add fl).wf where
  nodup := by
    simp only [FlagSetSt.add, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h.nodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e; subst e; exact h2 ha
  names := by
    intro g hg
    simp only [FlagSetSt.add, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h.names g hg
    · exact h1
  sets := by
    intro n hn
    simp only [FlagSetSt.add, List.map_append, List.mem_append]
    exact Or.inl (h.sets n hn)

theorem wf_setAll {st : FlagSetSt} (h : st.wf) (ns : List GoString)
    (hn : ∀ n ∈ ns, n ∈ st.flags.map (·.Name')) : (st.setAll ns).wf where
  nodup := h.nodup
  names := h.names
  sets := by
    intro n hm
    simp only [FlagSetSt.setAll, List.mem_append] at hm
    exact hm.elim (h.sets n) (hn n)

/-- The map `formal` after a flag is added. -/
theorem formal_add {fm : GMap GoString Loc} {st : FlagSetSt} (fl : Flag) (l : Loc)
    (h : ∀ n, (fm !! n).isSome ↔ n ∈ st.flags.map (·.Name')) (n : GoString) :
    ((<[fl.Name' := l]> fm) !! n).isSome ↔ n ∈ (st.add fl).flags.map (·.Name') := by
  simp only [FlagSetSt.add, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
  by_cases e : fl.Name' = n
  · subst e; simp [GMap.lookup_insert]
  · rw [GMap.lookup_insert_ne _ _ e, h]
    exact ⟨Or.inl, fun h' => h'.elim id (fun h' => absurd h'.symm e)⟩

/-- The map `actual` is not concerned by a flag just added. -/
theorem actual_add {fm am : GMap GoString Loc} {st : FlagSetSt} (hw : st.wf) (fl : Flag) (l : Loc)
    (h2 : fl.Name' ∉ st.flags.map (·.Name'))
    (h : ∀ n l, am !! n = some l ↔ fm !! n = some l ∧ n ∈ st.wasSet) (n : GoString) (l' : Loc) :
    am !! n = some l' ↔ (<[fl.Name' := l]> fm) !! n = some l' ∧ n ∈ (st.add fl).wasSet := by
  rw [h]
  by_cases e : fl.Name' = n
  · subst e
    exact ⟨fun h' => absurd (hw.sets _ h'.2) h2, fun h' => absurd (hw.sets _ h'.2) h2⟩
  · rw [GMap.lookup_insert_ne _ _ e]; rfl

/-- The map `actual` after a flag is set. -/
theorem actual_set {fm am : GMap GoString Loc} {st : FlagSetSt} (k : GoString) (l : Loc) (hk : fm !! k = some l)
    (h : ∀ n l, am !! n = some l ↔ fm !! n = some l ∧ n ∈ st.wasSet) (n : GoString) (l' : Loc) :
    (<[k := l]> am) !! n = some l' ↔ fm !! n = some l' ∧ n ∈ (st.setAll [k]).wasSet := by
  simp only [FlagSetSt.setAll, List.mem_append, List.mem_singleton]
  by_cases e : k = n
  · subst e; rw [GMap.lookup_insert, hk]; simp
  · rw [GMap.lookup_insert_ne _ _ e, h]
    simp [Ne.symm e]

/-- Two registered flags of the same name are the same flag. -/
theorem FlagSetSt.wf.unique {st : FlagSetSt} (h : st.wf) {a b : Flag} (ha : a ∈ st.flags) (hb : b ∈ st.flags)
    (e : a.Name' = b.Name') : a = b := by
  have hn := h.nodup
  generalize st.flags = l at *
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd (e ▸ List.mem_map_of_mem hb') hn.1
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd (e ▸ List.mem_map_of_mem ha') hn.1
      · exact ih ha' hb' hn.2

/-- `Lookup`'s answer for a registered flag. -/
theorem FlagSetSt.wf.find {st : FlagSetSt} (h : st.wf) {fl : Flag} (hf : fl ∈ st.flags) :
    st.flags.find? (fun g => decide (g.Name' = fl.Name')) = some fl := by
  cases hc : st.flags.find? (fun g => decide (g.Name' = fl.Name')) with
  | none => exact absurd (List.find?_eq_none.1 hc fl hf) (by simp)
  | some g =>
    have h1 := List.find?_some hc
    exact congrArg some (h.unique (List.mem_of_find?_eq_some hc) hf (of_decide_eq_true h1))

end pure

end flag

end EtcdGrove
end Perennial
