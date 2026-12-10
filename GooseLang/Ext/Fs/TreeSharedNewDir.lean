/-
The shared mode of the tree: **a new directory's claim, right after its `mkdir`**, knows what a crash
keeping the `mkdir` leaves: every name absent (`osNames_newDir_fresh`), which `cur = ∅` and
`next = x + 1` alone do not say (they do not say the last entry writes every name). For
`os.Mkdir.specS`'s `mkNew` (`Spec/os/Mkdir.lean`): a lender of the `mkdir` step re-establishes its crash
facts in the step's close, where the shared invariant cannot be opened (snap-lend hTM, ledger
2026-12-09). A new module, so that nothing rebuilds. Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedCoh

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section pure
variable [GooseExts]

/-- A filtered range's last element is its largest. -/
theorem getLast_filter_range_of_max {L : Nat} {p : Nat → Bool} {x : Nat} (hxL : x < L)
    (hpx : p x = true) (hmax : ∀ y, y < L → p y = true → y ≤ x) :
    ((List.range L).filter p).getLast? = some x := by
  have hxm : x ∈ (List.range L).filter p := List.mem_filter.2 ⟨List.mem_range.2 hxL, hpx⟩
  cases hl : ((List.range L).filter p).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl
    rw [hl] at hxm; cases hxm
  | some w =>
    have hw := List.mem_filter.1 (List.mem_of_getLast? hl)
    have h1 := hmax w (List.mem_range.1 hw.1) hw.2
    have h2 := le_getLast_filter_range_coh hl x hxm
    have hwx : w = x := by omega
    rw [hwx]

/-- **A new directory's names, after a crash keeping its `mkdir`**: the claim on the names `N` of the
directory `J` that the entry `x` made, with nothing logged on them after it (`next = x + 1`), has
each of them absent after any crash keeping `x`. -/
theorem namesOf_newDir_valAfter_at (V : Hist) (j : Ino) (b : GoString) (J : Ino) (s0 x : Nat)
    (N : NameSet) (hst : Starts V.2) (hx : V.2[x]? = some ⟨.mkdir j b J, s0⟩)
    (hn : (namesOf V J N).next = x + 1) (K : Nat → Prop) (hK : K x) (b' : GoString)
    (hb' : N.Mem b') : (namesOf V J N).valAfter J K b' = none := by
  classical
  have hxL : x < V.2.length := (List.getElem?_eq_some_iff.1 hx).1
  have hcoh := (namesOf_histCoh V hst J N).1
  have h1 : ∃ e : LogEntry, V.2[x]? = some e ∧ ∃ c, N.Mem c ∧ e.op.Writes J c :=
    ⟨_, hx, b', hb', .inr ⟨j, b, rfl⟩⟩
  have h2 : K x ∧ ((V.2[x]?).getD ⟨.create 0 [] 0, 0⟩).op.Writes J b' := by
    rw [hx]; exact ⟨hK, .inr ⟨j, b, rfl⟩⟩
  unfold NamesH.valAfter
  rw [namesOf_ents, List.filter_map, List.filter_filter, List.getLast?_map,
    getLast_filter_range_of_max hxL ?_ ?_]
  · show restrictN N (entsOf (prefTree V.1 V.2 (x + 1)) J) !! b' = none
    rw [prefTree_succ V.1 V.2 hx, restrictN_lookup _ _ _ hb', entsOf_lookup]
    simp [MetaOp.apply, Tree.entry, GMap.lookup_insert]
  · simp only [Function.comp_apply, Function.comp, Bool.and_eq_true, decide_eq_true_eq]
    first | exact ⟨h1, h2⟩ | exact ⟨h2, h1⟩
  · intro y hyL hy
    simp only [Function.comp_apply, Function.comp, Bool.and_eq_true, decide_eq_true_eq] at hy
    have hPy : ∃ e : LogEntry, V.2[y]? = some e ∧ ∃ c, N.Mem c ∧ e.op.Writes J c := by
      first | exact hy.1 | exact hy.2
    have hmem : (y, (V.2[y]?).getD ⟨.create 0 [] 0, 0⟩,
        restrictN N (entsOf (prefTree V.1 V.2 (y + 1)) J)) ∈ (namesOf V J N).ents := by
      rw [namesOf_ents]
      exact List.mem_map.2 ⟨y, List.mem_filter.2 ⟨List.mem_range.2 hyL, by simpa using hPy⟩, rfl⟩
    have hlt : y < (namesOf V J N).next := hcoh _ hmem
    omega

end pure

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- **A new directory's claim knows its crash value**: the whole claim on the names of `J`, made by
the `mkdir` logged at `x` (`cur = ∅`, `next = x + 1`, as `wp_osMkdirS` gives it), has every name absent
after a crash keeping `x`. -/
theorem osNames_newDir_fresh (R : Roots) (j : Ino) (b : GoString) (J : Ino) (s0 x : Nat)
    {Em : CoPset} (hE : ↑osShN ⊆ Em) :
    ⊢ osSharedInv (L := L) R -∗ osLogEnt (L := L) x (⟨.mkdir j b J, s0⟩ : LogEntry) -∗
      (∃ hJ, osNames (L := L) J (.except []) (DFrac.own 1) hJ ∗ ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝) ={Em}=∗
      ∃ hJ, osNames (L := L) J (.except []) (DFrac.own 1) hJ ∗
        ⌜hJ.cur = ∅ ∧ hJ.next = x + 1 ∧ ∀ K : Nat → Prop, K x → ∀ b', hJ.valAfter J K b' = none⌝ := by
  unfold osSharedInv
  iintro #Hsi #He ⟨%hJ, H, %hJc⟩
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  icases osNames_auth L hcoh.2 _ _ _ _ $$ HAn H with %hh
  unfold osLogEnt
  icases gAuth_lookup _ _ _ _ _ _ $$ HAlog He with %hlg
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists Vs, Γn; iframe; ipureintro; exact hcoh
  imodintro
  iexists hJ
  iframe H
  ipureintro
  refine ⟨hJc.1, hJc.2, fun K hK b' => ?_⟩
  rw [logMap_lookup] at hlg
  subst hh
  exact namesOf_newDir_valAfter_at Vs j b J s0 x _ hcoh.2.starts hlg hJc.2 K hK b'
    (by simp [NameSet.Mem])

end iris

end Fs
end Perennial

end
