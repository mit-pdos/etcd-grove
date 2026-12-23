/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/newMigrationStep.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.newMigrationStep
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.simpleSchemaChange__upgradeAction
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.simpleSchemaChange__downgradeAction

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

attribute [-instance] pure_wp_slice_for_range

/-- **A range loop over a slice the loop only reads** (`for i, x := range s { body }`): `P i` holds
before the `i`-th iteration, and the body ends normally. (A copy of `Proof/go_etcd_io/raft/v3/DescribeConfChange.lean`'s.) -/
private theorem wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

theorem schema.newMigrationStep.wp_proof
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hUp : schema.simpleSchemaChange.upgradeAction.spec (GF := GF) (hG := hG))
    (hDown : schema.simpleSchemaChange.downgradeAction.spec (GF := GF) (hG := hG)) :
    schema.newMigrationStep.spec (GF := GF) (hG := hG) := by
  intro v isUpgrade changes
  wp_start as Hsc
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  unfold scSlice
  icases Hsc with ⟨%cs, #Hcs, #Hacts⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hcs
  wp_auto
  wp_apply (wp_slice_make2 (V := GoInterface) changes.len) as %asl ⟨Hasl, -⟩
  · ipureintro; exact Hlen.2
  (try wp_auto)
  wp_apply (wp_slice_for_range_ro (V := GoInterface) _ changes cs DFrac.discard _
    (fun n => iprop(∃ (acts : List GoInterface) (c : GoInterface) (ii : w64),
      asl ↦* acts ∗ ⌜acts.length = cs.length⌝ ∗
      -- the positions written so far: from the front when upgrading, else from the back
      □ (∀ (j : Nat) (a : GoInterface), ⌜acts[j]? = some a⌝ -∗
          ⌜if isUpgrade then j < n else cs.length ≤ j + n⌝ -∗ svAct a) ∗
      step_ptr ↦ ({ target' := (zero_val migrationStep).target', actions' := asl } : migrationStep) ∗
      change_ptr ↦ c ∗ i_ptr ↦ ii ∗ isUpgrade_ptr ↦ isUpgrade ∗ changes_ptr ↦ changes))) $$ [Hcs] [Hasl step change i isUpgrade changes]
  · iexact Hcs
  · iexists _, _, _; iframe
    isplitr
    · ipureintro; simp only [List.length_replicate]; exact Hlen.1.symm
    · iintro !> %j %a %hj %hn
      exfalso
      have hjl := (List.getElem?_eq_some_iff.1 hj).1
      simp only [List.length_replicate, ← Hlen.1] at hjl
      cases isUpgrade <;> simp at hn <;> omega
  · imodintro
    iintro %k %x %hx ⟨%acts, %c, %ii, Hasl, %Hacts, #Hdone, step, change, i, isUpgrade, changes⟩ Hcs'
    icases Hacts $$ %x %(List.mem_of_getElem? hx) with ⟨%y, %hy, #Hyu, #Hyd⟩
    subst hy
    have hk : k < cs.length := (List.getElem?_eq_some_iff.1 hx).1
    wp_auto
    cases isUpgrade
    · wp_auto
      wp_apply hDown
      (try wp_auto)
      ihave %Hal := ownSlice_len _ _ _ $$ Hasl
      have h0 : 0 ≤ sint.Z (changes.len - W64 1 - W64 ↑k) := by word
      have h1 : sint.Z (changes.len - W64 1 - W64 ↑k) < sint.Z asl.len := by word
      simp only [h0, h1, _root_.and_self, ↓reduceIte]
      wp_apply (wp_store_slice_index (t := action.ty) asl (sint.Z (changes.len - W64 1 - W64 ↑k)) acts _) $$ [Hasl] as Hasl
      · iframe; ipureintro; constructor <;> word
      (try wp_auto)
      isplitr
      · ipureintro; rfl
      iframe
      isplitr
      · ipureintro; simp only [List.length_set]; exact Hacts
      · iintro !> %j %a %hj %hn
        rw [List.getElem?_set] at hj
        split at hj
        · split at hj
          · cases hj; iexact Hyd
          · cases hj
        · rename_i hne
          iapply Hdone $$ %j %a %hj
          ipureintro
          (try simp only [Bool.false_eq_true, ↓reduceIte] at hn)
          (try simp only [Bool.false_eq_true, ↓reduceIte])
          have hjl := (List.getElem?_eq_some_iff.1 hj).1
          word
    · wp_auto
      wp_apply hUp
      (try wp_auto)
      ihave %Hal := ownSlice_len _ _ _ $$ Hasl
      have h0 : 0 ≤ sint.Z (W64 ↑k) := by word
      have h1 : sint.Z (W64 ↑k) < sint.Z asl.len := by word
      simp only [h0, h1, _root_.and_self, ↓reduceIte]
      wp_apply (wp_store_slice_index (t := action.ty) asl (sint.Z (W64 ↑k)) acts _) $$ [Hasl] as Hasl
      · iframe; ipureintro; constructor <;> word
      (try wp_auto)
      isplitr
      · ipureintro; rfl
      iframe
      isplitr
      · ipureintro; simp only [List.length_set]; exact Hacts
      · iintro !> %j %a %hj %hn
        rw [List.getElem?_set] at hj
        split at hj
        · split at hj
          · cases hj; iexact Hyu
          · cases hj
        · rename_i hne
          iapply Hdone $$ %j %a %hj
          ipureintro
          (try simp only [Bool.false_eq_true, ↓reduceIte] at hn)
          (try simp only [Bool.false_eq_true, ↓reduceIte])
          have hjl := (List.getElem?_eq_some_iff.1 hj).1
          word
  iintro ⟨%acts, %c, %ii, Hasl, %Hacts, #Hdone, step, change, i, isUpgrade, changes⟩ -
  ipersist Hasl
  (try wp_auto)
  cases isUpgrade
  all_goals (try wp_auto)
  all_goals wp_apply hMaj
  all_goals (try wp_auto)
  all_goals wp_apply hMin
  all_goals (try wp_auto)
  all_goals wp_apply hNew as %nv ⟨%Hnv, %o, #Hnx⟩
  all_goals (try wp_auto)
  all_goals iapply HΦ
  all_goals (isplitl []; rotate_left; · (ipureintro; exact ⟨o, rfl⟩))
  all_goals unfold schema.migStepOk
  all_goals (isplitr; · (ipureintro; exact ⟨_, _, o, rfl⟩))
  all_goals iexists acts
  all_goals iframe Hasl
  all_goals iintro !> %a %ha
  all_goals obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  all_goals iapply Hdone $$ %j %a %hj
  all_goals ipureintro
  all_goals have hjl := (List.getElem?_eq_some_iff.1 hj).1
  all_goals (simp only [Bool.false_eq_true, ↓reduceIte]; omega)


end proof

end EtcdGrove
end Perennial
