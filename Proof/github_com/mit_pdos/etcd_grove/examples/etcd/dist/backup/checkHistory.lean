/- The translated backup checker reads two independent row slices.
Matching bucket presence and ordered records rule out all three panics. -/
module
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
attribute [-instance] pure_wp_slice_for_range

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [backup.Assumptions]

/-- The two slices can have different backing arrays and capacities. Equal
presence flags and equal ordered records suffice for a normal return. -/
theorem wp_checkHistory (present : Bool) (before after : GoSlice) (rows : List backup.record)
    (qa qb : DFrac) :
    {{ (before ↦*{qa} rows : IProp GF) ∗ after ↦*{qb} rows }}
      (App (App (Val (@! backup.checkHistory)) (Val #(backup.bucket.mk present before)))
        (Val #(backup.bucket.mk present after)))
    {{ RET #(); before ↦*{qa} rows ∗ after ↦*{qb} rows }} := by
  iintro %Φ ⟨Ha, Hb⟩ HΦ
  ihave %hla := ownSlice_len $$ Ha
  ihave %hlb := ownSlice_len $$ Hb
  have heq : before.len = after.len := by word
  wp_func_call
  wp_auto
  simp only [decide_eq_true heq]
  wp_auto
  unfold slice.forRange
  wp_auto
  -- The range loop has an internal counter i and assigns its value to k.
  rename_i k_ptr
  irename : (k_ptr ↦ zero_val w64 : IProp GF) => k
  ihave HI : (∃ (j : Nat) (key : w64) (row : backup.record),
      "i" ∷ i_ptr ↦ W64 j ∗ "k" ∷ k_ptr ↦ key ∗ "r" ∷ r_ptr ↦ row ∗
      "Ha" ∷ before ↦*{qa} rows ∗ "Hb" ∷ after ↦*{qb} rows ∗
      "after" ∷ after_ptr ↦ after ∗ "%Hj" ∷ ⌜j ≤ rows.length⌝ : IProp GF) $$ [i k r Ha Hb after]
  · iexists 0, _, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < rows.length
  · have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    have hc : sint.Z (W64 (j : Int)) < sint.Z before.len := by word
    have hcb : sint.Z (W64 (j : Int)) < sint.Z after.len := by word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    simp only [h0, hc, and_self, ↓reduceIte]
    obtain ⟨x, hx⟩ : ∃ x, rows[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := backup.record.ty) before (sint.Z (W64 (j : Int))) rows qa x h0) $$ [Ha] as Ha
    · iframe; ipureintro; rw [hsj]; exact hx
    -- Borrow after[j] for the revision and value reads, then return it unchanged.
    icases ownSlice_elem_acc (sint.Z (W64 (j : Int))) x after qb rows h0 (by rw [hsj]; exact hx)
      $$ Hb with ⟨Hx, Hclose⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hx with ⟨Hx, %hnn⟩
    iStructNamed Hx
    simp only [h0, hcb, and_self, ↓reduceIte]
    wp_auto
    simp only [h0, hcb, and_self, ↓reduceIte]
    wp_auto
    ihave Hb := Hclose $$ %x [revision value]
    · iapply typedPointsto_combine _ _ _ hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    have hset : rows.set (sint.Z (W64 (j : Int))).toNat x = rows := by
      rw [hsj, ← (List.getElem?_eq_some_iff.mp hx).2]
      exact List.set_getElem_self hj
    isimp only [hset] at Hb
    wp_for_post
    iframe
    iexists j + 1, _, _
    rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z before.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe

end Perennial.EtcdGrove.etcd_dist
end
