/- Lean-first (no Rocq counterpart). The proof of `needsDrop`. -/
module

public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.needsDrop
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.walLastHS
public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.RefLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.wal

section pure
variable [GooseExts]

/-- What `needsDrop`'s loop has passed over: the operations from `k` on, none a drop record and none
a snapshot record above the commit `c`. -/
def tNdSuffix (c : w64) (h : List TOp) (k : Nat) : Prop :=
  ∀ o ∈ h.drop k, o.drop = false ∧ ¬(o.snap = true ∧ uint.nat c < uint.nat o.idx)

theorem tNd_takeWhile (h : List TOp) (k : Nat) (hnd : ∀ o ∈ h.drop k, o.drop = false) :
    h.reverse.takeWhile (fun o => !o.drop) =
      (h.drop k).reverse ++ (h.take k).reverse.takeWhile (fun o => !o.drop) := by
  conv => lhs; rw [← List.take_append_drop k h]
  rw [List.reverse_append, List.takeWhile_append_of_pos]
  intro o ho
  rw [List.mem_reverse] at ho
  simp [hnd o ho]

theorem tNeedsDrop_false (h : List TOp) (k : Nat) (hsuf : tNdSuffix (tLastHS h).commit' h k)
    (hstop : k = 0 ∨ ∃ j o, k = j + 1 ∧ h[j]? = some o ∧ o.drop = true) : tNeedsDrop h = false := by
  unfold tNeedsDrop
  rw [tNd_takeWhile h k (fun o ho => (hsuf o ho).1)]
  have hnil : (h.take k).reverse.takeWhile (fun o => !o.drop) = [] := by
    rcases hstop with rfl | ⟨j, o, rfl, ho, hod⟩
    · simp
    · rw [List.take_add_one, ho, Option.toList_some, List.reverse_append]
      simp [hod]
  rw [hnil, List.append_nil, List.any_reverse, List.any_eq_false]
  intro o ho
  have := (hsuf o ho).2
  simpa using this

theorem tNeedsDrop_true (h : List TOp) (k : Nat) (o : TOp) (ho : h[k]? = some o)
    (hsuf : tNdSuffix (tLastHS h).commit' h (k + 1)) (hod : o.drop = false) (hos : o.snap = true)
    (hc : uint.nat (tLastHS h).commit' < uint.nat o.idx) : tNeedsDrop h = true := by
  unfold tNeedsDrop
  have hnd : ∀ o' ∈ h.drop k, o'.drop = false := by
    intro o' ho'
    rw [List.drop_eq_getElem?_toList_append, ho, Option.toList_some] at ho'
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact hod
    · exact (hsuf o' ho').1
  rw [tNd_takeWhile h k hnd, List.any_append, List.any_reverse, Bool.or_eq_true, List.any_eq_true]
  left
  refine ⟨o, ?_, by simp [hos, hc]⟩
  rw [List.drop_eq_getElem?_toList_append, ho, Option.toList_some]
  exact List.mem_cons_self ..

/-- The loop's step: the suffix grows by an operation that is neither. -/
theorem tNdSuffix_step (c : w64) (h : List TOp) (k : Nat) (o : TOp) (ho : h[k]? = some o)
    (hsuf : tNdSuffix c h (k + 1)) (hod : o.drop = false)
    (hn : ¬(o.snap = true ∧ uint.nat c < uint.nat o.idx)) : tNdSuffix c h k := by
  intro o' ho'
  rw [List.drop_eq_getElem?_toList_append, ho, Option.toList_some] at ho'
  rcases List.mem_cons.1 ho' with rfl | ho'
  · exact ⟨hod, hn⟩
  · exact hsuf o' ho'

theorem tNdSuffix_len (c : w64) (h : List TOp) : tNdSuffix c h h.length := by
  intro o ho; simp at ho

theorem nd_init (len : w64) (n : Nat) (hl : sint.nat len = n ∧ 0 ≤ sint.Z len) :
    sint.Z (len - W64 1) + 1 = (n : Int) ∧ n ≤ n := by
  refine ⟨?_, Nat.le_refl _⟩
  have : sint.Z len < 2 ^ 63 := by word
  have : sint.Z (len - W64 1) = sint.Z len - 1 := by word
  have : ((sint.nat len : Nat) : Int) = sint.Z len := by word
  omega

theorem nd_pos (i len : w64) (k n m : Nat) (hk : sint.Z i + 1 = (k : Int) ∧ k ≤ n)
    (hi0 : sint.Z (W64 0) ≤ sint.Z i) (hl : m = sint.nat len ∧ 0 ≤ sint.Z len) (hm : m = n) :
    sint.nat i + 1 = k ∧ (sint.Z (i - W64 1) + 1 = ((sint.nat i : Nat) : Int) ∧ sint.nat i ≤ n) ∧
      sint.nat i < m ∧ (0 ≤ sint.Z i ∧ sint.Z i < sint.Z len) := by
  have h0 : sint.Z (W64 0) = 0 := rfl
  have hn : ((sint.nat i : Nat) : Int) = sint.Z i := by word
  have hs : sint.Z (i - W64 1) = sint.Z i - 1 := by word
  have hln : ((sint.nat len : Nat) : Int) = sint.Z len := by word
  refine ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩

theorem nd_neg (i : w64) (k n : Nat) (hk : sint.Z i + 1 = (k : Int) ∧ k ≤ n)
    (hi0 : ¬sint.Z (W64 0) ≤ sint.Z i) : k = 0 := by
  have h0 : sint.Z (W64 0) = 0 := rfl
  omega

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.wal.Assumptions]

theorem needsDrop.wp_proof (wp_walLastHS : walLastHS.spec (GF := GF) (hG := hG)) :
    needsDrop.spec (GF := GF) (hG := hG) := by
  intro s h
  wp_start as #Hr
  ihave Hr2 := Hr
  iunfold opsRep at Hr2
  icases Hr2 with ⟨%es, #Hs, #Hel⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hel_len := opsElems_length $$ Hel
  ihave HΦ := ret_gen _ _ _ $$ HΦ
  wp_auto
  wp_apply wp_walLastHS $$ [Hr]
  · iexact Hr
  iintro -
  wp_auto
  have hJ0 := nd_init s.len h.length ⟨by rw [← Hel_len, Hlen.1], Hlen.2⟩
  ihave HI : (∃ (i : w64) (k : Nat),
      "i" ∷ i_ptr ↦ i ∗ "h" ∷ h_ptr ↦ s ∗
      "%Hsuf" ∷ ⌜tNdSuffix (tLastHS h).commit' h k⌝ ∗
      "%Hk" ∷ ⌜sint.Z i + 1 = (k : Int) ∧ k ≤ h.length⌝ : IProp GF) $$ [i h]
  · iexists s.len - W64 1, h.length
    iframe
    isplit
    · ipureintro; exact tNdSuffix_len _ h
    · ipureintro; exact hJ0
  wp_for HI
  by_cases hi0 : sint.Z (W64 0) ≤ sint.Z i
  · simp only [hi0, decide_true]
    obtain ⟨hk1, hJ, hil, hb⟩ := nd_pos i s.len k h.length es.length Hk hi0 Hlen Hel_len
    obtain ⟨v, Hv⟩ : ∃ v, es[sint.nat i]? = some v := ⟨_, List.getElem?_eq_getElem hil⟩
    icases ownSlice_elem_acc (sint.Z i) v s DFrac.discard es hb.1 (by simpa [sint.nat] using Hv) $$ Hs
      with ⟨Hv, -⟩
    icases opsElems_lookup es h (sint.nat i) v Hv $$ Hel with ⟨%o, %Ho, Hop⟩
    iunfold opRep at Hop
    icases Hop with ⟨%Hf, -⟩
    obtain ⟨hsn, hdr, -, hix, -⟩ := Hf
    iStructNamed Hv
    wp_auto
    repeat (simp only [hb, _root_.and_self, ↓reduceIte]; wp_auto)
    rw [hdr]
    cases hod : o.drop
    · simp only [Bool.not_false, decide_true, ↓reduceIte]
      wp_auto
      repeat (simp only [hb, _root_.and_self, ↓reduceIte]; wp_auto)
      rw [hsn]
      cases hos : o.snap
      · wp_auto
        wp_for_post
        iframe
        iexists i - W64 1, sint.nat i
        iframe
        isplit
        · ipureintro
          refine tNdSuffix_step _ h _ o Ho (by rw [hk1]; exact Hsuf) hod (by simp [hos])
        · ipureintro; exact hJ
      · wp_auto
        repeat (simp only [hb, _root_.and_self, ↓reduceIte]; wp_auto)
        rw [hix]
        wp_if_destruct
        · wp_for_post
          iapply HΦ
          isplitl []
          · ipureintro
            symm
            refine tNeedsDrop_true h (sint.nat i) o Ho (by rw [hk1]; exact Hsuf) hod hos ?_
            exact uint_nat_lt_of_Z _ _ Hif
          · itrivial
        · wp_for_post
          iframe
          iexists i - W64 1, sint.nat i
          iframe
          isplit
          · ipureintro
            refine tNdSuffix_step _ h _ o Ho (by rw [hk1]; exact Hsuf) hod ?_
            rintro ⟨-, hc⟩; exact uint_nat_nlt_of_Z _ _ Hif hc
          · ipureintro; exact hJ
    · simp only [Bool.not_true]
      cleanup_bool_decide
      wp_auto
      iapply HΦ
      isplitl []
      · ipureintro
        symm
        exact tNeedsDrop_false h k Hsuf (Or.inr ⟨sint.nat i, o, hk1.symm, Ho, hod⟩)
      · itrivial
  · simp only [hi0, decide_false]
    have hk0 : k = 0 := nd_neg i k h.length Hk hi0
    wp_auto
    cleanup_bool_decide
    wp_auto
    iapply HΦ
    isplitl []
    · ipureintro
      symm
      exact tNeedsDrop_false h k Hsuf (Or.inl hk0)
    · itrivial

end proof

end etcd_wal
end EtcdGrove
end Perennial
