/- Lean-first (no Rocq counterpart). The proof of `cachePuts` (`Spec/.../dist/client/cachePuts.lean`): the loop over
the history, `tried` and `oks` grown by `append` at each writer's operation (its input and output boxed, so the type
assertions hold). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cachePuts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Store

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove.etcd_txnlin etcdstart
open github_com.anishathalye.porcupine
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
theorem cachePuts.wp_proof : cachePuts.spec (GF := GF) (hG := hG) := by
  intro osl hs dq w Ok hio
  wp_start as ⟨Hops, #HOk⟩
  ihave %Hl := ownSlice_len $$ Hops
  wp_auto
  ihave Hnil : (zero_val GoSlice : GoSlice) ↦* ([] : List wkv) $$ []
  · iapply ownSlice_nil
  ihave Hcap0 : ownSliceCap wkv (zero_val GoSlice : GoSlice) (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  ihave Hnil' : (zero_val GoSlice : GoSlice) ↦* ([] : List wrec) $$ []
  · iapply ownSlice_nil
  ihave Hcap0' : ownSliceCap wrec (zero_val GoSlice : GoSlice) (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  ihave HI : (∃ (j : Nat) (opv : Operation) (tsl okSl : GoSlice) (tried : List wkv) (oks : List wrec),
      "i" ∷ i_ptr ↦ W64 j ∗ "op" ∷ op_ptr ↦ opv ∗ "tried" ∷ tried_ptr ↦ tsl ∗ "oks" ∷ oks_ptr ↦ okSl ∗
      "Ht" ∷ tsl ↦* tried ∗ "Htc" ∷ ownSliceCap wkv tsl (DFrac.own 1) ∗
      "Ho" ∷ okSl ↦* oks ∗ "Hoc" ∷ ownSliceCap wrec okSl (DFrac.own 1) ∗
      "#Hoks" ∷ □ ([∗list] p ∈ oks, Ok p) ∗
      "%Hj" ∷ ⌜j ≤ hs.length ∧
        (∀ o ∈ hs.take j, sint.Z o.ClientId' < sint.Z w → ∀ x : Input, o.Input' = boxIn x →
          (x.Key', x.Val') ∈ tried.map pairOf) ∧
        (∀ p ∈ tried, ∃ o ∈ hs.take j, sint.Z o.ClientId' < sint.Z w ∧ ∃ x : Input, o.Input' = boxIn x ∧
          p.Key' = x.Key' ∧ p.Val' = x.Val')⌝ : IProp GF)
      $$ [i op tried oks Hnil Hcap0 Hnil' Hcap0']
  · iexists 0, _, _, _, [], []
    iframe
    isplitr
    · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro
    refine ⟨by omega, by simp, by simp⟩
  wp_for HI
  obtain ⟨hjl, hA, hB⟩ := Hj
  by_cases hj : j < hs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z osl.len := by have := Hl.1; word
    simp only [decide_eq_true hc, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hc⟩ : 0 ≤ sint.Z (W64 (j : Int)) ∧
      sint.Z (W64 (j : Int)) < sint.Z osl.len))]
    obtain ⟨o, ho⟩ : ∃ o, hs[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    wp_apply (wp_load_slice_index osl (sint.Z (W64 (j : Int))) hs dq o h0) $$ [Hops] as Hops
    · iframe; ipureintro; rw [hsj]; exact ho
    (try wp_auto)
    have htake : hs.take (j + 1) = hs.take j ++ [o] := by rw [List.take_add_one, ho]; rfl
    have hom : o ∈ hs := List.mem_of_getElem? ho
    have hw1 : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    wp_if_destruct
    · -- a writer's operation
      obtain ⟨x, y, hx, hy⟩ := hio o hom Hif
      rw [hx]
      (try wp_auto)
      rw [hy]
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl0 ⟨Hsl0, -⟩
      wp_apply wp_slice_append $$ [Ht Htc Hsl0] as %s2 ⟨Hs2, Hcap2, -⟩
      · iframe
      (try wp_auto)
      have hA' : ∀ o' ∈ hs.take (j + 1), sint.Z o'.ClientId' < sint.Z w → ∀ x' : Input,
          o'.Input' = boxIn x' → (x'.Key', x'.Val') ∈ (tried ++ [({ Key' := x.Key', Val' := x.Val' } : wkv)]).map pairOf := by
        intro o' ho' hw' x' hx'
        rw [htake] at ho'
        rcases List.mem_append.1 ho' with ho' | ho'
        · exact List.mem_map.2 (by
            obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (hA o' ho' hw' x' hx')
            exact ⟨p, List.mem_append_left _ hp, hpe⟩)
        · rw [List.mem_singleton] at ho'
          subst ho'
          rw [hx] at hx'
          have := boxIn_inj (GF := GF) (sem := sem) (package_sem := inferInstance) _ _ hx'
          subst this
          simp [pairOf]
      have hB' : ∀ p ∈ tried ++ [({ Key' := x.Key', Val' := x.Val' } : wkv)], ∃ o' ∈ hs.take (j + 1),
          sint.Z o'.ClientId' < sint.Z w ∧ ∃ x' : Input, o'.Input' = boxIn x' ∧ p.Key' = x'.Key' ∧
            p.Val' = x'.Val' := by
        intro p hp
        rw [htake]
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨o', ho', h1, h2⟩ := hB p hp
          exact ⟨o', List.mem_append_left _ ho', h1, h2⟩
        · rw [List.mem_singleton] at hp
          subst hp
          exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _), Hif, x, hx, rfl, rfl⟩
      cases hE : y.Err'
      · -- no error: its revision logged
        simp only [Bool.not_false]
        (try wp_auto)
        ihave #Hfo := BigSepL.bigSepL_lookup (Φ := fun _ (o : Operation) => iprop(∀ (x : Input) (y : Output),
          ⌜sint.Z o.ClientId' < sint.Z w ∧ o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ y.Err' = false⌝ -∗
            Ok { Rev' := y.Rev', Key' := x.Key', Val' := x.Val' })) ho $$ HOk
        ihave #Hf := Hfo $$ %x %y %(⟨Hif, hx, hy, hE⟩)
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [Ho Hoc Hsl1] as %s3 ⟨Hs3, Hcap3, -⟩
        · iframe
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + 1, _, _, _, _, _
        rw [hw1]
        iframe
        isplitr
        · imodintro
          iapply BigSepL.bigSepL_append.2
          iframe Hoks
          iapply BigSepL.bigSepL_singleton.2
          iexact Hf
        ipureintro
        exact ⟨hj, hA', hB'⟩
      · simp only [Bool.not_true]
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + 1, _, _, _, _, _
        rw [hw1]
        iframe
        isplitr
        · imodintro; iexact Hoks
        ipureintro
        exact ⟨hj, hA', hB'⟩
    · -- a reader's operation
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + 1, _, _, _, _, _
      rw [hw1]
      iframe
      isplitr
      · imodintro; iexact Hoks
      ipureintro
      refine ⟨hj, fun o' ho' hw' x' hx' => ?_, fun p hp => ?_⟩
      · rw [htake] at ho'
        rcases List.mem_append.1 ho' with ho' | ho'
        · exact hA o' ho' hw' x' hx'
        · rw [List.mem_singleton] at ho'
          subst ho'
          exact absurd hw' Hif
      · obtain ⟨o', ho', h1, h2⟩ := hB p hp
        exact ⟨o', by rw [htake]; exact List.mem_append_left _ ho', h1, h2⟩
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z osl.len := by have := Hl.1; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    have hjt : hs.take j = hs := List.take_of_length_le (by omega)
    rw [hjt] at hA hB
    iapply HΦ
    iframe
    isplitr
    · imodintro; iexact Hoks
    ipureintro
    exact ⟨hA, hB⟩

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
