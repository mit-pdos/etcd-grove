/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Count`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Count
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Fact__Equal
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem Count.wp_proof (wp_Equal : Fact.Equal.spec (GF := GF) (hG := hG)) :
    Count.spec (GF := GF) (hG := hG) := by
  intro sl ds g m
  wp_start as ⟨#Hs, #Hm⟩
  iunfold doneItemsRO at Hs
  icases Hs with ⟨%gs, #Hgs, #Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  wp_auto
  ihave IH : iprop(∃ (n : w64) (y : G.DoneItem),
      "i" ∷ i_ptr ↦ n ∗ "p" ∷ p_ptr ↦ y ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧
        (ds.take (sint.nat n)).find? (fun p => p.m.equal m) = none⌝) $$ [i p]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < ds.length := Hl ▸ Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x', Hx'⟩ : ∃ x', ds[sint.nat n]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => doneItemRO (GF := GF) g x) Hy Hx' $$ Hrel
    iunfold doneItemRO at Hyx
    icases Hyx with ⟨#HyM, %HyC⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨Hn.1, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Fact.TypeAssumptions.ptr_Equal_unfold.method_unfold]
    try wp_auto
    wp_apply wp_Equal $$ [HyM Hm]
    · iframe HyM Hm
    iintro -
    try wp_auto
    have htake : ds.take (sint.nat (n + W64 1)) = ds.take (sint.nat n) ++ [x'] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hx']; simp
    cases hc : x'.m.equal m
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.find?_append, Hn.2.2]; simp [hc]
    · try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ; ipureintro
      have hf : ds.find? (fun p => p.m.equal m) = some x' := by
        rw [← List.take_append_drop (sint.nat n) ds, List.find?_append, Hn.2.2, Option.none_or,
          List.drop_eq_getElem_cons Hlt', List.find?_cons]
        rw [List.getElem?_eq_getElem Hlt'] at Hx'; cases Hx'
        simp [hc]
      unfold count; rw [hf]; exact HyC
  · try wp_auto
    have h1 : sint.Z n = sint.Z sl.len := by have := Hn.2.1; omega
    have hnx : sint.nat n = ds.length := by
      rw [← Hl, Hlen.1, show sint.nat n = (sint.Z n).toNat from rfl, h1]
    have h := Hn.2.2
    rw [hnx, List.take_length] at h
    iapply HΦ; ipureintro
    unfold count; rw [h]; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial
