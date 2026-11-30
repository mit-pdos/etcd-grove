/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `factsHas`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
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

theorem factsHas.wp_proof (wp_Equal : Fact.Equal.spec (GF := GF) (hG := hG)) :
    factsHas.spec (GF := GF) (hG := hG) := by
  intro sl fs g f
  wp_start as ⟨#Hs, #Hf⟩
  iunfold factsRO at Hs
  icases Hs with ⟨%gs, #Hgs, #Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  wp_auto
  ihave IH : iprop(∃ (n : w64) (y : G.Fact),
      "i" ∷ i_ptr ↦ n ∗ "g" ∷ g_ptr ↦ y ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧ (fs.take (sint.nat n)).any (fun h => h.equal f) = false⌝)
      $$ [i g]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < fs.length := Hl ▸ Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x', Hx'⟩ : ∃ x', fs[sint.nat n]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx' $$ Hrel
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨Hn.1, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Fact.TypeAssumptions.ptr_Equal_unfold.method_unfold]
    try wp_auto
    wp_apply wp_Equal $$ [Hyx Hf]
    · iframe Hyx Hf
    iintro -
    try wp_auto
    have htake : fs.take (sint.nat (n + W64 1)) = fs.take (sint.nat n) ++ [x'] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hx']; simp
    cases hc : x'.equal f
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.any_append, Hn.2.2]; simp [hc]
    · try wp_auto
      wp_for_post
      try wp_auto
      have : factsHas fs f = true := by
        unfold factsHas; rw [List.any_eq_true]; exact ⟨x', List.mem_of_getElem? Hx', hc⟩
      rw [this]
      iapply HΦ; ipureintro; trivial
  · try wp_auto
    have h1 : sint.Z n = sint.Z sl.len := by have := Hn.2.1; omega
    have hnx : sint.nat n = fs.length := by
      rw [← Hl, Hlen.1, show sint.nat n = (sint.Z n).toNat from rfl, h1]
    have h := Hn.2.2
    rw [hnx, List.take_length] at h
    have : factsHas fs f = false := h
    rw [this]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
