/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.pos`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__pos
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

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

theorem State.pos.wp_proof : State.pos.spec (GF := GF) (hG := hG) := by
  intro p s nm
  wp_start as #Hs
  iunfold stateRO at Hs
  iNamed Hs
  iNamed Hf
  iStructNamed Hp
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hc, #Hsrv, %Hb⟩
  iStructNamed Hc
  iunfold strsRO at Hsrv
  ihave %Hlen := ownSlice_len $$ Hsrv
  wp_auto
  ihave IH : iprop(∃ (n kk : w64) (xv : Str),
      "i" ∷ i_ptr ↦ n ∗ "x" ∷ x_ptr ↦ xv ∗ "k" ∷ k_ptr ↦ kk ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z gc.Server'.len ∧
        (s.cfg.server.take (sint.nat n)).all (fun y => !(y == nm)) = true⌝) $$ [i x k]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  obtain ⟨hn0, hn1, hna⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < s.cfg.server.length := by clear hna; rw [Hlen.1]; word
    obtain ⟨y, Hy⟩ : ∃ y, s.cfg.server[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z gc.Server'.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index _ (sint.Z n) s.cfg.server DFrac.discard y hn0 $$ [Hsrv] as -
    · iframe Hsrv; ipureintro; exact Hy
    try wp_auto
    wp_if_destruct
    · -- found
      try wp_auto
      wp_for_post
      try wp_auto
      have hf : s.cfg.server.findIdx? (· == nm) = some (sint.nat n) :=
        pos_findIdx _ _ _ _ Hy hna (by simp [Hif])
      have hk : List.idxOf? nm s.cfg.server = some (sint.nat n) := by
        unfold List.idxOf?; exact hf
      iapply HΦ
      ipureintro
      unfold State.pos; rw [hk]
      clear hna; word
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      refine ⟨by clear hna; word, by clear hna; word, ?_⟩
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by clear hna; word, List.take_add_one, Hy]
      simp only [Option.toList_some, List.all_append, hna, List.all_cons, List.all_nil, Bool.and_true,
        Bool.true_and]
      simpa using Hif
  · -- not found: -1
    have hnx : sint.nat n = s.cfg.server.length := by clear hna; rw [Hlen.1]; word
    rw [hnx, List.take_length] at hna
    have hk : List.idxOf? nm s.cfg.server = none := by
      unfold List.idxOf?; exact pos_none _ _ hna
    try wp_auto
    iapply HΦ
    ipureintro
    unfold State.pos; rw [hk]; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial
