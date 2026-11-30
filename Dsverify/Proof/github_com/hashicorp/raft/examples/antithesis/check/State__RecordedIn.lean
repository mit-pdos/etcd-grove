/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.RecordedIn`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__RecordedIn
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem State.RecordedIn.wp_proof
    (wp_ss : SubSeq.spec (GF := GF) (hG := hG))
    (wp_ee : EntriesEqual.spec (GF := GF) (hG := hG)) :
    State.RecordedIn.spec (GF := GF) (hG := hG) := by
  intro p s ll l c t b
  wp_start as ⟨#Hs, #Hl, %Hb⟩
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  ihave %Hll := logRO_len ll l $$ Hl
  ihave %Hcl := logRO_len g.Chain' s.chain $$ HChain
  unfold State.recordedIn at Hb
  wpx
  wp_if_destruct
  · wpx
    wp_if_destruct
    · -- in bounds: the search
      have hc : sint.Z c ≤ (l.length : Int) ∧ sint.Z c ≤ (s.chain.length : Int) := by omega
      rw [if_neg (by simpa using hc)] at Hb
      iunfold termIntsRO at HTermLen
      icases HTermLen with ⟨%gs, #Hgs, %Hgr⟩
      ihave %Hgl := ownSlice_len $$ Hgs
      have Hlen := Hgr.length_eq
      ihave IH : iprop(∃ (n : w64) (pv : G.TermInt),
          "i" ∷ i_ptr ↦ n ∗ "p" ∷ p_ptr ↦ pv ∗ "found" ∷ found_ptr ↦ false ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.TermLen'.len ∧
            ∀ j, j < sint.nat n → ¬((s.termLen[j]!).1 ≤ sint.Z t ∧ (s.termLen[j]!).2 ≥ sint.Z c)⌝) $$ [i p found]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨by word, by word, fun j hj => absurd hj (by simp)⟩
      wp_for IH
      obtain ⟨hn0, hn1, hall⟩ := Hn
      wp_if_destruct
      · have Hlt : sint.nat n < gs.length := by rw [Hgl.1]; word
        obtain ⟨x, Hx⟩ : ∃ x, gs[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.TermLen'.len from ⟨hn0, Hif⟩))]
        wp_apply wp_load_slice_index g.TermLen' (sint.Z n) gs DFrac.discard x hn0 $$ [Hgs] as -
        · isplitr
          · iexact Hgs
          ipureintro; exact Hx
        wpx
        have Hlt' : sint.nat n < s.termLen.length := by rw [← Hlen]; exact Hlt
        have Hxr : termIntRel x (s.termLen[sint.nat n]!) := by
          have := forall₂_getElem Hgr _ Hlt Hlt'
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem Hlt']
          rw [List.getElem?_eq_getElem Hlt] at Hx; cases Hx; exact this
        have Hr1 := Hxr.1
        have Hr2 := Hxr.2
        wp_if_destruct
        · wpx
          wp_if_destruct
          · -- found: break
            wpx
            wp_for_post
            wpx
            have hany : s.termLen.any (fun p => decide (p.1 ≤ sint.Z t) && decide (p.2 ≥ sint.Z c)) = true := by
              rw [List.any_eq_true]
              refine ⟨s.termLen[sint.nat n]!, ?_, ?_⟩
              · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem Hlt']; exact List.getElem_mem _
              · simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [← Hr1, ← Hr2]; omega
            rw [hany] at Hb
            simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
            obtain ⟨u1, hu1, Hb⟩ := bind_ok Hb
            obtain ⟨u2, hu2, Hb⟩ := bind_ok Hb
            cases Hb
            wp_apply wp_ss g.Chain' s.chain (W64 1) c u1 $$ [HChain] as %c1 #Hc1
            · iframe HChain; ipureintro; exact hu1
            wp_apply wp_ss ll l (W64 1) c u2 $$ [Hl] as %c2 #Hc2
            · iframe Hl; ipureintro; exact hu2
            wp_apply wp_ee c1 u1 c2 u2 $$ [Hc1 Hc2]
            · iframe Hc1 Hc2
            wpx
            iapply HΦ; iempintro
          · wpx
            wp_for_post
            iframe
            iexists _, _
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            intro j hj
            rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
            · exact hall j hj
            · subst hj; rw [← Hr1, ← Hr2]; omega
        · wpx
          wp_for_post
          iframe
          iexists _, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          intro j hj
          rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact hall j hj
          · subst hj; rw [← Hr1, ← Hr2]; omega
      · -- not found
        wpx
        have hnx : sint.nat n = s.termLen.length := by rw [← Hlen, Hgl.1]; word
        have hany : s.termLen.any (fun p => decide (p.1 ≤ sint.Z t) && decide (p.2 ≥ sint.Z c)) = false := by
          rw [List.any_eq_false]
          intro q hq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have := hall j (by rw [hnx]; exact hj)
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact this
        rw [hany] at Hb
        simp at Hb
        subst Hb
        iapply HΦ; iempintro
    · wpx
      have hc : (l.length : Int) < sint.Z c ∨ (s.chain.length : Int) < sint.Z c := by omega
      rw [if_pos (by simpa using hc)] at Hb
      cases Hb
      iapply HΦ; iempintro
  · wpx
    have hc : (l.length : Int) < sint.Z c ∨ (s.chain.length : Int) < sint.Z c := by omega
    rw [if_pos (by simpa using hc)] at Hb
    cases Hb
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
