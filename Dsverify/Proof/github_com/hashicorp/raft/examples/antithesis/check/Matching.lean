/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Matching`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Matching
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Min
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws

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

theorem Matching.wp_proof (wp_Min : Min.spec (GF := GF) (hG := hG)) :
    Matching.spec (GF := GF) (hG := hG) := by
  intro al a bl b
  wp_start as ⟨#Ha, #Hb, %Hlen⟩
  iunfold logRO at Ha Hb
  icases Ha with ⟨%es, #Hes, %Hae⟩
  icases Hb with ⟨%fs, #Hfs, %Hbf⟩
  ihave %Hel := ownSlice_len $$ Hes
  ihave %Hfl := ownSlice_len $$ Hfs
  have Hael := Hae.length_eq
  have Hbfl := Hbf.length_eq
  have hla : sint.Z al.len = a.length := by rw [← Hael, Hel.1]; word
  have hlb : sint.Z bl.len = b.length := by rw [← Hbfl, Hfl.1]; word
  have hL1 : min a.length b.length ≤ a.length := Nat.min_le_left _ _
  have hL2 : min a.length b.length ≤ b.length := Nat.min_le_right _ _
  have hL3 : min a.length b.length = a.length ∨ min a.length b.length = b.length := by
    rcases Nat.le_total a.length b.length with h | h
    · left; exact Nat.min_eq_left h
    · right; exact Nat.min_eq_right h
  generalize hL : min a.length b.length = L at hL1 hL2 hL3 Hlen
  wp_auto
  ihave IH : iprop(∃ (kk : w64),
      "k" ∷ k_ptr ↦ kk ∗
      "%Hn" ∷ ⌜1 ≤ sint.Z kk ∧ sint.Z kk ≤ (L : Int) + 1 ∧
        (List.range (sint.nat kk - 1)).all (matchP a b) = true⌝) $$ [k]
  · iexists _
    iframe
    ipureintro
    have h1 : 1 ≤ sint.Z (W64 1) := by rw [sint_one]; omega
    have h2 : sint.Z (W64 1) ≤ (L : Int) + 1 := by rw [sint_one]; omega
    have h3 : (List.range (sint.nat (W64 1) - 1)).all (matchP a b) = true := by
      rw [show sint.nat (W64 1) - 1 = 0 from rfl]; rfl
    exact ⟨h1, h2, h3⟩
  wp_for IH
  obtain ⟨hn0, hn1, hall⟩ := Hn
  wp_apply wp_Min as %m %Hm
  have hm : sint.Z m = (L : Int) := by
    rw [Hm, hla, hlb]; unfold imin; split <;> omega
  try wp_auto
  wp_if_destruct
  · have hc : sint.Z kk ≤ sint.Z m := by simpa [intoVal_eq_iff] using Hif
    have hkk0 : 0 ≤ sint.Z kk := by omega
    have hkn : (sint.nat kk : Int) = sint.Z kk := sint_nat_cast hkk0
    -- i = k - 1
    have hkk : sint.Z (kk - W64 1) = sint.Z kk - 1 := by word
    have hi : sint.nat (kk - W64 1) = sint.nat kk - 1 := by word
    have hia : sint.nat kk - 1 < a.length := by omega
    have hib : sint.nat kk - 1 < b.length := by omega
    have hiE : sint.nat kk - 1 < es.length := by omega
    have hiF : sint.nat kk - 1 < fs.length := by omega
    have hiL : sint.nat kk - 1 < L := by omega
    obtain ⟨e, He⟩ : ∃ e, es[sint.nat kk - 1]? = some e := ⟨_, List.getElem?_eq_getElem hiE⟩
    obtain ⟨f, Hf⟩ : ∃ f, fs[sint.nat kk - 1]? = some f := ⟨_, List.getElem?_eq_getElem hiF⟩
    obtain ⟨x, Hx⟩ : ∃ x, a[sint.nat kk - 1]? = some x := ⟨_, List.getElem?_eq_getElem hia⟩
    obtain ⟨y, Hy⟩ : ∃ y, b[sint.nat kk - 1]? = some y := ⟨_, List.getElem?_eq_getElem hib⟩
    have hx := forall₂_get? Hae He Hx
    have hy := forall₂_get? Hbf Hf Hy
    have hx! : a[sint.nat kk - 1]! = x := by rw [List.getElem!_eq_getElem?_getD, Hx]; rfl
    have hy! : b[sint.nat kk - 1]! = y := by rw [List.getElem!_eq_getElem?_getD, Hy]; rfl
    have He' : es[(sint.Z (kk - W64 1)).toNat]? = some e := by rw [show (sint.Z (kk - W64 1)).toNat = sint.nat kk - 1 by rw [← hi]]; exact He
    have Hf' : fs[(sint.Z (kk - W64 1)).toNat]? = some f := by rw [show (sint.Z (kk - W64 1)).toNat = sint.nat kk - 1 by rw [← hi]]; exact Hf
    have hA : 0 ≤ sint.Z (kk - W64 1) ∧ sint.Z (kk - W64 1) < sint.Z al.len := by omega
    have hB : 0 ≤ sint.Z (kk - W64 1) ∧ sint.Z (kk - W64 1) < sint.Z bl.len := by omega
    have hAe := hA.1
    icases ownSlice_elem_acc _ _ al _ es hAe He' $$ Hes with ⟨He'', -⟩
    icases typedPointsto_split _ _ _ $$ He'' with Hef
    have hBe := hB.1
    icases ownSlice_elem_acc _ _ bl _ fs hBe Hf' $$ Hfs with ⟨Hf'', -⟩
    icases typedPointsto_split _ _ _ $$ Hf'' with Hff
    simp only [TypedPointsto.typedPointstoDef]
    icases Hef with ⟨#eTerm, #eType, #eValue, -⟩
    icases Hff with ⟨#fTerm, #fType, #fValue, -⟩
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
    try wp_auto
    have hiff := entryRel_fields_iff hx hy
    wp_if_destruct
    · -- equal terms
      have hT : x.term = y.term := by rw [← hx.1, ← hy.1, Hif]
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
      wp_apply wp_load_slice_index al (sint.Z (kk - W64 1)) es DFrac.discard e hA.1 $$ [Hes] as -
      · isplitr
        · iexact Hes
        ipureintro; exact He'
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      wp_apply wp_load_slice_index bl (sint.Z (kk - W64 1)) fs DFrac.discard f hB.1 $$ [Hfs] as -
      · isplitr
        · iexact Hfs
        ipureintro; exact Hf'
      try wp_auto
      wp_if_destruct
      · try wp_auto
        wp_if_destruct
        · try wp_auto
          wp_if_destruct
          · -- a[k-1] == b[k-1]
            have hxy : x = y := hiff.2 ⟨by assumption, by assumption, by simpa [intoVal_eq_iff] using Hif⟩
            try wp_auto
            wp_if_destruct
            · -- k > 1: compare the terms at k - 2
              have hk2 : 1 < sint.Z kk := by simpa [sint_one] using Hif
              have hj : sint.Z (kk - W64 2) = sint.Z kk - 2 := by word
              have hjn : (sint.Z (kk - W64 2)).toNat = sint.nat kk - 1 - 1 := by omega
              have hja : sint.nat kk - 1 - 1 < a.length := by omega
              have hjb : sint.nat kk - 1 - 1 < b.length := by omega
              have hjE : (sint.Z (kk - W64 2)).toNat < es.length := by omega
              have hjF : (sint.Z (kk - W64 2)).toNat < fs.length := by omega
              obtain ⟨e2, He2⟩ : ∃ e, es[(sint.Z (kk - W64 2)).toNat]? = some e := ⟨_, List.getElem?_eq_getElem hjE⟩
              obtain ⟨f2, Hf2⟩ : ∃ f, fs[(sint.Z (kk - W64 2)).toNat]? = some f := ⟨_, List.getElem?_eq_getElem hjF⟩
              have He2n : es[sint.nat kk - 1 - 1]? = some e2 := by rw [← hjn]; exact He2
              have Hf2n : fs[sint.nat kk - 1 - 1]? = some f2 := by rw [← hjn]; exact Hf2
              obtain ⟨x2, Hx2⟩ : ∃ x, a[sint.nat kk - 1 - 1]? = some x := ⟨_, List.getElem?_eq_getElem hja⟩
              obtain ⟨y2, Hy2⟩ : ∃ y, b[sint.nat kk - 1 - 1]? = some y := ⟨_, List.getElem?_eq_getElem hjb⟩
              have hx2 := forall₂_get? Hae He2n Hx2
              have hy2 := forall₂_get? Hbf Hf2n Hy2
              have hx2! : a[sint.nat kk - 1 - 1]! = x2 := by rw [List.getElem!_eq_getElem?_getD, Hx2]; rfl
              have hy2! : b[sint.nat kk - 1 - 1]! = y2 := by rw [List.getElem!_eq_getElem?_getD, Hy2]; rfl
              have hA2 : 0 ≤ sint.Z (kk - W64 2) ∧ sint.Z (kk - W64 2) < sint.Z al.len := by omega
              have hB2 : 0 ≤ sint.Z (kk - W64 2) ∧ sint.Z (kk - W64 2) < sint.Z bl.len := by omega
              have hA2e := hA2.1
              have hB2e := hB2.1
              icases ownSlice_elem_acc _ _ al _ es hA2e He2 $$ Hes with ⟨He2', -⟩
              icases typedPointsto_split _ _ _ $$ He2' with Hef2
              icases ownSlice_elem_acc _ _ bl _ fs hB2e Hf2 $$ Hfs with ⟨Hf2', -⟩
              icases typedPointsto_split _ _ _ $$ Hf2' with Hff2
              simp only [TypedPointsto.typedPointstoDef]
              icases Hef2 with ⟨#e2Term, -, -, -⟩
              icases Hff2 with ⟨#f2Term, -, -, -⟩
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hA2)]
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hB2)]
              try wp_auto
              wp_if_destruct
              · have hT2 : x2.term = y2.term := by rw [← hx2.1, ← hy2.1, Hif]
                have hP : matchP a b (sint.nat kk - 1) = true := by
                  unfold matchP; rw [hx!, hy!, hx2!, hy2!]; simp [hT, hxy, hT2]
                try wp_auto
                wp_for_post
                iframe
                iexists _
                iframe
                ipureintro
                have hk1 : sint.Z (kk + W64 1) = sint.Z kk + 1 := by word
                have hk2 : sint.nat (kk + W64 1) - 1 = (sint.nat kk - 1) + 1 := by word
                refine ⟨?_, ?_, ?_⟩
                · omega
                · omega
                rw [hk2, range_all_succ, hall, Bool.true_and]
                exact hP
              · have hT2 : x2.term ≠ y2.term := by rw [← hx2.1, ← hy2.1]; intro h; apply Hif; word
                have hpos : 0 < sint.nat kk - 1 := by omega
                have hP : matchP a b (sint.nat kk - 1) = false := by
                  unfold matchP; rw [hx!, hy!, hx2!, hy2!]; simp [hT, hxy, hT2, hpos]
                try wp_auto
                wp_for_post
                try wp_auto
                rw [matching_false (i := sint.nat kk - 1) (by rw [hL]; exact hiL) hP]
                iapply HΦ; iempintro
            · -- k = 1
              have hk2 : ¬ 1 < sint.Z kk := by simpa [sint_one] using Hif
              have hz : sint.nat kk - 1 = 0 := by omega
              have hP : matchP a b (sint.nat kk - 1) = true := by
                unfold matchP; rw [hx!, hy!]; simp [hT, hxy, hz]
              try wp_auto
              wp_for_post
              iframe
              iexists _
              iframe
              ipureintro
              have hk1 : sint.Z (kk + W64 1) = sint.Z kk + 1 := by word
              have hk2 : sint.nat (kk + W64 1) - 1 = (sint.nat kk - 1) + 1 := by word
              refine ⟨?_, ?_, ?_⟩
              · omega
              · omega
              rw [hk2, range_all_succ, hall, Bool.true_and]
              exact hP
          · have hP : matchP a b (sint.nat kk - 1) = false := by
              have hne : x ≠ y := fun h => Hif (by simp [(hiff.1 h).2.2])
              unfold matchP; rw [hx!, hy!]; simp [hT, hne]
            try wp_auto
            wp_for_post
            try wp_auto
            rw [matching_false (i := sint.nat kk - 1) (by rw [hL]; exact hiL) hP]
            iapply HΦ; iempintro
        · have hP : matchP a b (sint.nat kk - 1) = false := by
            have hne : x ≠ y := fun h => Hif (hiff.1 h).2.1
            unfold matchP; rw [hx!, hy!]; simp [hT, hne]
          try wp_auto
          wp_for_post
          try wp_auto
          rw [matching_false (i := sint.nat kk - 1) (by rw [hL]; exact hiL) hP]
          iapply HΦ; iempintro
      · have hP : matchP a b (sint.nat kk - 1) = false := by
          have hne : x ≠ y := fun h => Hif (hiff.1 h).1
          unfold matchP; rw [hx!, hy!]; simp [hT, hne]
        try wp_auto
        wp_for_post
        try wp_auto
        rw [matching_false (i := sint.nat kk - 1) (by rw [hL]; exact hiL) hP]
        iapply HΦ; iempintro
    · -- different terms: nothing to check
      have hP : matchP a b (sint.nat kk - 1) = true := by
        unfold matchP; rw [hx!, hy!]; have : x.term ≠ y.term := by rw [← hx.1, ← hy.1]; intro h; apply Hif; word
        simp [this]
      try wp_auto
      wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      have hk1 : sint.Z (kk + W64 1) = sint.Z kk + 1 := by word
      have hk2 : sint.nat (kk + W64 1) - 1 = (sint.nat kk - 1) + 1 := by word
      refine ⟨?_, ?_, ?_⟩
      · omega
      · omega
      rw [hk2, range_all_succ, hall, Bool.true_and]
      exact hP
  · have hc : ¬ sint.Z kk ≤ sint.Z m := by intro h; apply Hif; simp [h]
    try wp_auto
    have hkk0 : 0 ≤ sint.Z kk := by omega
    have hkn : (sint.nat kk : Int) = sint.Z kk := sint_nat_cast hkk0
    have heq : sint.nat kk - 1 = L := by omega
    rw [heq] at hall
    rw [show decide (sint.Z kk ≤ sint.Z m) = false from decide_eq_false hc]
    simp only [Bool.false_eq_true, ite_false]
    try wp_auto
    rw [show matching a b = true by rw [matching_eq, hL]; exact hall]
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
