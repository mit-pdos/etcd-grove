/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.isGarbage`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__isGarbage
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Over
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Count
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Fact__Equal
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.GCLaws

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

theorem State.isGarbage.wp_proof
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_Equal : Fact.Equal.spec (GF := GF) (hG := hG))
    (wp_Count : Count.spec (GF := GF) (hG := hG))
    (wp_Over : State.Over.spec (GF := GF) (hG := hG)) :
    State.isGarbage.spec (GF := GF) (hG := hG) := by
  intro p s gm m b
  wp_start as ⟨#Hs, #Hm, %Ho⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  ihave #Hm' := Hm
  iunfold factRO at Hm'
  icases Hm' with ⟨%Hr, #He⟩
  unfold State.isGarbage at Ho
  have hT := Hr.1
  wp_auto
  rw [hT]
  by_cases ha : m.type = go!"append"
  · rw [decide_eq_true ha]
    simp only [beq_of_eq' ha, ↓reduceIte] at Ho
    obtain ⟨k, hk, Ho⟩ := bind_ok Ho
    try wp_auto
    wp_apply wp_idx p s gm.Dst' k $$ [Hs] as %w %Hw
    · iframe Hs; ipureintro; rw [Hr.2.2.1]; exact hk
    try wp_auto
    have hk0 : 0 ≤ sint.Z w := by omega
    have hkn : sint.nat w = k := by have := sint_nat_cast hk0; omega
    have hpl : sint.Z w < s.pending.length := by rw [HWf.len_pending]; omega
    icases pendingRO_at _ _ w ⟨hk0, hpl⟩ $$ HPending with ⟨%v, #Hv, #Hpv⟩
    wp_apply wp_load_at _ _ v hk0 $$ [Hv]
    · iexact Hv
    try wp_auto
    subst hkn
    cases hpk : s.pending[sint.nat w]! with
    | none =>
      rw [hpk] at Ho
      iunfold factPtrRO at Hpv
      icases Hpv with %Hvn
      subst Hvn
      simp only [Bool.false_eq_true, ↓reduceIte] at Ho
      try wp_auto
      have hcl : sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
      icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCurrentTerm with ⟨%ct, #Hct, %Hctv⟩
      wp_apply wp_load_at _ _ ct hk0 $$ [Hct]
      · iexact Hct
      try wp_auto
      have hTm := Hr.2.2.2.1
      wp_if_destruct
      · have hb : b = true := by
          cases Ho; rw [← Hctv, ← hTm]; simp [Hif]
        subst hb
        try wp_auto
        iapply HΦ; ipureintro; trivial
      · have hdl : sint.Z w < s.done.length := by rw [HWf.len_done]; omega
        icases doneRO_at _ _ w ⟨hk0, hdl⟩ $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
        wp_apply wp_load_at _ _ dv hk0 $$ [Hdv]
        · iexact Hdv
        try wp_auto
        wp_apply wp_Count dv (s.done[sint.nat w]!) gm m $$ [Hdi Hm] as %c %Hc
        · isplitl [Hdi]
          · iexact Hdi
          · iexact Hm
        try wp_auto
        have hb : b = decide (count s.done[sint.nat w]! m ≤ 0) := by
          simp only [pure_ok, Except.ok.injEq] at Ho; rw [← Ho, ← Hctv, ← hTm]; simp [Hif]
        subst hb
        rw [← Hc]
        wp_pures
        rw [sint_zero]
        iapply HΦ; ipureintro; trivial
    | some f =>
      rw [hpk] at Ho
      iunfold factPtrRO at Hpv
      icases Hpv with ⟨%gf, #Hgf, #Hf⟩
      ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgf
      try wp_auto
      wp_if_destruct
      · exact absurd rfl Hnn
      wp_apply wp_load_at _ _ v hk0 $$ [Hv]
      · iexact Hv
      try wp_auto
      rw [github_com.hashicorp.raft.examples.antithesis.check.Fact.TypeAssumptions.ptr_Equal_unfold.method_unfold]
      wp_auto
      wp_apply wp_Equal gf f gm m $$ [Hf Hm]
      · isplitl [Hf]
        · iexact Hf
        · iexact Hm
      cases hfe : f.equal m
      · simp only [hfe, Bool.false_eq_true, ↓reduceIte] at Ho
        try wp_auto
        have hcl : sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
        icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCurrentTerm with ⟨%ct, #Hct, %Hctv⟩
        wp_apply wp_load_at _ _ ct hk0 $$ [Hct]
        · iexact Hct
        try wp_auto
        have hTm := Hr.2.2.2.1
        wp_if_destruct
        · have hb : b = true := by
            cases Ho; rw [← Hctv, ← hTm]; simp [Hif]
          subst hb
          try wp_auto
          iapply HΦ; ipureintro; trivial
        · have hdl : sint.Z w < s.done.length := by rw [HWf.len_done]; omega
          icases doneRO_at _ _ w ⟨hk0, hdl⟩ $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
          wp_apply wp_load_at _ _ dv hk0 $$ [Hdv]
          · iexact Hdv
          try wp_auto
          wp_apply wp_Count dv (s.done[sint.nat w]!) gm m $$ [Hdi Hm] as %c %Hc
          · isplitl [Hdi]
            · iexact Hdi
            · iexact Hm
          try wp_auto
          have hb : b = decide (count s.done[sint.nat w]! m ≤ 0) := by
            simp only [pure_ok, Except.ok.injEq] at Ho; rw [← Ho, ← Hctv, ← hTm]; simp [Hif]
          subst hb
          rw [← Hc]
          wp_pures
          rw [sint_zero]
          iapply HΦ; ipureintro; trivial
      · simp only [hfe, ↓reduceIte, pure_ok, Except.ok.injEq] at Ho
        subst Ho
        try wp_auto
        iapply HΦ; ipureintro; trivial
  · rw [decide_eq_false ha]
    simp only [beq_of_ne' ha, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    rw [hT]
    by_cases h_vote : m.type = go!"vote"
    · rw [decide_eq_true h_vote]
      simp only [beq_of_eq' h_vote, ↓reduceIte, pure_ok, Except.ok.injEq] at Ho
      subst Ho
      try wp_auto
      wp_apply wp_Over p s gm.Term' $$ [Hs]
      · iexact Hs
      rw [Hr.2.2.2.1]
      try wp_auto
      iapply HΦ; ipureintro; trivial
    have ha := h_vote
    rw [decide_eq_false ha]
    simp only [beq_of_ne' ha, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    rw [hT]
    by_cases h_grant : m.type = go!"grant"
    · rw [decide_eq_true h_grant]
      simp only [beq_of_eq' h_grant, ↓reduceIte] at Ho
      obtain ⟨k, hk, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_idx p s gm.Dst' k $$ [Hs] as %w %Hw
      · iframe Hs; ipureintro; rw [Hr.2.2.1]; exact hk
      have hk0 : 0 ≤ sint.Z w := by omega
      have hkn : sint.nat w = k := by have := sint_nat_cast hk0; omega
      subst hkn
      have hcl : sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
      icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCurrentTerm with ⟨%ct, #Hct, %Hctv⟩
      try wp_auto
      wp_apply wp_load_at _ _ ct hk0 $$ [Hct]
      · iexact Hct
      try wp_auto
      simp only [pure_ok, Except.ok.injEq] at Ho
      subst Ho
      rw [← Hctv, ← Hr.2.2.2.1]
      (try simp only [decide_eq_decide])
      iapply HΦ; ipureintro; trivial
    have ha := h_grant
    rw [decide_eq_false ha]
    simp only [beq_of_ne' ha, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    rw [hT]
    by_cases h_prevote : m.type = go!"prevote"
    · rw [decide_eq_true h_prevote]
      simp only [beq_of_eq' h_prevote, ↓reduceIte] at Ho
      obtain ⟨k, hk, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_idx p s gm.Src' k $$ [Hs] as %w %Hw
      · iframe Hs; ipureintro; rw [Hr.2.1]; exact hk
      have hk0 : 0 ≤ sint.Z w := by omega
      have hkn : sint.nat w = k := by have := sint_nat_cast hk0; omega
      subst hkn
      have hcl : sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
      icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCurrentTerm with ⟨%ct, #Hct, %Hctv⟩
      try wp_auto
      wp_apply wp_load_at _ _ ct hk0 $$ [Hct]
      · iexact Hct
      try wp_auto
      simp only [pure_ok, Except.ok.injEq] at Ho
      subst Ho
      rw [← Hctv, ← Hr.2.2.2.1]
      (try simp only [decide_eq_decide])
      iapply HΦ; ipureintro; trivial
    have ha := h_prevote
    rw [decide_eq_false ha]
    simp only [beq_of_ne' ha, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    rw [hT]
    by_cases h_pregrant : m.type = go!"pregrant"
    · rw [decide_eq_true h_pregrant]
      simp only [beq_of_eq' h_pregrant, ↓reduceIte] at Ho
      obtain ⟨k, hk, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_idx p s gm.Dst' k $$ [Hs] as %w %Hw
      · iframe Hs; ipureintro; rw [Hr.2.2.1]; exact hk
      have hk0 : 0 ≤ sint.Z w := by omega
      have hkn : sint.nat w = k := by have := sint_nat_cast hk0; omega
      subst hkn
      have hcl : sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
      icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCurrentTerm with ⟨%ct, #Hct, %Hctv⟩
      try wp_auto
      wp_apply wp_load_at _ _ ct hk0 $$ [Hct]
      · iexact Hct
      try wp_auto
      simp only [pure_ok, Except.ok.injEq] at Ho
      subst Ho
      rw [← Hctv, ← Hr.2.2.2.1]
      (try simp only [decide_eq_decide])
      iapply HΦ; ipureintro; trivial
    have ha := h_pregrant
    rw [decide_eq_false ha]
    simp only [beq_of_ne' ha, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    rw [hT]
    by_cases h_tn : m.type = go!"timeoutnow"
    · rw [decide_eq_true h_tn]
      simp only [beq_of_eq' h_tn, ↓reduceIte, pure_ok, Except.ok.injEq] at Ho
      subst Ho
      try wp_auto
      iapply HΦ; ipureintro; trivial
    have ha := h_tn
    rw [decide_eq_false ha]
    simp only [beq_of_ne' ha, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    rw [hT]
    by_cases h_ack : m.type = go!"ack"
    case neg =>
      rw [decide_eq_false h_ack]
      simp only [beq_of_ne' h_ack, Bool.false_eq_true, ↓reduceIte] at Ho
      exact absurd Ho (evalError_ne_ok _ _)
    rw [decide_eq_true h_ack]
    simp only [beq_of_eq' h_ack, ↓reduceIte] at Ho
    obtain ⟨k, hk, Ho⟩ := bind_ok Ho
    try wp_auto
    wp_apply wp_idx p s gm.Dst' k $$ [Hs] as %w %Hw
    · iframe Hs; ipureintro; rw [Hr.2.2.1]; exact hk
    have hk0 : 0 ≤ sint.Z w := by omega
    have hkn : sint.nat w = k := by have := sint_nat_cast hk0; omega
    subst hkn
    have hcl : sint.Z w < s.commitIndex.length := by rw [HWf.len_commitIndex]; omega
    icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCommitIndex with ⟨%ci, #Hci, %Hciv⟩
    try wp_auto
    wp_apply wp_load_at _ _ ci hk0 $$ [Hci]
    · iexact Hci
    try wp_auto
    -- the facts of `msgs`, for the last loop
    ihave #Hv := HMsgs
    iunfold factsRO at Hv
    icases Hv with ⟨%items, #Hitems, #Hrel⟩
    ihave %Hil := ownSlice_len $$ Hitems
    ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
    wp_if_destruct
    · rw [Hciv, Hr.2.2.2.2.2.2.2.2.2] at Hif
      simp only [show (s.commitIndex[sint.nat w]! ≥ m.index) by omega, ↓reduceIte] at Ho
      ihave #Hlv := HLeaders
      iunfold leadersRO at Hlv
      icases Hlv with ⟨%ls, #Hls, %Hlrel⟩
      ihave %Hll := ownSlice_len $$ Hls
      have Hll2 := Hlrel.length_eq
      try wp_auto
      ihave IL : iprop(∃ (n : w64) (y : G.LeaderRec),
          "i" ∷ i_ptr ↦ n ∗ "l" ∷ l_ptr ↦ y ∗ "all" ∷ all_ptr ↦ true ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Leaders'.len ∧
            (s.leaders.take (sint.nat n)).all (fun l => !(l.server == m.dst && decide (l.term ≥ m.term) &&
              !s.over l.term)) = true⌝) $$ [i l all]
      · iexists _, _
        iframe
        ipureintro
        exact ⟨Int.le_refl _, Hll.2, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
      wp_for IL
      obtain ⟨hn0, hn1, hnA⟩ := Hn
      wp_if_destruct
      · have Hlt : sint.nat n < s.leaders.length := by rw [← Hll2, Hll.1]; word
        have Hlt' : sint.nat n < ls.length := by rw [Hll2]; exact Hlt
        have Hy : ls[sint.nat n]? = some ls[sint.nat n] := List.getElem?_eq_getElem Hlt'
        have hyr : leaderRel ls[sint.nat n] s.leaders[sint.nat n]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem Hlt]
          exact forall₂_getElem Hlrel _ Hlt' Hlt
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Leaders'.len from ⟨hn0, Hif⟩))]
        wp_apply wp_load_slice_index g.Leaders' (sint.Z n) ls DFrac.discard _ hn0 $$ [Hls] as -
        · isplitr
          · iexact Hls
          ipureintro; exact Hy
        try wp_auto
        have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        have hnext : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) ≤ sint.Z g.Leaders'.len := by
          constructor <;> word
        have hA := gcl_all_take_succ s.leaders (fun l => !(l.server == m.dst && decide (l.term ≥ m.term) &&
              !s.over l.term)) (sint.nat n) Hlt
        by_cases c1 : s.leaders[sint.nat n]!.server = m.dst
        case neg =>
          rw [hyr.1, Hr.2.2.1, decide_eq_false c1]; try wp_auto
          wp_for_post; iframe; iexists _, _; iframe; ipureintro
          refine ⟨hnext.1, hnext.2, ?_⟩
          have hb1 : (s.leaders[sint.nat n]!.server == m.dst) = false := beq_of_ne' c1
          rw [hn1', hA, hnA, hb1]; rfl
        rw [hyr.1, Hr.2.2.1, decide_eq_true c1]; try wp_auto
        rw [hyr.2, Hr.2.2.2.1]
        by_cases c2 : m.term ≤ s.leaders[sint.nat n]!.term
        case neg =>
          rw [decide_eq_false c2]; try wp_auto
          wp_for_post; iframe; iexists _, _; iframe; ipureintro
          refine ⟨hnext.1, hnext.2, ?_⟩
          have hb2 : decide (s.leaders[sint.nat n]!.term ≥ m.term) = false := decide_eq_false c2
          rw [hn1', hA, hnA, hb2]; simp
        rw [decide_eq_true c2]; try wp_auto
        wp_apply wp_Over p s ls[sint.nat n].Term' $$ [Hs]
        · iexact Hs
        rw [hyr.2]
        cases hov : s.over s.leaders[sint.nat n]!.term
        · -- the leader's term is not over: `all = false; break`
          try wp_auto
          wp_for_post
          have hall : s.leaders.all (fun l => !(l.server == m.dst && decide (l.term ≥ m.term) &&
              !s.over l.term)) = false := by
            rw [List.all_eq_false]
            refine ⟨_, getElem!_mem' Hlt, ?_⟩
            rw [beq_of_eq' c1, decide_eq_true c2, hov]; simp
          simp only [hall, Bool.false_eq_true, ↓reduceIte] at Ho
          try wp_auto
          simp only [pure_ok, Except.ok.injEq] at Ho
          subst Ho
          try wp_auto
          ihave IH : iprop(∃ (n : w64) (y : G.Fact),
              "i" ∷ i_ptr ↦ n ∗ "a" ∷ a_ptr ↦ y ∗
              "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Msgs'.len ∧
                (s.msgs.take (sint.nat n)).any (fun a => a.type == go!"ack" && a.src == m.src &&
                  a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) = false⌝) $$ [i a]
          · iexists _, _
            iframe
            ipureintro
            exact ⟨Int.le_refl _, Hil.2, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
          wp_for IH
          obtain ⟨hn0, hn1, hnA⟩ := Hn
          wp_if_destruct
          · have Hlt : sint.nat n < s.msgs.length := by rw [← Hl, Hil.1]; word
            ihave ⟨%y0, %Hy, #Hy0⟩ := bigSepL2_at _ items s.msgs (sint.nat n) Hlt $$ Hrel
            iunfold factRO at Hy0
            icases Hy0 with ⟨%Hyr, -⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Msgs'.len from ⟨hn0, Hif⟩))]
            wp_apply wp_load_slice_index g.Msgs' (sint.Z n) items DFrac.discard y0 hn0 $$ [Hitems] as -
            · isplitr
              · iexact Hitems
              ipureintro; exact Hy
            try wp_auto
            have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
            have hnext : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) ≤ sint.Z g.Msgs'.len := by
              constructor <;> word
            have hA := gcl_any_take_succ s.msgs (fun a => a.type == go!"ack" && a.src == m.src &&
                  a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) (sint.nat n) Hlt
            by_cases hq : (s.msgs[sint.nat n]!.type == go!"ack" && s.msgs[sint.nat n]!.src == m.src &&
                  s.msgs[sint.nat n]!.dst == m.dst && s.msgs[sint.nat n]!.term == m.term &&
                  decide (s.msgs[sint.nat n]!.index > m.index)) = true
            · have hq' := hq
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
              obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hq'
              rw [Hyr.1, decide_eq_true q1]
              try wp_auto
              rw [Hyr.2.1, Hr.2.1, decide_eq_true q2]
              try wp_auto
              rw [Hyr.2.2.1, Hr.2.2.1, decide_eq_true q3]
              try wp_auto
              rw [decide_w64_eq, Hyr.2.2.2.1, Hr.2.2.2.1, decide_eq_true q4]
              try wp_auto
              rw [Hyr.2.2.2.2.2.2.2.2.2, Hr.2.2.2.2.2.2.2.2.2, decide_eq_true q5]
              try wp_auto
              wp_for_post
              have : s.msgs.any (fun a => a.type == go!"ack" && a.src == m.src &&
                  a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) = true := by
                rw [List.any_eq_true]; exact ⟨_, getElem!_mem' Hlt, hq⟩
              rw [this]
              iapply HΦ; ipureintro; trivial
            · have hqf : (s.msgs[sint.nat n]!.type == go!"ack" && s.msgs[sint.nat n]!.src == m.src &&
                  s.msgs[sint.nat n]!.dst == m.dst && s.msgs[sint.nat n]!.term == m.term &&
                  decide (s.msgs[sint.nat n]!.index > m.index)) = false := by simpa using hq
              have hcont : (s.msgs.take (sint.nat (n + W64 1))).any (fun a => a.type == go!"ack" && a.src == m.src &&
                  a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) = false := by
                rw [hn1', hA, hnA, hqf]
              have e := s.msgs[sint.nat n]!
              by_cases c1 : s.msgs[sint.nat n]!.type = go!"ack"
              case neg =>
                rw [Hyr.1, decide_eq_false c1]; try wp_auto
                wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
              rw [Hyr.1, decide_eq_true c1]; try wp_auto
              by_cases c2 : s.msgs[sint.nat n]!.src = m.src
              case neg =>
                rw [Hyr.2.1, Hr.2.1, decide_eq_false c2]; try wp_auto
                wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
              rw [Hyr.2.1, Hr.2.1, decide_eq_true c2]; try wp_auto
              by_cases c3 : s.msgs[sint.nat n]!.dst = m.dst
              case neg =>
                rw [Hyr.2.2.1, Hr.2.2.1, decide_eq_false c3]; try wp_auto
                wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
              rw [Hyr.2.2.1, Hr.2.2.1, decide_eq_true c3]; try wp_auto
              rw [decide_w64_eq, Hyr.2.2.2.1, Hr.2.2.2.1]
              by_cases c4 : s.msgs[sint.nat n]!.term = m.term
              case neg =>
                rw [decide_eq_false c4]; try wp_auto
                wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
              rw [decide_eq_true c4]; try wp_auto
              rw [Hyr.2.2.2.2.2.2.2.2.2, Hr.2.2.2.2.2.2.2.2.2]
              by_cases c5 : m.index < s.msgs[sint.nat n]!.index
              case neg =>
                rw [decide_eq_false c5]; try wp_auto
                wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
              exfalso; apply hq; rw [c1, c2, c3, c4]; simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact c5
          · have hnl : sint.nat n = s.msgs.length := by rw [← Hl, Hil.1]; word
            rw [hnl, List.take_length] at hnA
            rw [hnA]
            try wp_auto
            iapply HΦ; ipureintro; trivial

        · try wp_auto
          wp_for_post; iframe; iexists _, _; iframe; ipureintro
          refine ⟨hnext.1, hnext.2, ?_⟩
          rw [hn1', hA, hnA, hov]; simp
      · have hnl : sint.nat n = s.leaders.length := by rw [← Hll2, Hll.1]; word
        rw [hnl, List.take_length] at hnA
        simp only [hnA, ↓reduceIte, pure_ok, Except.ok.injEq] at Ho
        subst Ho
        try wp_auto
        iapply HΦ; ipureintro; trivial
    · rw [Hciv, Hr.2.2.2.2.2.2.2.2.2] at Hif
      simp only [show ¬ (s.commitIndex[sint.nat w]! ≥ m.index) by omega, ↓reduceIte] at Ho
      simp only [pure_ok, Except.ok.injEq] at Ho
      subst Ho
      try wp_auto
      ihave IH : iprop(∃ (n : w64) (y : G.Fact),
          "i" ∷ i_ptr ↦ n ∗ "a" ∷ a_ptr ↦ y ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Msgs'.len ∧
            (s.msgs.take (sint.nat n)).any (fun a => a.type == go!"ack" && a.src == m.src &&
              a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) = false⌝) $$ [i a]
      · iexists _, _
        iframe
        ipureintro
        exact ⟨Int.le_refl _, Hil.2, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
      wp_for IH
      obtain ⟨hn0, hn1, hnA⟩ := Hn
      wp_if_destruct
      · have Hlt : sint.nat n < s.msgs.length := by rw [← Hl, Hil.1]; word
        ihave ⟨%y0, %Hy, #Hy0⟩ := bigSepL2_at _ items s.msgs (sint.nat n) Hlt $$ Hrel
        iunfold factRO at Hy0
        icases Hy0 with ⟨%Hyr, -⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Msgs'.len from ⟨hn0, Hif⟩))]
        wp_apply wp_load_slice_index g.Msgs' (sint.Z n) items DFrac.discard y0 hn0 $$ [Hitems] as -
        · isplitr
          · iexact Hitems
          ipureintro; exact Hy
        try wp_auto
        have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        have hnext : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) ≤ sint.Z g.Msgs'.len := by
          constructor <;> word
        have hA := gcl_any_take_succ s.msgs (fun a => a.type == go!"ack" && a.src == m.src &&
              a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) (sint.nat n) Hlt
        by_cases hq : (s.msgs[sint.nat n]!.type == go!"ack" && s.msgs[sint.nat n]!.src == m.src &&
              s.msgs[sint.nat n]!.dst == m.dst && s.msgs[sint.nat n]!.term == m.term &&
              decide (s.msgs[sint.nat n]!.index > m.index)) = true
        · have hq' := hq
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
          obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hq'
          rw [Hyr.1, decide_eq_true q1]
          try wp_auto
          rw [Hyr.2.1, Hr.2.1, decide_eq_true q2]
          try wp_auto
          rw [Hyr.2.2.1, Hr.2.2.1, decide_eq_true q3]
          try wp_auto
          rw [decide_w64_eq, Hyr.2.2.2.1, Hr.2.2.2.1, decide_eq_true q4]
          try wp_auto
          rw [Hyr.2.2.2.2.2.2.2.2.2, Hr.2.2.2.2.2.2.2.2.2, decide_eq_true q5]
          try wp_auto
          wp_for_post
          have : s.msgs.any (fun a => a.type == go!"ack" && a.src == m.src &&
              a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) = true := by
            rw [List.any_eq_true]; exact ⟨_, getElem!_mem' Hlt, hq⟩
          rw [this]
          iapply HΦ; ipureintro; trivial
        · have hqf : (s.msgs[sint.nat n]!.type == go!"ack" && s.msgs[sint.nat n]!.src == m.src &&
              s.msgs[sint.nat n]!.dst == m.dst && s.msgs[sint.nat n]!.term == m.term &&
              decide (s.msgs[sint.nat n]!.index > m.index)) = false := by simpa using hq
          have hcont : (s.msgs.take (sint.nat (n + W64 1))).any (fun a => a.type == go!"ack" && a.src == m.src &&
              a.dst == m.dst && a.term == m.term && decide (a.index > m.index)) = false := by
            rw [hn1', hA, hnA, hqf]
          have e := s.msgs[sint.nat n]!
          by_cases c1 : s.msgs[sint.nat n]!.type = go!"ack"
          case neg =>
            rw [Hyr.1, decide_eq_false c1]; try wp_auto
            wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
          rw [Hyr.1, decide_eq_true c1]; try wp_auto
          by_cases c2 : s.msgs[sint.nat n]!.src = m.src
          case neg =>
            rw [Hyr.2.1, Hr.2.1, decide_eq_false c2]; try wp_auto
            wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
          rw [Hyr.2.1, Hr.2.1, decide_eq_true c2]; try wp_auto
          by_cases c3 : s.msgs[sint.nat n]!.dst = m.dst
          case neg =>
            rw [Hyr.2.2.1, Hr.2.2.1, decide_eq_false c3]; try wp_auto
            wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
          rw [Hyr.2.2.1, Hr.2.2.1, decide_eq_true c3]; try wp_auto
          rw [decide_w64_eq, Hyr.2.2.2.1, Hr.2.2.2.1]
          by_cases c4 : s.msgs[sint.nat n]!.term = m.term
          case neg =>
            rw [decide_eq_false c4]; try wp_auto
            wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
          rw [decide_eq_true c4]; try wp_auto
          rw [Hyr.2.2.2.2.2.2.2.2.2, Hr.2.2.2.2.2.2.2.2.2]
          by_cases c5 : m.index < s.msgs[sint.nat n]!.index
          case neg =>
            rw [decide_eq_false c5]; try wp_auto
            wp_for_post; iframe; iexists _, _; iframe; ipureintro; exact ⟨hnext.1, hnext.2, hcont⟩
          exfalso; apply hq; rw [c1, c2, c3, c4]; simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, decide_eq_true_eq]; exact c5
      · have hnl : sint.nat n = s.msgs.length := by rw [← Hl, Hil.1]; word
        rw [hnl, List.take_length] at hnA
        rw [hnA]
        try wp_auto
        iapply HΦ; ipureintro; trivial


end proof

end HraftCheck
end EtcdGrove
end Perennial
