/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.FirstDiff`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__FirstDiff
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

/-- `FirstDiff`'s inner predicate at `x` (B 515's `\A`). -/
def fdAll (l es : List Entry) (x : Int) : EvalM Bool :=
  andM (pure (decide (x ≤ l.length))) (do pure ((← atE l x).term == (← atE es x).term))

/-- `FirstDiff`'s predicate at `q` (B 513-515). -/
def fdPred (l es : List Entry) (q : Int) : EvalM Bool := do
  let p1 ← orM (pure (q == es.length + 1)) <| orM (pure (decide (q > l.length)))
    (do pure ((← atE l q).term != (← atE es q).term))
  if !p1 then return false
  allM (intRange 1 (q - 1)) (fdAll l es)

theorem State.firstDiff_eq (s : State) (k : Nat) (m : Fact) :
    s.firstDiff k m = (do
      match ← firstM (intRange 1 (m.entries.length + 1)) (fdPred (s.log[k]!) m.entries) with
      | some q => pure q
      | none => evalError "CHOOSE with no element satisfying it (FirstDiff)") := rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem State.FirstDiff.wp_proof (wp_At : At.spec (GF := GF) (hG := hG)) :
    State.FirstDiff.spec (GF := GF) (hG := hG) := by
  intro p s k gm m x
  wp_start as ⟨#Hs, #Hm, %H⟩
  obtain ⟨Hk0, Hk1, HL, hr⟩ := H
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  icases logsRO_at g.Log' s.log k ⟨Hk0, by rw [HWf.len_log]; exact Hk1⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  ihave %Hvl := logRO_len v _ $$ Hv
  iunfold factRO at Hm
  icases Hm with ⟨%Hmf, #Hme⟩
  ihave %Hml := logRO_len _ _ $$ Hme
  rw [State.firstDiff_eq] at hr
  obtain ⟨r, hr1, hr2⟩ := bind_ok hr
  cases r with
  | none => simp at hr2
  | some q0 =>
  simp only [pure_ok] at hr2
  injection hr2 with hr2
  subst hr2
  generalize hl : s.log[sint.nat k]! = l at hr1 Hvl
  generalize hes : m.entries = es at hr1 Hml HL
  have HL' : (es.length : Int) < 2 ^ 61 := by rw [← numBound_eq]; exact HL
  have hlen1 : sint.Z (gm.Entries'.len + W64 1) = (es.length : Int) + 1 := by
    rw [sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega), Hml, sint_one]
  wp_auto
  wp_apply wp_load_at _ _ v Hk0 $$ [Hva]
  · iexact Hva
  try iintro -
  try wp_auto
  ihave IH : iprop(∃ (qv : w64), "q" ∷ q_ptr ↦ qv ∗
      "%Hq" ∷ ⌜1 ≤ sint.Z qv ∧ sint.Z qv ≤ (es.length : Int) + 2 ∧
        firstM (intRange (sint.Z qv) (es.length + 1)) (fdPred l es) = .ok (some q0)⌝) $$ [q]
  · iexists _
    iframe
    ipureintro
    exact ⟨by rw [sint_one]; omega, by rw [sint_one]; omega, hr1⟩
  wp_for IH
  obtain ⟨hq1, hq2, hqb⟩ := Hq
  wp_if_destruct
  · have hle : sint.Z qv ≤ (es.length : Int) + 1 := by rw [← hlen1]; exact Hif
    rw [intRange_cons hle] at hqb
    unfold firstM at hqb
    obtain ⟨c, hc, hqb⟩ := bind_ok hqb
    unfold fdPred at hc
    obtain ⟨p1, hp1, hc⟩ := bind_ok hc
    by_cases hA : qv = gm.Entries'.len + W64 1
    · have hqZ : sint.Z qv = (es.length : Int) + 1 := by rw [hA, hlen1]
      rw [show (sint.Z qv == (es.length : Int) + 1) = true from by simp [hqZ]] at hp1
      simp only [pure_ok, orM_ok_true] at hp1
      cases hp1
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hc
      rw [decide_eq_true hA]
      try wp_auto
      ihave IH2 : iprop(∃ (xv : w64), "x" ∷ x_ptr ↦ xv ∗
          "%Hx" ∷ ⌜1 ≤ sint.Z xv ∧ sint.Z xv ≤ sint.Z qv ∧
            allM (intRange (sint.Z xv) (sint.Z qv - 1)) (fdAll l es) = .ok c⌝) $$ [x]
      · iexists _
        iframe
        ipureintro
        exact ⟨by rw [sint_one]; omega, by rw [sint_one]; omega, by rw [sint_one]; exact hc⟩
      wp_for IH2
      obtain ⟨hx1, hx2, hxc⟩ := Hx
      have hqm1 : sint.Z (qv - W64 1) = sint.Z qv - 1 := sint_sub_one (by omega)
      wp_if_destruct
      · have hxle : sint.Z xv ≤ sint.Z qv - 1 := by rw [← hqm1]; exact Hif
        rw [intRange_cons hxle] at hxc
        unfold allM at hxc
        obtain ⟨d, hd, hxc⟩ := bind_ok hxc
        unfold fdAll at hd
        try wp_auto
        by_cases hxl : sint.Z xv ≤ (l.length : Int)
        · rw [decide_eq_true hxl] at hd
          simp only [pure_ok, andM_ok_true] at hd
          obtain ⟨e1, he1, hd⟩ := bind_ok hd
          obtain ⟨e2, he2, hd⟩ := bind_ok hd
          injection hd with hd
          subst hd
          rw [decide_eq_true (show sint.Z xv ≤ sint.Z v.len by rw [Hvl]; exact hxl)]
          try wp_auto
          wp_apply wp_At v l xv e1 $$ [Hv] as %g1 %Hg1
          · iframe Hv; ipureintro; exact he1
          try wp_auto
          wp_apply wp_At gm.Entries' es xv e2 $$ [Hme] as %g2 %Hg2
          · iframe Hme; ipureintro; exact he2
          try wp_auto
          by_cases ht : e1.term = e2.term
          · have hgt : g1.Term' = g2.Term' := by rw [sint_eq_iff, Hg1.1, Hg2.1]; exact ht
            rw [decide_eq_true hgt]
            rw [show (e1.term == e2.term) = true from by simp [ht]] at hxc
            simp only [ite_true] at hxc
            try wp_auto
            wp_for_post
            iframe
            iexists _
            iframe
            ipureintro
            have hx' : sint.Z (xv + W64 1) = sint.Z xv + 1 := sint_add_one (by omega)
            rw [hx']
            exact ⟨by omega, by omega, hxc⟩
          · have hgt : ¬ g1.Term' = g2.Term' := by intro h; apply ht; rw [← Hg1.1, ← Hg2.1, h]
            rw [decide_eq_false hgt]
            rw [show (e1.term == e2.term) = false from by simp [ht]] at hxc
            simp only [Bool.false_eq_true, ite_false, pure_ok] at hxc
            cases hxc
            try wp_auto
            wp_for_post
            try wp_auto
            simp only [Bool.false_eq_true, ite_false] at hqb
            wp_for_post
            iframe
            iexists _
            iframe
            ipureintro
            have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
            rw [hq']
            exact ⟨by omega, by omega, hqb⟩
        · rw [decide_eq_false hxl] at hd
          simp only [pure_ok, andM_ok_false] at hd
          cases hd
          simp only [Bool.false_eq_true, ite_false, pure_ok] at hxc
          cases hxc
          rw [decide_eq_false (show ¬ sint.Z xv ≤ sint.Z v.len by rw [Hvl]; exact hxl)]
          try wp_auto
          wp_for_post
          try wp_auto
          simp only [Bool.false_eq_true, ite_false] at hqb
          wp_for_post
          iframe
          iexists _
          iframe
          ipureintro
          have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
          rw [hq']
          exact ⟨by omega, by omega, hqb⟩
      · have hxlt : sint.Z qv - 1 < sint.Z xv := by rw [← hqm1]; omega
        rw [intRange_nil hxlt] at hxc
        unfold allM at hxc
        cases hxc
        simp only [ite_true, pure_ok] at hqb
        cases hqb
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ
        ipureintro
        rfl
    · have hqZ : sint.Z qv ≠ (es.length : Int) + 1 := by intro h; apply hA; rw [sint_eq_iff, hlen1]; exact h
      rw [show (sint.Z qv == (es.length : Int) + 1) = false from by simp [hqZ]] at hp1
      simp only [pure_ok, orM_ok_false] at hp1
      wp_if_destruct
      · first | exact absurd Hif hA | exact absurd rfl hA
      wp_if_destruct
      · have hB : sint.Z qv > (l.length : Int) := by rw [← Hvl]; exact Hif
        rw [decide_eq_true hB] at hp1
        simp only [orM_ok_true] at hp1
        cases hp1
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hc
        try wp_auto
        ihave IH2 : iprop(∃ (xv : w64), "x" ∷ x_ptr ↦ xv ∗
            "%Hx" ∷ ⌜1 ≤ sint.Z xv ∧ sint.Z xv ≤ sint.Z qv ∧
              allM (intRange (sint.Z xv) (sint.Z qv - 1)) (fdAll l es) = .ok c⌝) $$ [x]
        · iexists _
          iframe
          ipureintro
          exact ⟨by rw [sint_one]; omega, by rw [sint_one]; omega, by rw [sint_one]; exact hc⟩
        wp_for IH2
        obtain ⟨hx1, hx2, hxc⟩ := Hx
        have hqm1 : sint.Z (qv - W64 1) = sint.Z qv - 1 := sint_sub_one (by omega)
        wp_if_destruct
        · have hxle : sint.Z xv ≤ sint.Z qv - 1 := by rw [← hqm1]; exact Hif
          rw [intRange_cons hxle] at hxc
          unfold allM at hxc
          obtain ⟨d, hd, hxc⟩ := bind_ok hxc
          unfold fdAll at hd
          try wp_auto
          by_cases hxl : sint.Z xv ≤ (l.length : Int)
          · rw [decide_eq_true hxl] at hd
            simp only [pure_ok, andM_ok_true] at hd
            obtain ⟨e1, he1, hd⟩ := bind_ok hd
            obtain ⟨e2, he2, hd⟩ := bind_ok hd
            injection hd with hd
            subst hd
            rw [decide_eq_true (show sint.Z xv ≤ sint.Z v.len by rw [Hvl]; exact hxl)]
            try wp_auto
            wp_apply wp_At v l xv e1 $$ [Hv] as %g1 %Hg1
            · iframe Hv; ipureintro; exact he1
            try wp_auto
            wp_apply wp_At gm.Entries' es xv e2 $$ [Hme] as %g2 %Hg2
            · iframe Hme; ipureintro; exact he2
            try wp_auto
            by_cases ht : e1.term = e2.term
            · have hgt : g1.Term' = g2.Term' := by rw [sint_eq_iff, Hg1.1, Hg2.1]; exact ht
              rw [decide_eq_true hgt]
              rw [show (e1.term == e2.term) = true from by simp [ht]] at hxc
              simp only [ite_true] at hxc
              try wp_auto
              wp_for_post
              iframe
              iexists _
              iframe
              ipureintro
              have hx' : sint.Z (xv + W64 1) = sint.Z xv + 1 := sint_add_one (by omega)
              rw [hx']
              exact ⟨by omega, by omega, hxc⟩
            · have hgt : ¬ g1.Term' = g2.Term' := by intro h; apply ht; rw [← Hg1.1, ← Hg2.1, h]
              rw [decide_eq_false hgt]
              rw [show (e1.term == e2.term) = false from by simp [ht]] at hxc
              simp only [Bool.false_eq_true, ite_false, pure_ok] at hxc
              cases hxc
              try wp_auto
              wp_for_post
              try wp_auto
              simp only [Bool.false_eq_true, ite_false] at hqb
              wp_for_post
              iframe
              iexists _
              iframe
              ipureintro
              have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
              rw [hq']
              exact ⟨by omega, by omega, hqb⟩
          · rw [decide_eq_false hxl] at hd
            simp only [pure_ok, andM_ok_false] at hd
            cases hd
            simp only [Bool.false_eq_true, ite_false, pure_ok] at hxc
            cases hxc
            rw [decide_eq_false (show ¬ sint.Z xv ≤ sint.Z v.len by rw [Hvl]; exact hxl)]
            try wp_auto
            wp_for_post
            try wp_auto
            simp only [Bool.false_eq_true, ite_false] at hqb
            wp_for_post
            iframe
            iexists _
            iframe
            ipureintro
            have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
            rw [hq']
            exact ⟨by omega, by omega, hqb⟩
        · have hxlt : sint.Z qv - 1 < sint.Z xv := by rw [← hqm1]; omega
          rw [intRange_nil hxlt] at hxc
          unfold allM at hxc
          cases hxc
          simp only [ite_true, pure_ok] at hqb
          cases hqb
          try wp_auto
          wp_for_post
          try wp_auto
          iapply HΦ
          ipureintro
          rfl
      · have hB : ¬ sint.Z qv > (l.length : Int) := by rw [← Hvl]; exact Hif
        rw [decide_eq_false hB] at hp1
        simp only [orM_ok_false] at hp1
        obtain ⟨e1, he1, hp1⟩ := bind_ok hp1
        obtain ⟨e2, he2, hp1⟩ := bind_ok hp1
        injection hp1 with hp1
        subst hp1
        try wp_auto
        wp_apply wp_At v l qv e1 $$ [Hv] as %g1 %Hg1
        · iframe Hv; ipureintro; exact he1
        try wp_auto
        wp_apply wp_At gm.Entries' es qv e2 $$ [Hme] as %g2 %Hg2
        · iframe Hme; ipureintro; exact he2
        try wp_auto
        wp_if_destruct
        · have hgt : g1.Term' = g2.Term' := by simpa using Hif
          have ht : e1.term = e2.term := by rw [← Hg1.1, ← Hg2.1, hgt]
          rw [show (e1.term != e2.term) = false from by simp [ht]] at hc
          simp only [Bool.not_false, ite_true, pure_ok] at hc
          cases hc
          simp only [Bool.false_eq_true, ite_false] at hqb
          try wp_auto
          wp_for_post
          iframe
          iexists _
          iframe
          ipureintro
          have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
          rw [hq']
          exact ⟨by omega, by omega, hqb⟩
        · have hgt : ¬ g1.Term' = g2.Term' := by simpa using Hif
          have ht : ¬ e1.term = e2.term := by intro h; apply hgt; rw [sint_eq_iff, Hg1.1, Hg2.1]; exact h
          rw [show (e1.term != e2.term) = true from by simp [ht]] at hc
          simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hc
          try wp_auto
          ihave IH2 : iprop(∃ (xv : w64), "x" ∷ x_ptr ↦ xv ∗
              "%Hx" ∷ ⌜1 ≤ sint.Z xv ∧ sint.Z xv ≤ sint.Z qv ∧
                allM (intRange (sint.Z xv) (sint.Z qv - 1)) (fdAll l es) = .ok c⌝) $$ [x]
          · iexists _
            iframe
            ipureintro
            exact ⟨by rw [sint_one]; omega, by rw [sint_one]; omega, by rw [sint_one]; exact hc⟩
          wp_for IH2
          obtain ⟨hx1, hx2, hxc⟩ := Hx
          have hqm1 : sint.Z (qv - W64 1) = sint.Z qv - 1 := sint_sub_one (by omega)
          wp_if_destruct
          · have hxle : sint.Z xv ≤ sint.Z qv - 1 := by rw [← hqm1]; exact Hif
            rw [intRange_cons hxle] at hxc
            unfold allM at hxc
            obtain ⟨d, hd, hxc⟩ := bind_ok hxc
            unfold fdAll at hd
            try wp_auto
            by_cases hxl : sint.Z xv ≤ (l.length : Int)
            · rw [decide_eq_true hxl] at hd
              simp only [pure_ok, andM_ok_true] at hd
              obtain ⟨e1, he1, hd⟩ := bind_ok hd
              obtain ⟨e2, he2, hd⟩ := bind_ok hd
              injection hd with hd
              subst hd
              rw [decide_eq_true (show sint.Z xv ≤ sint.Z v.len by rw [Hvl]; exact hxl)]
              try wp_auto
              wp_apply wp_At v l xv e1 $$ [Hv] as %g1 %Hg1
              · iframe Hv; ipureintro; exact he1
              try wp_auto
              wp_apply wp_At gm.Entries' es xv e2 $$ [Hme] as %g2 %Hg2
              · iframe Hme; ipureintro; exact he2
              try wp_auto
              by_cases ht : e1.term = e2.term
              · have hgt : g1.Term' = g2.Term' := by rw [sint_eq_iff, Hg1.1, Hg2.1]; exact ht
                rw [decide_eq_true hgt]
                rw [show (e1.term == e2.term) = true from by simp [ht]] at hxc
                simp only [ite_true] at hxc
                try wp_auto
                wp_for_post
                iframe
                iexists _
                iframe
                ipureintro
                have hx' : sint.Z (xv + W64 1) = sint.Z xv + 1 := sint_add_one (by omega)
                rw [hx']
                exact ⟨by omega, by omega, hxc⟩
              · have hgt : ¬ g1.Term' = g2.Term' := by intro h; apply ht; rw [← Hg1.1, ← Hg2.1, h]
                rw [decide_eq_false hgt]
                rw [show (e1.term == e2.term) = false from by simp [ht]] at hxc
                simp only [Bool.false_eq_true, ite_false, pure_ok] at hxc
                cases hxc
                try wp_auto
                wp_for_post
                try wp_auto
                simp only [Bool.false_eq_true, ite_false] at hqb
                wp_for_post
                iframe
                iexists _
                iframe
                ipureintro
                have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
                rw [hq']
                exact ⟨by omega, by omega, hqb⟩
            · rw [decide_eq_false hxl] at hd
              simp only [pure_ok, andM_ok_false] at hd
              cases hd
              simp only [Bool.false_eq_true, ite_false, pure_ok] at hxc
              cases hxc
              rw [decide_eq_false (show ¬ sint.Z xv ≤ sint.Z v.len by rw [Hvl]; exact hxl)]
              try wp_auto
              wp_for_post
              try wp_auto
              simp only [Bool.false_eq_true, ite_false] at hqb
              wp_for_post
              iframe
              iexists _
              iframe
              ipureintro
              have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := sint_add_one (by omega)
              rw [hq']
              exact ⟨by omega, by omega, hqb⟩
          · have hxlt : sint.Z qv - 1 < sint.Z xv := by rw [← hqm1]; omega
            rw [intRange_nil hxlt] at hxc
            unfold allM at hxc
            cases hxc
            simp only [ite_true, pure_ok] at hqb
            cases hqb
            try wp_auto
            wp_for_post
            try wp_auto
            iapply HΦ
            ipureintro
            rfl
  · have hlt : (es.length : Int) + 1 < sint.Z qv := by rw [← hlen1]; omega
    rw [intRange_nil hlt] at hqb
    unfold firstM at hqb
    cases hqb

end proof

end HraftCheck
end EtcdGrove
end Perennial
