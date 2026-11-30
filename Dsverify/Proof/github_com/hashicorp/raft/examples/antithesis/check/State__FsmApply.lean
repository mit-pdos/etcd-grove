/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.FsmApply`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__FsmApply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LateApply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__entry
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Skipped
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__commit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SeeCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws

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

theorem State.FsmApply.wp_proof (wp_Has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_LateApply : State.LateApply.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_index : Event.index.spec (GF := GF) (hG := hG))
    (wp_entry : Event.entry.spec (GF := GF) (hG := hG))
    (wp_At : At.spec (GF := GF) (hG := hG))
    (wp_Skipped : State.Skipped.spec (GF := GF) (hG := hG))
    (wp_commit : Event.commit.spec (GF := GF) (hG := hG))
    (wp_SeeCommit : State.SeeCommit.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG)) :
    State.FsmApply.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hr⟩
  obtain ⟨hbf, hr⟩ := Hr
  have hbd := hbf.bounded
  have hnums := hbf.nums
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.fsmApply at hr
  wp_auto
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
  try wp_auto
  wp_apply wp_Has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  cases hrd : s.ready.has n
  · simp only [hrd, pure_ok, andM_ok_false, Bool.false_eq_true, ite_false, ok_bind, Bool.not_false, ite_true] at hr
    simp at hr; subst hr
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_Has g.Ready' s.ready n $$ [HReady]
    · iexact HReady
    rw [hrd]
    try wp_auto
    iapply HΦ; simp only [succOwn]; iempintro
  simp only [hrd, pure_ok, andM_ok_true] at hr
  cases hk : s.idx n with
  | error _ => simp [hk] at hr
  | ok k =>
  cases hla : s.lateApply k ev with
  | error _ => simp [hk, hla] at hr
  | ok la =>
  simp only [hk, hla, ok_bind] at hr
  try wp_auto
  wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
  · iframe Hs; ipureintro; exact hk
  obtain ⟨hwk, hkl⟩ := Hwk
  have hk0 : 0 ≤ sint.Z wk := by omega
  have hkn : sint.nat wk = k := by have := hwk; word
  subst hkn
  have hkb : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨hk0, by omega⟩
  try wp_auto
  wp_apply wp_LateApply p s wk e ev la $$ [Hs He]
  · iframe Hs He; ipureintro; exact ⟨hkb.1, hkb.2, hla⟩
  cases la
  rotate_left
  · simp only [ite_true] at hr; simp at hr; subst hr
    try wp_auto
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    try wp_auto
    iapply HΦ; simp only [succOwn]; iframe Hq
  simp only [Bool.false_eq_true, ite_false, hrd, Bool.not_true] at hr
  try wp_auto
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
  try wp_auto
  wp_apply wp_Has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  rw [hrd]
  try wp_auto
  wp_apply wp_idx p s n (sint.nat wk) $$ [Hs] as %wk2 %Hwk2
  · iframe Hs; ipureintro; exact hk
  have hw2 : wk = wk2 := by rw [sint_eq_iff, Hwk2.1, ← hwk]
  subst hw2
  cases hq : ev.index_ with
  | error _ => simp [hq] at hr
  | ok q =>
  simp only [hq, ok_bind] at hr
  have hqok : numOk q := by have := hnums.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold Event.index_ at hq; obtain ⟨_, _, hq⟩ := bind_ok hq; cases hq; exact this
  try wp_auto
  wp_apply wp_index e ev q $$ [He] as %wq %Hwq
  · iframe He; ipureintro; exact hq
  icases intsRO_at g.LastApplied' s.lastApplied wk (by rw [HWf.len_lastApplied]; exact hkb) $$ HLastApplied with ⟨%wla, #Hwla, %Hwlav⟩
  icases logsRO_at g.Log' s.log wk (by rw [HWf.len_log]; exact hkb) $$ HLog with ⟨%vl, #Hvl, #Hvll⟩
  ihave %Hvllen := logRO_len vl _ $$ Hvll
  try wp_auto
  wp_apply wp_load_at g.LastApplied' wk wla hk0 $$ [Hwla]
  · iexact Hwla
  try iintro -
  try wp_auto
  generalize hLA : s.lastApplied[sint.nat wk]! = la at hr Hwlav
  generalize hLG : s.log[sint.nat wk]! = lg at hr Hvllen
  wp_if_destruct
  · have hc1 : la < q := by rw [← Hwlav, ← Hwq]; exact Hif
    try wp_auto
    wp_apply wp_load_at g.Log' wk vl hk0 $$ [Hvl]
    · iexact Hvl
    try iintro -
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hc2 : ¬ q ≤ (lg.length : Int) := by rw [← Hvllen, ← Hwq]; exact Hif
      simp [hc1, hc2] at hr; subst hr
      try wp_auto
      iapply HΦ; simp only [succOwn]; ipureintro; trivial
    have hc2 : q ≤ (lg.length : Int) := by rw [← Hvllen, ← Hwq]; exact Hif
    rw [show (!decide (q > la ∧ q ≤ (lg.length : Int))) = false by simp only [Bool.not_eq_false', decide_eq_true_eq]; exact ⟨hc1, hc2⟩] at hr
    simp only [Bool.false_eq_true, ite_false] at hr
    try wp_auto
    cases hen : ev.entry_ with
    | error _ => simp [hen] at hr
    | ok en =>
    simp only [hen, ok_bind] at hr
    wp_apply wp_entry e ev en $$ [He] as %ge %Hge
    · iframe He; ipureintro; exact hen
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hc3 : (en.type != go!"command") = true := by rw [← Hge.2.1]; simpa using Hif
      simp [hc3] at hr; subst hr
      try wp_auto
      iapply HΦ; simp only [succOwn]; ipureintro; trivial
    have hc3 : (en.type != go!"command") = false := by rw [← Hge.2.1]; simp; first | rfl | exact Hif
    simp only [hc3, Bool.false_eq_true, ite_false] at hr
    cases hat : atE lg q with
    | error _ => simp [hat] at hr
    | ok x =>
    simp only [hat, hen, ok_bind] at hr
    try wp_auto
    wp_apply wp_load_at g.Log' wk vl hk0 $$ [Hvl]
    · iexact Hvl
    try iintro -
    try wp_auto
    wp_apply wp_At vl _ wq x $$ [Hvll] as %gx %Hgx
    · iframe Hvll; ipureintro; rw [Hwq]; first | exact hat | (rw [hLG]; exact hat)
    try wp_auto
    wp_apply wp_entry e ev en $$ [He] as %ge2 %Hge2
    · iframe He; ipureintro; exact hen
    try wp_auto
    have hiff := entryRel_fields_iff Hgx Hge2
    wp_if_destruct
    · try wp_auto
      wp_if_destruct
      · try wp_auto
        wp_if_destruct
        · -- equal entries
          have hxe : x = en := hiff.2 ⟨by assumption, by assumption, by simpa [intoVal_eq_iff] using Hif⟩
          simp only [hxe, bne_self_eq_false, Bool.false_eq_true, ite_false] at hr
          cases hsk : s.skipped (sint.nat wk) q with
          | error _ => simp [hsk] at hr
          | ok sk =>
          simp only [hsk, ok_bind] at hr
          try wp_auto
          wp_apply wp_Skipped p s wk wq sk $$ [Hs]
          · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, hbd, by rw [Hwq]; exact bigOk_of_numOk hqok, by rw [Hwq]; exact hsk⟩
          cases sk
          rotate_left
          · simp only [ite_true] at hr
            simp at hr; subst hr
            try wp_auto
            iapply HΦ; simp only [succOwn]; ipureintro; trivial
          simp only [Bool.false_eq_true, ite_false] at hr
          try wp_auto
          wp_apply wp_clone p s $$ [Hs] as %q0 Hq0
          · iexact Hs
          try wp_auto
          cases hcm : ev.commit_ with
          | error _ => simp [hcm] at hr
          | ok cm =>
          simp only [hcm, ok_bind] at hr
          wp_apply wp_commit e ev cm $$ [He] as %wcm %Hwcm
          · iframe He; ipureintro; exact hcm
          try wp_auto
          cases hsc : s.seeCommit s (sint.nat wk) cm with
          | error _ => simp [hsc] at hr
          | ok o' =>
          simp only [hsc, ok_bind] at hr
          wp_apply wp_SeeCommit p s q0 s wk wcm o' $$ [Hs Hq0] as %q1 %ok1 Hq1
          · iframe Hs Hq0; ipureintro; exact ⟨hkb.1, hkb.2, rfl, hbd, by rw [Hwcm]; exact hsc⟩
          try wp_auto
          cases o' with
          | none =>
            simp only [succOwn]
            icases Hq1 with %hok
            subst hok
            simp at hr; subst hr
            try wp_auto
            iapply HΦ; simp only [succOwn]; ipureintro; trivial
          | some ns =>
            simp only [succOwn]
            icases Hq1 with ⟨%hok, Hq1⟩
            subst hok
            have hcfg : ns.cfg = s.cfg := State.seeCommit_cfg hsc
            iunfold stateOwn at Hq1
            icases Hq1 with ⟨%gn, Hpn, #Hfn⟩
            ihave ⟨#HnCI, %HnWf⟩ := stateFields_commitIndex gn ns $$ Hfn
            icases intsRO_at gn.CommitIndex' ns.commitIndex wk (by rw [HnWf.len_commitIndex, hcfg]; exact hkb) $$ HnCI with ⟨%wci, #Hwci, %Hwciv⟩
            try wp_auto
            simp only at hr
            generalize hCI : ns.commitIndex[sint.nat wk]! = ci at hr Hwciv
            wp_apply wp_load_at gn.CommitIndex' wk wci hk0 $$ [Hwci]
            · iexact Hwci
            try iintro -
            try wp_auto
            wp_if_destruct
            · have hc5 : q ≤ ci := by rw [← Hwciv, ← Hwq]; exact Hif
              rw [if_neg (by simp [hc5])] at hr
              injection hr with hr; subst hr
              try wp_auto
              wp_apply wp_setInt g.LastApplied' s.lastApplied wk wq $$ [HLastApplied] as %x_la #Hx_la
              · iframe HLastApplied; ipureintro; rw [HWf.len_lastApplied]; exact hkb.2
              try wp_auto
              have hk' : ¬ sint.Z wk < 0 := by omega
              have hlen : (setInt s.lastApplied (sint.Z wk) (sint.Z wq)).length = ns.cfg.server.length := by
                unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_lastApplied, hcfg]
              ihave Hfn' := stateFields_with_lastApplied gn ns x_la _ hlen $$ [Hfn Hx_la]
              · iframe Hfn Hx_la
              iapply HΦ; simp only [succOwn]
              have hkk : ((sint.nat wk : Nat) : Int) = sint.Z wk := by word
              rw [hkk, Hwq]
              isplitr
              · ipureintro; trivial
              iunfold stateOwn
              iexists _
              iframe Hpn
              rw [← Hwq]
              iexact Hfn'
            · have hc5 : ¬ q ≤ ci := by rw [← Hwciv, ← Hwq]; exact Hif
              rw [if_pos (by simp [hc5])] at hr
              injection hr with hr; subst hr
              try wp_auto
              iapply HΦ; simp only [succOwn]; ipureintro; trivial
        · have hne : x ≠ en := fun h => Hif (by simp [(hiff.1 h).2.2])
          simp [hne] at hr; subst hr
          try wp_auto
          iapply HΦ; simp only [succOwn]; ipureintro; trivial
      · have hne : x ≠ en := fun h => Hif (hiff.1 h).2.1
        simp [hne] at hr; subst hr
        try wp_auto
        iapply HΦ; simp only [succOwn]; ipureintro; trivial
    · have hne : x ≠ en := fun h => Hif (hiff.1 h).1
      simp [hne] at hr; subst hr
      try wp_auto
      iapply HΦ; simp only [succOwn]; ipureintro; trivial
  · have hc1 : ¬ la < q := by rw [← Hwlav, ← Hwq]; exact Hif
    simp [hc1] at hr; subst hr
    try wp_auto
    iapply HΦ; simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
