/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.BecomeLeader`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__BecomeLeader
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Granted
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__IsQuorum
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setStr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.leadersAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__With
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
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

theorem State.BecomeLeader.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_Granted : State.Granted.spec (GF := GF) (hG := hG))
    (wp_IsQuorum : State.IsQuorum.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG))
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_leadersAdd : leadersAdd.spec (GF := GF) (hG := hG))
    (wp_With : TermLogs.With.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG)) :
    State.BecomeLeader.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨hk0, hkn, hB⟩ := Hk
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave #Hr := strsRO_at g.Role' s.role k (by rw [HWf.len_role]; exact ⟨hk0, hkn⟩) $$ HRole
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w, #Hw, %Hwv⟩
  icases logsRO_at g.Log' s.log k (by rw [HWf.len_log]; exact ⟨hk0, hkn⟩) $$ HLog with ⟨%v, #Hv, #Hvl⟩
  have hgl : ((s.granted (sint.nat k)).length : Int) < 2 ^ 61 := by
    have h1 := State.granted_length_le s hkN
    have h2 := hB.cfg
    unfold Config.Bounded at h2; rw [numBound_eq] at h2; omega
  try wp_auto
  wp_apply wp_load_at g.Role' k _ hk0 $$ [Hr]
  · iexact Hr
  try iintro -
  try wp_auto
  wp_if_destruct
  · have hrole := Hif
    wp_apply wp_Granted p s k $$ [Hs] as %gs #Hgs
    · iframe Hs; ipureintro; exact ⟨hk0, hkn, hB.cfg⟩
    try wp_auto
    wp_apply wp_IsQuorum p s gs _ $$ [Hs Hgs]
    · iframe Hs Hgs; ipureintro; have hgl2 : ((s.granted (sint.nat k)).length : Int) < 2 ^ 62 := by omega
      exact hgl2
    cases hm : s.isQuorum (s.granted (sint.nat k))
    · try iintro -
      try wp_auto
      iapply HΦ
      unfold State.becomeLeader
      rw [show (s.role[sint.nat k]! != candidate) = false by unfold candidate; simpa using hrole]
      simp only [Bool.false_eq_true, ↓reduceIte, hm, Bool.not_false]
      simp only [succOwn]; ipureintro; trivial
    · try iintro -
      try wp_auto
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      wp_apply wp_setStr g.Role' s.role k go!"leader" $$ [HRole] as %u1 #Hu1
      · iframe HRole; ipureintro; rw [HWf.len_role]; exact hkn
      try wp_auto
      wp_apply wp_set_role q s u1 (setStr s.role (sint.Z k) go!"leader") (by unfold setStr; rw [setAt_length, HWf.len_role]) $$ [Hq Hu1] as Hq
      · iframe Hq Hu1
      try wp_auto
      wp_apply wp_name p s k $$ [Hs]
      · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
      · iexact Hw
      try iintro -
      try wp_auto
      wp_apply wp_leadersAdd g.Leaders' s.leaders _ ({ server := s.name (sint.nat k), term := s.currentTerm[sint.nat k]! } : LeaderRec) $$ [HLeaders] as %u2 #Hu2
      · iframe HLeaders; ipureintro
        refine ⟨⟨rfl, Hwv⟩, hB.leaders_len⟩
      try wp_auto
      wp_apply wp_set_leaders q ({ s with role := setStr s.role (sint.Z k) go!"leader" }) u2 _ $$ [Hq Hu2] as Hq
      · iframe Hq Hu2
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
      · iexact Hw
      try iintro -
      try wp_auto
      wp_apply wp_load_at g.Log' k v hk0 $$ [Hv]
      · iexact Hv
      try iintro -
      try wp_auto
      rw [github_com.hashicorp.raft.examples.antithesis.check.TermLogs.TypeAssumptions.ptr_With_unfold.method_unfold]
      try wp_auto
      wp_apply wp_With g.LedLog' s.ledLog w v _ $$ [HLedLog Hvl] as %u3 #Hu3
      · iframe HLedLog Hvl; ipureintro; exact hB.ledLog_len
      try wp_auto
      wp_apply wp_set_ledLog q ({ s with role := setStr s.role (sint.Z k) go!"leader", leaders := leadersAdd s.leaders { server := s.name (sint.nat k), term := s.currentTerm[sint.nat k]! } }) u3 _ $$ [Hq Hu3] as Hq
      · iframe Hq Hu3
      try wp_auto
      wp_apply wp_setBool g.Transfer' s.transfer k false $$ [HTransfer] as %u4 #Hu4
      · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact hkn
      try wp_auto
      wp_apply wp_set_transfer q ({ s with role := setStr s.role (sint.Z k) go!"leader", leaders := leadersAdd s.leaders { server := s.name (sint.nat k), term := s.currentTerm[sint.nat k]! }, ledLog := s.ledLog.with (sint.Z w) (s.log[sint.nat k]!) }) u4 (setBool s.transfer (sint.Z k) false) (by unfold setBool; rw [setAt_length, HWf.len_transfer]) $$ [Hq Hu4] as Hq
      · iframe Hq Hu4
      try wp_auto
      iapply HΦ
      unfold State.becomeLeader
      rw [show (s.role[sint.nat k]! != candidate) = false by unfold candidate; simpa using hrole]
      simp only [Bool.false_eq_true, ↓reduceIte, hm, Bool.not_true]
      rw [hk, ← Hwv]
      simp only [succOwn]
      unfold leader
      iframe Hq
  · have hrole := Hif
    try wp_auto
    iapply HΦ
    unfold State.becomeLeader
    rw [show (s.role[sint.nat k]! != candidate) = true by unfold candidate; simpa using hrole]
    simp only [↓reduceIte]
    simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
