/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.Restart`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Restart
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setStr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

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

theorem State.Restart.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG)) :
    State.Restart.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hk⟩
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  wp_auto
  wp_apply wp_clone p s $$ [Hs] as %q Hq
  · iexact Hs
  try wp_auto
  wp_apply wp_setStr g.Role' s.role k go!"follower" $$ [HRole] as %r #Hr
  · iframe HRole; ipureintro; rw [HWf.len_role]; exact Hk.2
  try wp_auto
  wp_apply wp_set_role q s r (setStr s.role (sint.Z k) go!"follower") (by unfold setStr setAt; rw [ite_eq_right hk', List.length_set, HWf.len_role]) $$ [Hq Hr] as Hq
  · iframe Hq Hr
  try wp_auto
  wp_apply wp_setInt g.CommitIndex' s.commitIndex k (W64 0) $$ [HCommitIndex] as %c #Hc
  · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk.2
  try wp_auto
  wp_apply wp_set_commitIndex q ({ s with role := setStr s.role (sint.Z k) go!"follower"}) c
    (setInt s.commitIndex (sint.Z k) (sint.Z (W64 0))) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_commitIndex]) $$ [Hq Hc] as Hq
  · iframe Hq Hc
  try wp_auto
  icases logsRO_at g.Snap' s.snap k (by rw [HWf.len_snap]; exact Hk) $$ HSnap with ⟨%v, #Hv, #Hvl⟩
  wp_apply wp_load_at g.Snap' k v Hk.1 $$ [Hv]
  · iexact Hv
  ihave %Hvlen := logRO_len v _ $$ Hvl
  try wp_auto
  wp_apply wp_setInt g.LastApplied' s.lastApplied k v.len $$ [HLastApplied] as %a #Ha
  · iframe HLastApplied; ipureintro; rw [HWf.len_lastApplied]; exact Hk.2
  try wp_auto
  wp_apply wp_set_lastApplied q ({ s with role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0))}) a
    (setInt s.lastApplied (sint.Z k) (sint.Z v.len)) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_lastApplied]) $$ [Hq Ha] as Hq
  · iframe Hq Ha
  try wp_auto
  wp_apply wp_setBool g.Transfer' s.transfer k false $$ [HTransfer] as %t #Ht
  · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact Hk.2
  try wp_auto
  wp_apply wp_set_transfer q ({ s with role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)), lastApplied := setInt s.lastApplied (sint.Z k) (sint.Z v.len)}) t
    (setBool s.transfer (sint.Z k) false) (by unfold setBool setAt; rw [ite_eq_right hk', List.length_set, HWf.len_transfer]) $$ [Hq Ht] as Hq
  · iframe Hq Ht
  try wp_auto
  iapply HΦ
  unfold State.restart follower
  have e : setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)) = setInt s.commitIndex (sint.Z k) 0 := rfl
  rw [hk, ← Hvlen, ← e]
  iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
