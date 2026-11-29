/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): the proof of `State.BecomeFollower`, the template of a node step: open the state, `clone`, a `set*` helper per field, `wp_set_<f>`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__BecomeFollower
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setStr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws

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

theorem State.BecomeFollower.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG)) :
    State.BecomeFollower.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hk⟩
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  wp_auto
  wp_apply wp_clone p s $$ [Hs] as %q Hq
  · iexact Hs
  try wp_auto
  wp_apply wp_setStr g.Role' s.role k go!"follower" $$ [HRole] as %r #Hr
  · iframe HRole; ipureintro; rw [HWf.len_role]; exact Hk.2
  try wp_auto
  wp_apply wp_set_role q s r (setStr s.role (sint.Z k) go!"follower") (by unfold setStr setAt; rw [ite_eq_right (by omega), List.length_set, HWf.len_role]) $$ [Hq Hr] as Hq
  · iframe Hq Hr
  try wp_auto
  wp_apply wp_setBool g.Transfer' s.transfer k false $$ [HTransfer] as %t #Ht
  · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact Hk.2
  try wp_auto
  wp_apply wp_set_transfer q { s with role := setStr s.role (sint.Z k) go!"follower" } t (setBool s.transfer (sint.Z k) false) (by unfold setBool setAt; rw [ite_eq_right (by omega), List.length_set, HWf.len_transfer]) $$ [Hq Ht] as Hq
  · iframe Hq Ht
  try wp_auto
  iapply HΦ
  unfold State.becomeFollower follower
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  rw [hk]
  iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
