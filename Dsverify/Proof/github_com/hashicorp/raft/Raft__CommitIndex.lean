/-
The proof of `raft.(*Raft).CommitIndex` (#68 hook R4): `getCommitIndex`'s third form (the `commitIndex`
cell only).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.Raft__CommitIndex
public import Dsverify.Spec.github_com.hashicorp.raft.raftState__getCommitIndex

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft proto gprot

theorem github_com.hashicorp.raft.Raft.CommitIndex.wp_proof
    (wp_getCommitIndex : github_com.hashicorp.raft.raftState.getCommitIndex.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.CommitIndex.spec (GF := GF) (hG := hG) := by
  intro r γ rc i k
  wp_start as ⟨#Hr, #Hlb⟩
  ihave #Hcc := isRaft_cidxCell r γ rc i $$ Hr
  wp_auto
  wp_apply wp_getCommitIndex.2.2 r γ rc i k $$ [$Hcc $Hlb] as %c ⟨#Hp, %hk⟩
  iapply HΦ
  iframe #
  ipureintro; exact hk

end proof

end Perennial
