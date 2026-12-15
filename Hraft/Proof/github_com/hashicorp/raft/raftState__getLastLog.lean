/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/raftState__getLastLog.lean (241f27e).
-/
/-
The proof of `raft.(*raftState).getLastLog` (called through `*Raft`): reads under `lastLock`.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastLog
public import Perennial.Proof.sync.Link
public import Hraft.Proof.github_com.hashicorp.raft.core.Helpers
public import Hraft.Proof.github_com.hashicorp.raft.core.LastLock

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

theorem github_com.hashicorp.raft.raftState.getLastLog.wp_proof :
    github_com.hashicorp.raft.raftState.getLastLog.spec (GF := GF) (hG := hG) := by
  constructor
  · intro r γ rc i li lt
    wp_start as ⟨#His, Hg⟩
    ihave #Hm := isRaft_lastLock r γ rc i $$ His
    wp_method_call; wp_call
    wp_auto
    icases Hm with ⟨%γHm, #Hm⟩
    wp_apply (sync.Mutex.wp_Lock _ _ (lastLockInv r γ rc i)) $$ [$Hm] with ⟨Hown, HL⟩
    iunfold lastLockInv at HL
    icases HL with ⟨%x, %y, %si, %st, Hx, Hy, Hsi, Hst, Hg', #Hsnap, Hllb⟩
    ihave %he := ghostVar_agree _ _ _ _ _ $$ Hg Hg'
    wp_auto
    wp_apply (sync.Mutex.wp_Unlock _ _ (lastLockInv r γ rc i)) $$ [Hm Hown Hx Hy Hsi Hst Hg' Hllb]
    · iframe #; iframe; inext; iunfold lastLockInv; iexists x, y, si, st; iframe Hx Hy Hsi Hst Hg' Hllb; iexact Hsnap
    iapply HΦ
    iframe
    ipureintro; simp only [Prod.mk.injEq] at he; omega
  · intro r γ rc i
    wp_start as #His
    ihave #Hm := isRaft_lastLock r γ rc i $$ His
    wp_method_call; wp_call
    wp_auto
    icases Hm with ⟨%γHm, #Hm⟩
    wp_apply (sync.Mutex.wp_Lock _ _ (lastLockInv r γ rc i)) $$ [$Hm] with ⟨Hown, HL⟩
    iunfold lastLockInv at HL
    icases HL with ⟨%x, %y, %si, %st, Hx, Hy, Hsi, Hst, Hg', #Hsnap, Hllb⟩
    wp_auto
    wp_apply (sync.Mutex.wp_Unlock _ _ (lastLockInv r γ rc i)) $$ [Hm Hown Hx Hy Hsi Hst Hg' Hllb]
    · iframe #; iframe; inext; iunfold lastLockInv; iexists x, y, si, st; iframe Hx Hy Hsi Hst Hg' Hllb; iexact Hsnap
    iapply HΦ
    itrivial

end proof

end Perennial
