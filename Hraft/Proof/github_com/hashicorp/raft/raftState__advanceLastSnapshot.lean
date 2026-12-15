/-
The proof of `raft.(*raftState).advanceLastSnapshot` (called through `*Raft`; #68, Antithesis's patch
R4 (f)): writes the last snapshot under `lastLock`, if newer, with `lastLockInv`'s facts for it.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.raftState__advanceLastSnapshot
public import Perennial.Proof.sync.Link
public import Hraft.Proof.github_com.hashicorp.raft.core.Helpers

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

theorem github_com.hashicorp.raft.raftState.advanceLastSnapshot.wp_proof :
    github_com.hashicorp.raft.raftState.advanceLastSnapshot.spec (GF := GF) (hG := hG) := by
  intro r γ rc i si st
  wp_start as ⟨#His, #Hnew⟩
  ihave #Hm := isRaft_lastLock r γ rc i $$ His
  ihave #Hcl := isRaft_cells r γ rc i $$ His
  unfold raftCells
  icases Hcl with ⟨-, -, -, -, -, -, -, #Hnone⟩
  wp_method_call; wp_call
  wp_auto
  icases Hm with ⟨%γHm, #Hm⟩
  wp_apply (sync.Mutex.wp_Lock _ _ (lastLockInv r γ rc i)) $$ [$Hm] with ⟨Hown, HL⟩
  iunfold lastLockInv at HL
  icases HL with ⟨%x0, %y0, %si0, %st0, Hx, Hy, Hsi, Hst, Hg', #Hold, Hllb⟩
  wp_auto
  wp_if_destruct
  · try wp_auto
    wp_apply (sync.Mutex.wp_Unlock _ _ (lastLockInv r γ rc i)) $$ [Hm Hown Hx Hy Hsi Hst Hg']
    · iframe #; iframe; inext; iunfold lastLockInv; iexists x0, y0, si, st
      iframe Hx Hy Hsi Hst Hg'
      isplitr
      · iexact Hnew
      · ileft; iexact Hnone
    iapply HΦ; itrivial
  · try wp_auto
    wp_apply (sync.Mutex.wp_Unlock _ _ (lastLockInv r γ rc i)) $$ [Hm Hown Hx Hy Hsi Hst Hg' Hllb]
    · iframe #; iframe; inext; iunfold lastLockInv; iexists x0, y0, si0, st0
      iframe
      iframe #
    iapply HΦ; itrivial

end proof

end Perennial
