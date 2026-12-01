/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/raftState__setState.lean (241f27e).
-/
/-
The proof of `raft.(*raftState).setState` (the embedded receiver): an atomic store to the
`state` cell, updating both halves of its ghost variable.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.raftState__setState
public import Perennial.Proof.sync.atomic.Link
public import Dsverify.Proof.github_com.hashicorp.raft.core.Helpers
public import Dsverify.Proof.github_com.hashicorp.raft.DurHelpers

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

theorem github_com.hashicorp.raft.raftState.setState.wp_proof :
    github_com.hashicorp.raft.raftState.setState.spec (GF := GF) (hG := hG) := by
  intro r γ rc i st P
  wp_start as ⟨#Hcell, #Hd, %hst, Hup⟩
  wp_auto
  wp_apply_core sync.atomic.wp_StoreUint32_nc _ _ $$ [] [-]
  · iPkgInit
  iintro Hnc
  unfold stateCell
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hcell with ⟨Hi, Hclose⟩
  -- (#68 H2b, helper lc) the crash state too: its role quarter moves with the cell's
  imod (durOpen γ rc i (E := ⊤ \ ↑stateN) (raftN_sub_diff (x := "dur") (y := "state") (by decide) (fun _ _ => CoPset.mem_full))) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hdcl⟩
  iframe Hnc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  icases Hi with ⟨%y, Hpt, Hg', Hro, %hy, Hob⟩
  iexists y
  iframe Hpt
  iintro Hpt
  imod Hmask with -
  imod Hup $$ %y %X [Hg' Hro Hob Hc] with ⟨Hg', Hro, Hob, Hc, HP⟩
  · iframe
  imod Hdcl $$ %X Hc Hs with -
  imod Hclose $$ [Hpt Hg' Hro Hob] with -
  · inext; iexists st; iframe; ipureintro; exact hst
  imodintro
  wp_auto
  iapply HΦ $$ HP

end proof

end Perennial
