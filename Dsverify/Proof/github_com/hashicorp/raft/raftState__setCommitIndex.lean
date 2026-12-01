/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/raftState__setCommitIndex.lean (241f27e).
-/
/-
The proof of `raft.(*raftState).setCommitIndex` (called through `*Raft`): an atomic store
to the commit index cell, with the caller's protocol step at the store.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.raftState__setCommitIndex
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

theorem github_com.hashicorp.raft.raftState.setCommitIndex.wp_proof :
    github_com.hashicorp.raft.raftState.setCommitIndex.spec (GF := GF) (hG := hG) := by
  intro r γ rc i x Q
  wp_start as ⟨#Hcell, Hupd⟩
  (try (wp_method_call; wp_call))
  wp_auto
  wp_apply_core sync.atomic.wp_StoreUint64_nc _ _ $$ [] [-]
  · iPkgInit
  iintro Hnc
  unfold cidxCell cidxV
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hcell with ⟨Hi, Hclose⟩
  icases Hi with ⟨%t, >Hpt, >Hc, -, >Ha⟩
  ihave Hu := Hupd $$ %(uint.nat t) Hc
  imod Hu $$ Hnc with ⟨Hnc, %hle, Hc, #Hprov, HQ⟩
  imod (mono_nat_own_update (uint.nat x) hle) $$ Ha with ⟨Ha, #Hlb⟩
  iframe Hnc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists t
  iframe Hpt
  iintro Hpt
  imod Hmask with -
  imod Hclose $$ [Hpt Hc Ha] with -
  · inext; iexists x; iframe; iframe #
  imodintro
  wp_auto
  iapply HΦ
  iframe HQ
  unfold cidxLb; iexact Hlb

end proof

end Perennial
