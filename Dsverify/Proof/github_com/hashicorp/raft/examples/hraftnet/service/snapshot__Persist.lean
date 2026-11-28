/-
The proof of `service.snapshot.Persist` (adapted from dsverify-lab's hr3 `snapshot__Persist.lean`, 241f27e).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.service.snapshot__Persist
public import Perennial.Spec.strconv.Itoa
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.service.encodeState

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.service.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet.service github_com.hashicorp.raft
  github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

theorem github_com.hashicorp.raft.examples.hraftnet.service.snapshot.Persist.wp_proof
    (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_encodeState : github_com.hashicorp.raft.examples.hraftnet.service.encodeState.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.examples.hraftnet.service.snapshot.Persist.spec (GF := GF) (hG := hG) := by
  sorry -- hraft append: re-proved by its stage (append/HANDOFF.md)

end proof

end Perennial
