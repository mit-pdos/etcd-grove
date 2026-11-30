/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.noSnapshots.Create`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots__Create
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.errNoSnapshots

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

set_option goose.wp.extras true

theorem noSnapshots.Create.wp_proof (wp_err : errNoSnapshots.spec (GF := GF)) :
    noSnapshots.Create.spec (GF := GF) := by
  intro s ver idx term cfgIdx cfg trans
  wp_start as -
  wp_auto
  wp_apply wp_err as %x #HE
  try wp_auto
  iapply HΦ; iexact HE

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
