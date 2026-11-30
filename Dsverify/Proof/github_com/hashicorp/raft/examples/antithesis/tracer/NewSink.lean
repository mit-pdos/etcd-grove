/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.NewSink`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.NewSink

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

set_option goose.wp.extras true

theorem NewSink.wp_proof : NewSink.spec (GF := GF) := by
  intro P id name gen x R
  wp_start as ⟨#Hx, HR⟩
  iapply wp_fupd
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  ipersist mu
  ipersist «id»
  ipersist «name»
  ipersist «gen»
  ipersist out
  imod sync.init_Mutex (sinkInv «$r0_ptr» ⟨P, id, name, gen, R⟩) ⊤ «$v0_ptr» $$ «$v0» [seq HR] with #Hlk
  · inext
    iunfold sinkInv
    iexists 0
    iframe
    ipureintro; decide
  imodintro
  iapply HΦ
  iunfold isTraceSink
  iexists «$v0_ptr», x
  iframe #

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
