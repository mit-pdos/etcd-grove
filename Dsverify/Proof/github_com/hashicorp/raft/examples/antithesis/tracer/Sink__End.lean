/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Sink.End`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__End
public import Perennial.Spec.sync.Mutex__Unlock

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

theorem Sink.End.wp_proof (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Sink.End.spec (GF := GF) := by
  intro s sc r
  wp_start as ⟨#Hs, Hh, HR⟩
  iunfold isTraceSink at Hs
  icases Hs with ⟨%mu, %x, #Hmu, -, -, -, -, -, #Hlk⟩
  iunfold sinkHeld at Hh
  icases Hh with ⟨%mu', #Hmu', Hown, Hseq, %hr⟩
  icombine Hmu Hmu' gives %he
  subst he
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_Unlock mu (sinkInv s sc) $$ [Hown Hseq HR]
  · iframe Hlk Hown
    inext
    iunfold sinkInv
    iexists r
    iframe
    ipureintro; exact hr
  try wp_auto
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
