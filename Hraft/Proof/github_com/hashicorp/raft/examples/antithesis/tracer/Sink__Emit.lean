/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Sink.Emit`'s proof.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__emit
public import Perennial.Spec.sync.Mutex__Lock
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

theorem Sink.Emit.wp_proof (wp_emit : Sink.emit.spec (GF := GF))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Sink.Emit.spec (GF := GF) := by
  intro s sc p ev Q
  wp_start as ⟨#Hs, Hev, Hstep⟩
  ihave #Hs' := Hs
  iunfold isTraceSink at Hs'
  icases Hs' with ⟨%mu, %x, #Hmu, -, -, -, -, -, #Hlk⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  icases Hlk with ⟨%γHlk, #Hlk⟩
  wp_apply wp_Lock _ mu (sinkInv s sc) as ⟨Hown, Hinv⟩
  · iexact Hlk
  iunfold sinkInv at Hinv
  icases Hinv with ⟨%r, Hseq, %hr, HR⟩
  try wp_auto
  wp_apply wp_emit s sc p ev r (fun r' => iprop(sc.R r' ∗ Q)) $$ [Hseq HR Hev Hstep] as ⟨Hseq, %hr1, Hev, HR, HQ⟩
  · iframe Hs Hseq HR Hev
    isplitr
    · ipureintro; exact hr
    iapply Hstep
  try wp_auto
  wp_apply wp_Unlock _ mu (sinkInv s sc) $$ [Hown Hseq HR]
  · iframe Hlk Hown
    inext
    iunfold sinkInv
    iexists r + 1
    iframe
    ipureintro; exact hr1
  try wp_auto
  iapply HΦ
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
