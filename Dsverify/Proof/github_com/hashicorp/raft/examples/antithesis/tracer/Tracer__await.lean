/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.await`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__await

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
variable [rsem : github_com.hashicorp.raft.Assumptions]

set_option goose.wp.extras true

theorem Tracer.await.wp_proof : Tracer.await.spec (GF := GF) := by
  intro t tc γa
  wp_start as #Ht
  iunfold isTracer at Ht
  icases Ht with ⟨%s, %ch, %rm, %fm, -, -, #Hch, #Hb, -, -, -, -⟩
  ihave #His := ownBroadcastChan_is_chan _ _ _ _ $$ Hb
  wp_auto
  wp_apply_core chan.wp_receive (V := Unit) ch γa $$ His
  iintro ⟨Hlc1, Hlc2, Hlc3, Hlc4⟩
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hb
  iintro ⟨#HQ, #Hd⟩
  wp_auto
  iapply HΦ
  iframe HQ
  iunfold attDone
  iexists ch
  iframe Hch Hd

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
