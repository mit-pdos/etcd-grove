/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.New`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.New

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

theorem New.wp_proof : New.spec (GF := GF) := by
  intro s tc
  wp_start as ⟨#Hs, Hrole, Hfl, Hcr⟩
  iapply wp_fupd
  wp_auto
  wp_apply (chan.wp_make1 (V := Unit)) as %ch %γa ⟨#Hch, %Hcap, Hown⟩
  (try wp_auto)
  iStructNamed «$r0»
  ipersist sink
  ipersist attached
  ipersist roleMu
  ipersist replyMu
  imod alloc_broadcast_chan (E := ⊤) (attP «$r0_ptr» tc) γa ch $$ Hch Hown with Hb
  icases ownBroadcastChan_open _ _ _ _ $$ Hb with ⟨%γch, #Hint, Hob⟩
  ihave #Hu : ownBroadcastChan ch γa (attP «$r0_ptr» tc) .Unknown $$ []
  · iapply ownBroadcastChan_close _ _ _ _ γch
    iframe Hint
  ihave Hb : ownBroadcastChan ch γa (attP «$r0_ptr» tc) .Pending $$ [Hob]
  · iapply ownBroadcastChan_close _ _ _ _ γch
    iframe Hint Hob
  imod sync.init_Mutex (roleInv «$r0_ptr» tc) ⊤ «$v4_ptr» $$ «$v4» [lastRole Hrole] with #Hrl
  · inext
    iunfold roleInv
    iexists _
    iframe
  imod ghostVar_alloc (GF := GF) true with ⟨%γd, Hg⟩
  ihave ⟨Hg1, Hg2⟩ := (ghostVar_split_half γd 1 true).1 $$ Hg
  imod sync.init_Mutex (replyInv «$r0_ptr» tc γd) ⊤ «$v6_ptr» $$ «$v6» [flight Hg1 Hcr] with #Hmu
  · inext
    iunfold replyInv
    iexists _
    iframe flight
    iunfold flightCell
    ileft
    isplitr
    · ipureintro; rfl
    iunfold nullCell
    iexists true
    iframe Hg1 Hcr
    ileft; ipureintro; rfl
  imodintro
  iapply HΦ
  iexists γa
  iframe bootTerm
  isplitr
  · iunfold isTracer
    iexists s, ch, «$v4_ptr», «$v6_ptr»
    iframe #
  isplitr [Hg2 Hfl]
  · iunfold attachTok
    iexists ch
    iframe attached Hb r
  iunfold dlTok
  iexists «$v6_ptr», γd
  iframe # Hg2
  iright; iexact Hfl

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
