/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Sink.emit`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__emit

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

theorem Sink.emit.wp_proof : Sink.emit.spec (GF := GF) := by
  intro s sc p ev r Q
  wp_start as ⟨#Hs, Hseq, %hr, HR, Hev, Hstep⟩
  iunfold isTraceSink at Hs
  icases Hs with ⟨%mu, %x, #Hmu, #Hid, #Hname, #Hgen, #Hout, #Hsnd, #Hlk⟩
  iunfold EtcdGrove.HraftTrace.eventOwn at Hev
  iunfold EtcdGrove.HraftTrace.eventAt at Hev
  icases Hev with ⟨%g, Hp, %Hrel, #Hlog, #Hreq⟩
  iunfold emitStep at Hstep
  wp_alloc sp as Hsp
  wp_pures
  wp_alloc evp as Hevp
  wp_pures
  wp_load
  wp_pures
  wp_load
  wp_pure
  wp_bind (App (Val (GoInstruction (GoOp GoOr go.uint32))) (Val _))
  iapply wp_go_step_receipt'
  · rfl
  inext
  iintro Hrc -
  iapply wp_value'
  imod Hstep $$ HR Hrc with ⟨%hfit, #Hsent, Hk⟩
  wp_auto
  have hw : W64 (r : Int) + W64 1 = W64 ((r + 1 : Nat) : Int) := by word
  rw [hw]
  ipersist «$a0»
  ihave #Hro := eventRO_own _ (EtcdGrove.HraftSim.atNode sc.name ev) (eventRel_atNode g ev sc.name Hrel) $$ [Hlog Hreq]
  · dsimp only [EtcdGrove.HraftSim.atNode]
    iframe Hlog Hreq
  iunfold isSender at Hsnd
  wp_bind (App (Val #(methods x.ty _ x.v)) _)
  iapply Hsnd $$ %«$a0_ptr» %_ %(repOf sc (r + 1) ev) %_ «$a0» [] [] []
  · unfold reportOwn
    dsimp only [repOf]
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iexact Hro
  · dsimp only [repOf]
    iexact Hsent
  · ipureintro; exact hfit.2
  iintro #Hok
  ihave HQ := Hk $$ Hok
  imod HQ
  wp_auto
  iapply HΦ
  rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega]
  iframe Hseq HQ
  isplitr
  · ipureintro; exact hfit.1
  iunfold EtcdGrove.HraftTrace.eventOwn
  iunfold EtcdGrove.HraftTrace.eventAt
  iexists _
  iframe Hp
  dsimp only [EtcdGrove.HraftSim.atNode]
  iframe Hlog Hreq
  ipureintro; exact eventRel_atNode g ev sc.name Hrel

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
