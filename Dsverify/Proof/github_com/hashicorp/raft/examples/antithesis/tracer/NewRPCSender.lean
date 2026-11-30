/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.NewRPCSender`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.NewRPCSender
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.NewConn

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
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions] [bvi : go.BasicIntoValInj]

set_option goose.wp.extras true

theorem NewRPCSender.wp_proof
    (wp_NewConn : hraftnet.rpctransport.NewConn.spec (GF := GF) (hG := hG)) :
    NewRPCSender.spec (GF := GF) := by
  intro P W a to re
  wp_start as ⟨#Ha, %Hb, #Hcod⟩
  obtain ⟨hrb, hss⟩ := Hb
  ihave #Hpkr : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  iapply wp_fupd
  (try wp_auto)
  wp_apply (wp_NewConn W a) as %c #Hc
  · iframe #; ipureintro; exact hrb
  (try wp_auto)
  iStructNamed «$r0»
  ipersist conn
  ipersist timeout
  ipersist retry
  imodintro
  iapply HΦ
  iunfold isRPCSender
  iexists c, W, a, to, re
  iframe #
  ipureintro; exact hss

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
