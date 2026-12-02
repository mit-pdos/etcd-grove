-- The copy for the part `EpaxosStar/` of `Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/master/BtlReply.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The `defs` package's `NewBeTheLeaderReply()` and `UpdateBeTheLeaderReply(l)` as the master's
`run()` calls them (`NewBeTheLeaderReply.specM`, `UpdateBeTheLeaderReply.specM`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.master.Defs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN] [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpBound]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [master.Assumptions] [examples.epaxosnet.Assumptions]

set_option goose.wp.extras true in
theorem replica.defs.NewBeTheLeaderReply.wp_proof : NewBeTheLeaderReply.specM (GF := GF) := by
  wp_start
  wp_auto
  iapply HΦ; iframe

set_option goose.wp.extras true in
/-- (Lean v4.36.0) The struct is split before `wp_auto`: on the whole points-to, the term
`wp_auto` builds for the two field loads takes the kernel longer than any heartbeat budget. -/
theorem replica.defs.UpdateBeTheLeaderReply.wp_proof :
    UpdateBeTheLeaderReply.specM (GF := GF) := by
  intro l
  wp_start as Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_alloc_auto
  iStructNamed Hl
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
