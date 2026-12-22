-- The copy for the part `EpaxosStar/` of `Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/replica/DelayChan.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`defs.NewDelayProposeChan` and `DelayProposeChan.Write` with no delay (`r.Dt` is nil, so the
delay is 0): a wrapper of the channel, whose `Write` sends on it (package-internal specs).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.replica.Specs
public import EpaxosStar.GeneratedProof.github_com.imdea_software.swiftpaxos_epaxos.replica.defs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN] [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpBound]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model hiding Msg Prepare PrepareReply PreAccept PreAcceptReply Accept AcceptReply ValidateOK Waiting Msg.prepare Msg.prepareReply Msg.preAccept Msg.preAcceptReply Msg.accept Msg.acceptReply Msg.commit Msg.validate Msg.validateOK Msg.waiting
open wmsg

attribute [local instance] GooseGlobalGS.gooseInvGS

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]

theorem defs.NewDelayProposeChan.wp_proofZero (c : GoChan) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.replica.defs }}
      (App (App (Val (@! replica.defs.NewDelayProposeChan)) (Val #(W64 0))) (Val #c))
    {{ (dc : Loc), RET #dc; ∃ lc : GoChan,
        dc ↦ replica.defs.DelayProposeChan.mk (W64 0) c lc }} := by
  wp_start
  wp_auto
  iapply HΦ
  iexists _
  iexact «$r0»

/-- `dc.Write(g)` with no delay: `g` (with `P g`) is sent on the wrapped channel. -/
theorem defs.DelayProposeChan.Write.wp_proofZero (dc : Loc) (c lc : GoChan) (g : Loc) (γc : ChanNames)
    (P : Loc → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.replica.defs ∗
        dc ↦□ replica.defs.DelayProposeChan.mk (W64 0) c lc ∗ isChanBag γc c P ∗ P g }}
      (App (Val (dc @!! go.GoType.PointerType replica.defs.DelayProposeChan.ty @!! go!"Write"))
        (Val #g))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hdc, #Hbag, HP⟩
  iStructNamed Hdc
  wp_auto
  wp_apply (wp_bag_send γc c g P) $$ [HP]
  · iframe; iframe #
  iapply HΦ; itrivial

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
