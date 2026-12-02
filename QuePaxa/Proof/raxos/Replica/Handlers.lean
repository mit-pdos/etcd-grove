/-
Package `replica`: the recorder's gRPC handlers meet their method specs (`handlerOk`, the
generated `_Consensus_*_Handler` over `GRPCConnection`'s methods).
-/
module

public import QuePaxa.Proof.raxos.Replica.HandleESP

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src
open models_lab.pbcodec (PbCodec)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]

attribute [local instance] hyp.qpCodec


set_option goose.wp.extras true

/-- The service implementation: the recorder's `GRPCConnection`. -/
abbrev connIface (gc : Loc) : GoInterface := interface.mkOk (go.GoType.PointerType GRPCConnection.ty) #gc

theorem wp_GRPCConnection_ESP (γ : QNames) (k : Nat) (gc re lin : Loc) (m : PM)
    (ctx : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ∗
        repPM lin .discard m ∗ ⌜pmOk m⌝ ∗ pmFacts γ m }}
      (App (App (Val (gc @!! go.GoType.PointerType GRPCConnection.ty @!! go!"ESP")) (Val #ctx))
        (Val #lin))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ⌜err = interface.nil⌝ ∗
        ∃ rr, repRR resp .discard rr ∗ espReply γ k m rr }} := by
  wp_start as ⟨#Hgc, #Hre, #Hreq, %Hok, #Hfacts⟩
  wp_auto
  wp_apply wp_HandleESP γ k re lin m $$ [$Hre $Hreq $Hfacts] as %resp ⟨%rr, #Hrr, Hrep⟩
  · ipureintro; exact Hok
  ihave %Hnn : ⌜resp ≠ null⌝ $$ []
  · iunfold repRR at Hrr; icases Hrr with ⟨%x, Hx, -⟩; iapply ptRR_not_null _ _ _ $$ Hx
  wp_if_destruct
  · exact absurd rfl Hnn
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iexists rr; iframe #; iframe

end proof

end Perennial.raxos
