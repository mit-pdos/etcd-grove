/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/Raft__timeoutNow.lean (241f27e).
-/
/-
`raft.(*Raft).timeoutNow`'s spec (internal to the RPC handlers, `processRPC`): a TimeoutNow request
(leadership transfer, stage 2) makes the server a candidate (`setState(Candidate)`, the flag
`candidateFromLeadershipTransfer` set) and is answered; no protocol state changes.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- `(*Raft).timeoutNow`: the main goroutine becomes a candidate of the same protocol state and
answers the request; (#68 H2b, helper hk: X1, design G) it sets the transfer flag (its mirror `cftH` too) and the
client's response law turns the TimeoutNow token to `true` (`mainOwnAtG`'s slot). -/
abbrev github_com.hashicorp.raft.Raft.timeoutNow.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (rpc : RPC) (p : Loc) (rq : TimeoutNowRequest)
    (γc : SpscNames) (s : SState) (st : w32) (tid : Nat) (c : SID) (F : Bool)
    (b : Bool) (o : Option (Nat × Nat × Nat × Nat)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
     mainOwnAtV r γ rc i s st b o ∗ cftH rc F ∗ rtok tid ∗ p ↦□ rq ∗
     respCh γc rpc.RespChan'
       (rpcRespOkP TimeoutNowResponse.ty (tnRespQ (raftAnn rc.hk i) c γc)) ∗
     reqAnn rc.hk i (.tn c) ∗ rc.hk.net.chan i (.tn c) γc }}
    (App (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"timeoutNow")) (Val #rpc)) (Val #p))
  {{ RET #(); mainOwnAtV r γ rc i s stCandidate true none ∗ cftH rc true ∗ rtok tid }}

end spec

end Perennial
