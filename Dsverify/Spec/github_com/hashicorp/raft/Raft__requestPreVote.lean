/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/Raft__requestPreVote.lean (241f27e).
-/
/-
`raft.(*Raft).requestPreVote`'s spec (internal to the RPC handlers): answers a pre-vote request (no protocol step).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Net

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

/-- `(*Raft).requestPreVote(rpc, req)`: answers the pre-vote request of term `T` on
`rpc.RespChan`. -/
abbrev github_com.hashicorp.raft.Raft.requestPreVote.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (rpc : RPC) (p : Loc) (rq : RequestPreVoteRequest)
    (c : SID) (T li lt e : Nat) (γc : SpscNames) (s : SState) (st : w32) (tid : Nat)
    (b : Bool) (o : Option (Nat × Nat × Nat × Nat)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
     mainOwnAtV r γ rc i s st b o ∗ rtok tid ∗ p ↦□ rq ∗ pvReq rq c T li lt ∗
     respCh γc rpc.RespChan'
       (rpcRespOkP RequestPreVoteResponse.ty (pvRespQ γ (raftAnn rc.hk i) c T li lt e γc)) ∗
     reqAnn rc.hk i (.pv c T li lt e) ∗ rc.hk.net.chan i (.pv c T li lt e) γc }}
    (App (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"requestPreVote")) (Val #rpc)) (Val #p))
  {{ RET #(); ∃ (s' : SState) (st' : w32) (b' : Bool) (o' : Option (Nat × Nat × Nat × Nat)), mainOwnAtV r γ rc i s' st' b' o' ∗
      ⌜(st' = st ∧ b' = b ∧ o' = o) ∨ (st' = stFollower ∧ o' = none)⌝ ∗ rtok tid ∗
      ⌜st' = stFollower ∨ (st' = st ∧ s'.term = s.term ∧ s'.log = s.log)⌝ }}

end spec

end Perennial
