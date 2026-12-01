/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/Raft__requestVote.lean (241f27e).
-/
/-
`raft.(*Raft).requestVote`'s spec (internal to the RPC handlers): handles a valid RequestVote request (the protocol steps setTerm, grantVote) and responds.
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

/-- `(*Raft).requestVote(rpc, req)`: handles the valid request of candidate `c` for term `T` and
responds on `rpc.RespChan` (granted only with `voteIs γ i T c`). -/
abbrev github_com.hashicorp.raft.Raft.requestVote.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (rpc : RPC) (p : Loc) (rq : RequestVoteRequest)
    (c : SID) (T li lt : Nat) (γc : SpscNames) (s : SState) (st : w32) (tid : Nat)
    (b : Bool) (o : Option (Nat × Nat × Nat × Nat)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
     mainOwnAtV r γ rc i s st b o ∗ rtok tid ∗ p ↦□ rq ∗ rvReq γ rq c T li lt ∗
     respCh γc rpc.RespChan'
       (rpcRespP RequestVoteResponse.ty (rvRespQ γ (raftAnn rc.hk i) i c T li lt γc)
         ((raftAnn rc.hk i).back (.rv c T li lt) γc)) ∗
     reqAnn rc.hk i (.rv c T li lt) ∗ rc.hk.net.chan i (.rv c T li lt) γc }}
    (App (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"requestVote")) (Val #rpc)) (Val #p))
  {{ RET #(); ∃ (s' : SState) (st' : w32) (b' : Bool) (o' : Option (Nat × Nat × Nat × Nat)), mainOwnAtV r γ rc i s' st' b' o' ∗
      ⌜(st' = st ∧ b' = b ∧ o' = o) ∨ (st' = stFollower ∧ o' = none)⌝ ∗ rtok tid ∗
      ⌜st' = stFollower ∨ (st' = st ∧ s'.term = s.term ∧ s'.log = s.log)⌝ }}

end spec

end Perennial
