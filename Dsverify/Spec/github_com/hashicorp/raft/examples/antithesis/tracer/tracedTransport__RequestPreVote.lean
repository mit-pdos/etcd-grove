/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.RequestPreVote`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect github_com.hashicorp.raft.examples.antithesis.tracer
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd pvOwn)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr)

/-- `tt.RequestPreVote(j, j, args, resp)` (#68 H2b, helper rf: the peer's ID is its address `j`, a server): as `AppendEntries` (`pvLaw`); the inner transport's errors
never contain `unexpected command`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.RequestPreVote.spec : Prop :=
  ∀ (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → ChanAnn GF) (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc) (j : github_com.hashicorp.raft.proto.SID) (args resp : Loc) (rq : github_com.hashicorp.raft.RequestPreVoteRequest)
    (rp0 : github_com.hashicorp.raft.RequestPreVoteResponse) (dq : DFrac) (c : github_com.hashicorp.raft.proto.SID) (T li lt e : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTT tt t tc γa inner snapP wa W C ch ∗ txLaws tc wa ∗ github_com.hashicorp.raft.gprot.isSrv tc.γ j ∗ args ↦{dq} rq ∗ pvReq rq c T li lt ∗ ⌜pvOwn tc.rc.pvd rq⌝ ∗ ⌜c = tc.i ∧ j ≠ tc.i⌝ ∗ github_com.hashicorp.raft.gprot.isSrv tc.γ c ∗ tc.rc.hk.elect.pvRd c e T li lt ∗ resp ↦ rp0 }}
    (App (App (App (App (Val (tt @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.ty @!! go!"RequestPreVote")) (Val #(j : GoString))) (Val #(j : GoString))) (Val #args)) (Val #resp))
  {{ (err : GoInterface), RET #err; args ↦{dq} rq ∗
      ((⌜err = interface.nil⌝ ∗ ∃ rp : github_com.hashicorp.raft.RequestPreVoteResponse, resp ↦ rp ∗
          pvResp tc.γ rp T ∗ respAnn tc.rc.hk j (.pv c T li lt e) rp.Granted' (uint.nat rp.Term')) ∨
       (errStr err ∗ errNotIn err unexpCmd ∗ resp ↦ rp0)) }}

end spec

end Perennial
