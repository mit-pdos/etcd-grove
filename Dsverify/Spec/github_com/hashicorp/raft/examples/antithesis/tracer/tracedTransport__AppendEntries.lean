/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.AppendEntries`'s spec.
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
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr)

/-- `tt.AppendEntries(j, j, args, resp)` (#68 H2b, helper rf: the peer's ID is its address `j`, a server): the role reported, `rpc.send` reported (giving the wire's
annotation, `aeLaw`), the inner transport's call; its answer reported with `rpc.return` (giving raft's
response annotation, `respAnn`) or its error with `rpc.fail`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.AppendEntries.spec : Prop :=
  ∀ (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → ChanAnn GF) (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc) (j : github_com.hashicorp.raft.proto.SID) (args resp : Loc) (rq : github_com.hashicorp.raft.AppendEntriesRequest)
    (rp0 : github_com.hashicorp.raft.AppendEntriesResponse) (dq : DFrac) (snd : github_com.hashicorp.raft.proto.SID) (T prev pt : Nat)
    (ents : github_com.hashicorp.raft.proto.RLog) (lci : Nat) (ss : github_com.hashicorp.raft.proto.Snap),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTT tt t tc γa inner snapP wa W C ch ∗ txLaws tc wa ∗ github_com.hashicorp.raft.gprot.isSrv tc.γ j ∗ args ↦{dq} rq ∗ aeReq tc.γ rq snd T prev pt ents lci ss ∗ github_com.hashicorp.raft.aePrev tc.γ tc.rc.hk.noSnap j T prev ents lci ∗ aeOwnP tc snd j T lci ∗ resp ↦ rp0 }}
    (App (App (App (App (Val (tt @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.ty @!! go!"AppendEntries")) (Val #(j : GoString))) (Val #(j : GoString))) (Val #args)) (Val #resp))
  {{ (err : GoInterface), RET #err; args ↦{dq} rq ∗
      ((⌜err = interface.nil⌝ ∗ ∃ rp : github_com.hashicorp.raft.AppendEntriesResponse, resp ↦ rp ∗
          aeResp tc.γ rp j T (prev + ents.length) (isHb prev ents lci) ss ∗
          github_com.hashicorp.raft.aeFail tc.γ tc.rc.hk.noSnap rp j T prev (isHb prev ents lci) ∗
          respAnn tc.rc.hk j (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term')) ∨
       (errStr err ∗ resp ↦ rp0)) }}

end spec

end Perennial
