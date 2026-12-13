/-
`v3rpc.LeaseServer.LeaseKeepAlive` (`lease.go`): the keep-alive stream's handler. Lean-first (no Rocq
counterpart); the vocabulary is `v3rpc/InvLeaseKeepAlive.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseKeepAlive

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`ls.LeaseKeepAlive(stream)`**: `leaseKeepAlive`'s premises; it runs the loop on a goroutine
and returns the loop's error, or the stream's context's error if the context is done first (the
goroutine then keeps running), an error the gRPC layer takes (`srvErrOk`). It returns with the stream
specification, as `watchServer.Watch`. (#90 E2, ledger Session 51) The loop's goroutine takes its
resources from its own thread token (`kaLoopRes`: the renewals' `S'`, the header's `A.revR` and the
renewals' weak context's `levelTok v3rpc.ctxErrLvl`; the server's from the token's levels and its run
pools, as `watchServer.Watch`'s receive loop), so nothing of the caller's stays with it. (k8s 7f-4, step 5) Over the weak stream end
(`srvStreamIs`: etcd's require-leader wrapper may be the context), whose `Err()` after `Done` is paid with
the caller's `levelTok v3rpc.ctxErrLvl`, returned. -/
abbrev v3rpc.LeaseServer.LeaseKeepAlive.spec : Prop :=
  ∀ (p s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (E : apply.AEnv GF) (γl : GName) (γk : KVNames)
    (S' : IProp GF) (st : GoInterface) (γs : StreamNames)
    (Up : Nat → KaReqM → IProp GF) (Dn : Nat → (w64 × w64) → IProp GF)
    (ci : GoInterfaceOk) (tok : Option GoString) (au : Bool) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.leaseServerAt p s A cid mid ∗ v3rpc.raftLeaseRenew au s E γl γk S' ∗
      srvStreamIs st γs pbLeaseKeepAliveRequest pbLeaseKeepAliveResponse Up Dn ci cd ∗
      □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) ∗
      v3rpc.kaStreamSpec s E γl γk γs tok Dn ∗
      v3rpc.kaUpOk E γl γk Up ∗
      srvRecvTok (Req := pbLeaseKeepAliveRequest) γs [] ∗
      srvSendTok (Rep := pbLeaseKeepAliveResponse) γs [] ∗
      v3rpc.kaLoopRes iprop(S' ∗ A.revR ∗ levelTok v3rpc.ctxErrLvl) ∗ levelTok v3rpc.ctxErrLvl }}
    (App (Val (p @!! go.GoType.PointerType v3rpc.LeaseServer.ty @!! go!"LeaseKeepAlive")) (Val #st))
  {{ (err : GoInterface), RET #err; go_etcd_io.etcd.cache.v3.srvErrOk err ∗ levelTok v3rpc.ctxErrLvl ∗
      v3rpc.kaStreamSpec s E γl γk γs tok Dn }}

end spec

end EtcdGrove
end Perennial
