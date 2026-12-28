/-
`v3rpc.LeaseServer.leaseKeepAlive` (`lease.go`): the keep-alive stream's loop. Lean-first (no Rocq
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

/-- **`ls.leaseKeepAlive(stream)`** on the `*LeaseServer` `ls` over the server `s`
(`leaseServerAt`), whose renewals meet the contract `raftLeaseRenew` at `S' ∗ A.revR` (`A.revR` holds the thread's
level 0, which a renewal needs, so `S'` cannot: #102 item 6, 2026-12-22), on a fresh server
end of a keep-alive stream (`srvStreamIs`, both tokens at `[]`) whose responses' content is the
keep-alive's (`kaStreamSpec` at the run's token) and whose requests' content gives their bounds
(`kaUpOk`), with the renewals' other per-call resources `S'` and the header's revision reader `A.revR`:
the loop of receive, fill, renew, send. It returns `S' ∗ A.revR` when the loop ends (the stream's
tokens spent), with the stream specification. (k8s 7f-4, Addendum T-k) It takes and returns
`levelTok v3rpc.ctxErrLvl`, lent to each renewal (the contract's weak context). (The keep-alive
served chain, 2026-12-21) Its error is one grpc's server takes (`srvErrOk`): `nil` at `io.EOF`, a
failed `Recv`'s or `Send`'s status error, or `togRPCError`'s. -/
abbrev v3rpc.LeaseServer.leaseKeepAlive.spec : Prop :=
  ∀ (p s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (E : apply.AEnv GF) (γl : GName)
    (S' : IProp GF) (st : GoInterface) (γs : StreamNames)
    (Up : Nat → KaReqM → IProp GF) (Dn : Nat → (w64 × w64) → IProp GF)
    (ci : GoInterfaceOk) (tok : Option GoString) (au : Bool) (cd : context.ContextDesc (IProp GF))
    (Kt : w64 → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.leaseServerAt p s A cid mid ∗ v3rpc.raftLeaseRenew au s E γl iprop(S' ∗ A.revR) Kt ∗
      srvStreamIs st γs pbLeaseKeepAliveRequestU pbLeaseKeepAliveResponse Up Dn ci cd ∗
      □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) ∗
      v3rpc.kaStreamSpec s E γl γs tok Dn Kt ∗
      v3rpc.kaUpOk E γl Up ∗
      srvRecvTok (Req := pbLeaseKeepAliveRequestU) γs [] ∗
      srvSendTok (Rep := pbLeaseKeepAliveResponse) γs [] ∗ S' ∗ A.revR ∗ levelTok v3rpc.ctxErrLvl }}
    (App (Val (p @!! go.GoType.PointerType v3rpc.LeaseServer.ty @!! go!"leaseKeepAlive")) (Val #st))
  {{ (err : GoInterface), RET #err; go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S' ∗ A.revR ∗
      levelTok v3rpc.ctxErrLvl ∗ v3rpc.kaStreamSpec s E γl γs tok Dn Kt }}

end spec

end EtcdGrove
end Perennial
