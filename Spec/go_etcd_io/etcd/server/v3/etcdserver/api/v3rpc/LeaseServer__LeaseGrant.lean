/-
`v3rpc.LeaseServer.LeaseGrant` (`v3rpc/lease.go`; the client lease's stage (c)). Lean-first (no
Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvLease.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseOn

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
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`ls.LeaseGrant(ctx, r)`** on the `*LeaseServer` `ls` over the server `s`
(`leaseServerAt`), whose `LeaseGrant` meets the grant contract `lessorGrantOkGM on s E ρ S G R` (the
lease-grant plan's (F2): the grant contract alone, with the success fact `G`), in a gRPC run (its
context, the resource `S`), on a decoded request: `ls.le.LeaseGrant(ctx, r)`, then the header
filled: `S` back, and the server's response with its header filled by the cluster `cid` and the
member `mid`, its revision not `0` and reached (and its `ID` (not `NoLease`), `TTL` and `Error`), or
`nil` and a non-nil error (`leaseGrantOut`); on success, the response's `ID` with `G` of the
request and it (2026-11-05, the lease-expiry plan's E3/R5: the granted TTL; until then `G` of the
id only). (E3, 2026-11-04) The request is one the contract's filter `R` covers. (Auth-lease S3c, decision D6/C5′,
2026-11-15: the contract at the auth mode `on`, `lessorGrantOkGM on s E ρ S G R`, with the client's `Q`
and the server's permit at the request context's token, handed through unchanged, and on success the
client's result `leaseGrantResT`; at `on = false` the permit and the result are `True`.) (Auth-lease S4, Freeze §7 R4-1, D-h) For the caller's lower bound `n` of the published auth index, a
success also carries `requireAuthInfo`'s check at the request context's token relative to `n`
(`leaseCheckFrom … n (fun _ => True)`). (#90 D3, 2026-12-11) The contract's `oτ` and `realTimeLbKO ρ.kv oτ`
handed through, and on success the grant's promise `leaseGrantPromiseT`. -/
abbrev v3rpc.LeaseServer.LeaseGrant.spec : Prop :=
  ∀ (p s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (S : IProp GF) (G : w64 × w64 → w64 → IProp GF) (R : w64 × w64 → Prop) (ci : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (r : Loc) (m : w64 × w64) (Q : w64 → KVState → IProp GF) (n : Nat)
    (oτ : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.leaseServerAt p s A cid mid ∗ v3rpc.lessorGrantOkGM on s E ρ S G R ∗ S ∗
      auth.authPubLbM E.authMode n ∗
      context.isContext ci cd ∗ grpcRunCtx ci ∗ □ (⌜on = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) ∗ v3rpc.leaseGrantReqIs r m ∗
      v3rpc.leaseGrantReqIdOwn r m.2 ∗ ⌜R m⌝ ∗
      leaseGrantPermitM on ρ.raft ρ.kv (v3rpc.hdrBoundT (srvTLSId s) E.authMode tok) m.1 Q ∗
      realTimeLbKO ρ.kv oτ }}
    (App (App (Val (p @!! go.GoType.PointerType v3rpc.LeaseServer.ty @!! go!"LeaseGrant"))
      (Val #(GoInterface.ok ci))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ v3rpc.leaseGrantOut E cid mid resp err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ∃ id : w64,
        structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗ G m id ∗
        v3rpc.leaseGrantPromiseT ρ.kv oτ resp id ∗
        v3rpc.leaseGrantResT on (srvTLSId s) E ρ tok m.1 id Q ∗
        leaseCheckFrom (srvTLSId s) E tok n (fun _ => iprop(True))) ∗
      go_etcd_io.etcd.cache.v3.srvErrOk err }}

end spec

end EtcdGrove
end Perennial
