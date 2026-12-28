/-
`(*clientv3.retryLeaseClient).LeaseKeepAlive(ctx, opts...)` (`client/v3/retry.go`; item 1, the client
lease). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvLessor

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `rlc.LeaseKeepAlive(ctx, opts...)` on a `*retryLeaseClient` over a stub on a connection to
`addr` serving the keep-alive stream: `rlc.lc.LeaseKeepAlive(ctx, append(opts,
withRepeatablePolicy())...)` (the options' capacity owned: the `append` may write it): a
client end of a new stream, both tokens at
`[]`, or a client error and a `nil` stream. (#90 E3, ledger Session 55) Over the servers at `addr`, as the stub's. -/
abbrev retryLeaseClient.LeaseKeepAlive.spec : Prop :=
  ∀ (rlc conn : Loc) (addr : List GoString) (Up : Nat → KaReqM → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) pbLeaseKeepAliveResponse) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryLeaseAt rlc conn ∗
      isEtcdConn conn addr ∗ isGrpcStreamsMd (Req := pbLeaseKeepAliveRequestU) (Rep := pbLeaseKeepAliveResponse) addr
        go!"/etcdserverpb.Lease/LeaseKeepAlive" (fun _ => Up) Spec ∗ ctxOk ctx cd ∗
      opts ↦*□ vs ∗ ownSliceCap GoInterface opts (DFrac.own 1) ∗ streamCallOptsOk vs) }}
    (App (App (Val (rlc @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryLeaseClient.ty @!!
        go!"LeaseKeepAlive")) (Val #(GoInterface.ok ctx))) (Val #opts))
  {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : StreamNames)
          (Md : GoString → GrpcMd → IProp GF) (Dn : GoString → GrpcMd → Nat → (w64 × w64) → IProp GF)
          (cd' : context.ContextDesc (IProp GF)),
        cliBidiStreamIs st γ pbLeaseKeepAliveRequestU pbLeaseKeepAliveResponse Up Md Dn cd' clientRes ∗
        cliSendTok (Req := pbLeaseKeepAliveRequestU) γ [] ∗
        cliRecvTok (Rep := pbLeaseKeepAliveResponse) γ [] ∗
        -- (#90 (b)) the responses' content is the registration's (`watchClient.Watch.spec`'s tie)
        □ (∀ a md, Md a md -∗ Spec a md γ (Dn a md))) ∨
      -- (phase7-s3-interceptor, 2026-11-26) an opening error (`cliOpenErr`, the stub's)
      (⌜st = GoInterface.nil⌝ ∗ cliOpenErr err)) }}

end spec

end EtcdGrove
end Perennial
