/-
`(*etcdserverpb.leaseClient).LeaseKeepAlive(ctx, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the
generated Lease stub; item 1, the client lease). Lean-first (no Rocq counterpart).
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

/-- `c.LeaseKeepAlive(ctx, opts...)` on a stub on a connection to the server at `addr`
(`leaseStubAt`, an etcd connection) serving the keep-alive stream: `NewStream` of
`"/etcdserverpb.Lease/LeaseKeepAlive"` with `grpc.StaticMethod()` before the options and the Lease
service's stream descriptor (`leaseDescOk`), wrapped in a `GenericClientStream`: the client end of
a fresh stream (both tokens at `[]`), its responses' content the registration's `Spec` (#90 (b)), or a `nil`
stream and a client error. The caller names the registration (`Up`, `Spec`). (#90 E3, ledger Session 55) Over the
servers at the addresses `addr` (`isGrpcStreamsMd`, each address's specification, as `watchClient.Watch.spec`): the
responses' content is the specification of their dispatch `Md a md`. -/
abbrev leaseClient.LeaseKeepAlive.spec : Prop :=
  ∀ (lc conn : Loc) (addr : List GoString) (Up : Nat → KaReqM → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) pbLeaseKeepAliveResponse) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (leaseStubAt lc conn ∗
      isEtcdConn conn addr ∗ isGrpcStreamsMd (Req := pbLeaseKeepAliveRequestU) (Rep := pbLeaseKeepAliveResponse) addr
        go!"/etcdserverpb.Lease/LeaseKeepAlive" (fun _ => Up) Spec ∗ leaseDescOk ∗ ctxOk ctx cd ∗
      opts ↦*□ vs ∗ streamCallOptsOk vs) }}
    (App (App (Val (lc @!! go.GoType.PointerType etcdserverpb.leaseClient.ty @!! go!"LeaseKeepAlive"))
      (Val #(GoInterface.ok ctx))) (Val #opts))
  {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : StreamNames)
          (Md : GoString → GrpcMd → IProp GF) (Dn : GoString → GrpcMd → Nat → (w64 × w64) → IProp GF)
          (cd' : context.ContextDesc (IProp GF)),
        cliBidiStreamIs st γ pbLeaseKeepAliveRequestU pbLeaseKeepAliveResponse Up Md Dn cd' clientRes ∗
        cliSendTok (Req := pbLeaseKeepAliveRequestU) γ [] ∗
        cliRecvTok (Rep := pbLeaseKeepAliveResponse) γ [] ∗
        -- (#90 (b)) the responses' content is the registration's (`watchClient.Watch.spec`'s tie)
        □ (∀ a md, Md a md -∗ Spec a md γ (Dn a md))) ∨
      -- (phase7-s3-interceptor, 2026-11-26) an opening error, without `streamErr`'s error tree
      -- (`cliOpenErr`; `notes/specs-only/ledger.md`)
      (⌜st = GoInterface.nil⌝ ∗ cliOpenErr err)) }}

end spec

end EtcdGrove
end Perennial
