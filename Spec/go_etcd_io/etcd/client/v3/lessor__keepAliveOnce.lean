/-
`(*clientv3.lessor).keepAliveOnce(ctx, id)` (`client/v3/lease.go`; #90 E3, design `/shared/tmp/lease-keepalive.md`
§2 (b), ledger Session 55). Lean-first (`SpecPlan/`'s over its own vocabulary).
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

/-- `l.keepAliveOnce(ctx, id)` on a `*lessor` over a connection to the servers at `addr` (`lessorRemoteAtC`), for the
keep-alive stream's registration (`Up`, `Spec`, each address's) and the caller's reading `Φr` of a response's content:
one round trip on a new stream under a child of `ctx` (`LeaseKeepAlive` through the retry lease client, `Send` of
`{ID: id}`, `Recv`, the stream closed by the deferred `CloseSend` and `cancel`). On success a fresh
`*LeaseKeepAliveResponse` with the reply's `ID`/`TTL` (`keepAliveRespAt`) and `Φr` of the request sent and the reply;
otherwise `ContextError(ctx, err)` (with `nil`, or with the response when the deferred `CloseSend` fails). -/
abbrev lessor.keepAliveOnce.spec : Prop :=
  ∀ (l conn : Loc) (addr : List GoString) (Up : Nat → KaReqM → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) pbLeaseKeepAliveResponse) (Φr : KaReqM → w64 × w64 → IProp GF)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (oτ0 : Option Nat)
    (oPg0 : Option (List EntryModel)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (lessorRemoteAtC l conn addr ∗
      isGrpcStreamsMd (Req := pbLeaseKeepAliveRequest) (Rep := pbLeaseKeepAliveResponse) addr
        go!"/etcdserverpb.Lease/LeaseKeepAlive" (fun _ => Up) Spec ∗
      -- the request it sends, `{ID: id}` at ghost bounds 0, the send time `oτ0` and the grant witness `oPg0`, has the
      -- client's content at the stream's first position
      □ Up 0 ⟨id, 0, 0, oτ0, oPg0⟩ ∗
      -- what the caller makes of a first response's content: it names the request (`upAt`)
      □ (∀ a md γs Dn, Spec a md γs Dn -∗ □ ∀ r, Dn 0 r -∗
        ∃ q, upAt (Req := pbLeaseKeepAliveRequest) γs 0 q ∗ Φr q r) ∗
      -- (Session 57) `keepAliveOnce`'s `context.WithCancel(ctx)` needs it: its specs take `isContext`
      ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ _root_.Perennial.context.isContext ctx cd ∗
      -- (Session 58) a `Recv` ending at `io.EOF` returns `ContextError(ctx, io.EOF)`, which takes its status fact
      client.eofOk) }}
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"keepAliveOnce"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ r : w64 × w64, keepAliveRespAt resp r ∗ Φr ⟨id, 0, 0, oτ0, oPg0⟩ r) ∨
       -- (Session 56) `resp` unconstrained: a failed deferred `CloseSend` sets the error after the response
       (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err)) }}

end spec

end EtcdGrove
end Perennial
