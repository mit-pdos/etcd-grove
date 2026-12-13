/-
`(*clientv3.lessor).KeepAliveOnce(ctx, id)` (`client/v3/lease.go`; #90 E3, design `/shared/tmp/lease-keepalive.md`
§2 (b), ledger Session 55). Lean-first (`SpecPlan/`'s `Lease.KeepAliveOnceTriple` over its own vocabulary).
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

/-- `l.KeepAliveOnce(ctx, id)` on a `*lessor` over a connection to the servers at `addr`, at the keep-alive stream's
registration (`Up`, `Spec`) and the caller's reading `Φr` of a response's content (`lessor.keepAliveOnce.spec`'s):
`keepAliveOnce` retried until it answers or `isHaltErr` stops it. A reply (`keepAliveRespAt`, with `Φr` of the request
sent and the reply) with a positive TTL and `nil`, or with a TTL `≤ 0` and an error (`rpctypes.ErrLeaseNotFound`); or
an error and `nil`. -/
abbrev lessor.KeepAliveOnce.spec : Prop :=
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
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"KeepAliveOnce"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜resp ≠ null⌝ ∗ ∃ r : w64 × w64, keepAliveRespAt resp r ∗ Φr ⟨id, 0, 0, oτ0, oPg0⟩ r ∗
          ⌜(err = GoInterface.nil ∧ 0 < sint.Z r.2) ∨ (err ≠ GoInterface.nil ∧ sint.Z r.2 ≤ 0)⌝) ∨
       ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end EtcdGrove
end Perennial
