/-
`(*clientv3.retryKVClient).Compact(ctx, in, opts...)` (`client/v3/retry.go`, translated for the client's `kv.Compact`, 2026-11-01). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.client.v3.Forward.Outcome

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

/-- `rkv.Compact(ctx, in, opts...)` on a `retryKVClient` over the connection `conn`
(`retryKVAt`): the stub's `Compact` with the same options (no retry policy added: the default,
`nonRepeatable`), as `retryKVClient.Put`. (The client's `kv.Compact`, 2026-11-01.) At an error, the
caller's error outcome `Ψe` (`ifcErrOutA`, as a put's; 2026-12-24: that the error is not no-space). -/
abbrev retryKVClient.Compact.specWith
    (post : (CompactRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (rkv conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (Q : CompactRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.CompactionRequest) (opts : GoSlice) (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryKVAt rkv conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" Spec ∗
      metadata.outMD ctx om ∗ reqPre conn go!"/etcdserverpb.KV/Compact" addr vs
        (attemptPre conn om Spec ⟨req.Revision', req.Physical'⟩ Q Ψe) ∗
      ctxOk ctx cd ∗ inp ↦ req ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil⌝) }}
    (App (App (App (Val (rkv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty @!!
        go!"Compact")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.CompactionRequest, inp ↦ req') ∗ post Q resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Compact" addr Ψe err)) }}

abbrev retryKVClient.Compact.specFor (fwd : Bool) : Prop := retryKVClient.Compact.specWith (GF := GF) (compactCallOutFor fwd)

abbrev retryKVClient.Compact.spec : Prop := retryKVClient.Compact.specWith (GF := GF) compactCallOut

end spec

end EtcdGrove
end Perennial
