/-
`(*etcdserverpb.kVClient).Compact(ctx, in, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the generated
KV stub; translated for the client's `kv.Compact`, 2026-11-01). Lean-first (no Rocq counterpart).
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

/-- `c.Compact(ctx, in, opts...)` on a stub on a connection to the server at `addr` (`kvStubAt`),
for a metadata-indexed spec `Spec` the server registered for the method and the caller's `Φ` at
every metadata an attempt may deliver (`attemptPre`), as `kVClient.Put`: `Invoke` of
`"/etcdserverpb.KV/Compact"` with `grpc.StaticMethod()` before the options, into a new
`*CompactionResponse`: the call's answer (`compactCallOutFor fwd`); the request comes back. (The client's
`kv.Compact`, 2026-11-01.) At an error, the
caller's error outcome `Ψe` (`ifcErrOutA`, as a put's; 2026-12-24: that the error is not no-space). -/
abbrev kVClient.Compact.specWith
    (post : (CompactRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (kc conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (Φ : CompactRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.CompactionRequest) (opts : GoSlice) (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (kvStubAt kc conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" Spec ∗
      metadata.outMD ctx om ∗ reqPre conn go!"/etcdserverpb.KV/Compact" addr vs
        (attemptPre conn om Spec ⟨req.Revision', req.Physical'⟩ Φ Ψe) ∗
      ctxOk ctx cd ∗ inp ↦ req ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil⌝) }}
    (App (App (App (Val (kc @!! go.GoType.PointerType etcdserverpb.kVClient.ty @!! go!"Compact"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.CompactionRequest, inp ↦ req') ∗ post Φ resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Compact" addr Ψe err)) }}

abbrev kVClient.Compact.specFor (fwd : Bool) : Prop := kVClient.Compact.specWith (GF := GF) (compactCallOutFor fwd)

abbrev kVClient.Compact.spec : Prop := kVClient.Compact.specWith (GF := GF) compactCallOut

end spec

end EtcdGrove
end Perennial
