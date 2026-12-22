/-
`(*clientv3.kv).GetStream(ctx, key, opts...)` (`client/v3/kv.go`; #101 item 7, the streamed range).
Lean-first (no Rocq counterpart); SpecPlan's `kv.GetStream.spec` states it over the cluster's stream
protocol, this one over the stub's stream contract (`kVClient.RangeStream.spec`), as the client's `Watch`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.GetStreamDefs
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.google_golang_org.grpc.InvGrpcStreamer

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

/-- `kv.GetStream(ctx, key, opts...)` on a `*kv` over a connection to the servers at `addrs` (`kvObjAt`),
each registering the stream method `/etcdserverpb.KV/RangeStream` with the client's content `Up` and the
specification `Spec` (`isGrpcStreamsMd`), of which every message's content gives the caller's `G`:
`OpGet(key, opts...)` (options that do not panic and keep the range type, with their resource `R`, given
back: `optsAtRes`), then `kv.remote.RangeStream(ctx, op.toRangeRequest(), kv.callOpts...)`
(`retryKVClient.RangeStream`, the stub's `kVClient.RangeStream`: its request `m` is the operation's range
request `rangeWireOf (opGetModel key opts)`, `Up 0 m` the caller's). On an opening error, `ContextError`'s
(not nil). Else a fresh channel (`make(chan RangeStreamResponse, 1)`) that a goroutine (its own level-0
thread token, `wp_fork_level0`) alone sends on and closes: an SPSC channel from its consumer's start
(`spscConsumer γ []`, what `GetStreamToGetResponse.spec` takes), each element a chunk received on the
stream `γs` whose request is `m` (`upAt γs 0 m`), at its position, with `G`'s fact of it (`getStreamF`), or
a terminal error (`ContextError` of the stream's error, not `io.EOF`). The channel's close resource is
trivial: the goroutine also closes it after a stream error `errors.Is` takes for `io.EOF` (the error tree
`streamErr` does not exclude it), so a clean close does not say the stream ended (the last chunk does:
its header). The level-0 token comes back. -/
abbrev kv.GetStream.spec : Prop :=
  ∀ (api : Loc) (addrs : List GoString) (Up : Nat → (v3rpc.pbRangeRequestS (GF := GF)).M → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) v3rpc.pbRangeStreamResponse)
    (G : StreamNames → Nat → EtcdPb.RangeStreamRespC → IProp GF)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAt api addrs ∗
      isGrpcStreamsMd (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse) addrs
        go!"/etcdserverpb.KV/RangeStream" (fun _ => Up) Spec ∗
      (□ ∀ (a : GoString) (md : GrpcMd) (γs : StreamNames) (Dn : Nat → EtcdPb.RangeStreamRespC → IProp GF),
        ⌜a ∈ addrs⌝ -∗ Spec a md γs Dn -∗ □ ∀ (j : Nat) (m : EtcdPb.RangeStreamRespC), Dn j m -∗ G γs j m) ∗
      v3rpc.kvRangeStreamDescOk ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ optsAtRes opts_sl opts R ∗ R ∗
      Up 0 (rangeWireOf (opGetModel key opts)) ∗
      ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1 ∧ opSizeOk (opGetModel key opts)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"GetStream")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (ch : Loc) (err : GoInterface), RET (PairV #ch #err); levelTok 0 ∗ R ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : SpscNames) (γs : StreamNames),
          isSpsc γ ch (rangeStreamElem (getStreamF G γs))
            (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) ∗
          spscConsumer γ ([] : List go_etcd_io.etcd.client.v3.RangeStreamResponse) ∗
          upAt (Req := v3rpc.pbRangeRequestS) γs 0 (rangeWireOf (opGetModel key opts))) ∨
        ⌜err ≠ GoInterface.nil⌝) }}

end spec

end EtcdGrove
end Perennial
