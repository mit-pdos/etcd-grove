/-
`(*clientv3.watcher).newWatcherGRPCStream(inctx)` (`client/v3/watch.go`; (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
Its premise on `inctx`, `watchCtx`, includes `Value(&cancelCtxKey)` (the context sweep's fixes,
2026-11-13), which `WithCancel(&valCtx{inctx})` called (`WithCancelValCtx`) until etcd-io/etcd#22982;
`WithCancel(WithoutCancel(inctx))` does not (`WithCancelWithoutCancel`), but the watch's other
callees' premises are `watchCtx` too.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch
public import Proof.go_etcd_io.etcd.client.v3.StreamKey
public import Proof.context.WatchCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `w.newWatcherGRPCStream(inctx)` (a model context): a new gRPC watch stream of `w` (`isWGS`,
over the watcher's call options), its context `WithCancel(WithoutCancel(inctx))` (etcd-io/etcd#22982;
`WithCancel(&valCtx{inctx})` until then), with `inctx`'s outgoing
metadata (`WithCancelWithoutCancel`'s; G2, 2026-10-30), its key `streamKeyFromCtx(inctx)`'s (`streamKeyOf`),
its channels made, with its `run` started (under the thread bound `isClientWatcher` carries, which
keeps its wait group's counter below `2^31`: `InvWatchWg.lean`). -/
abbrev watcher.newWatcherGRPCStream.spec : Prop :=
  ∀ (V : WEnv GF) (w : Loc) (inctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (om : GrpcMd),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClientWatcher V w ∗ EtcdGrove.context.watchCtx inctx cs ∗
      metadata.outMD inctx om }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!! go!"newWatcherGRPCStream")) (Val #(GoInterface.ok inctx)))
  {{ (wgs : Loc), RET #wgs; ∃ (G : WgsPrm GF) (callSl : GoSlice),
      ⌜G.wgs = wgs ∧ G.w = w⌝ ∗ watcherF w go!"callOpts" ↦□ callSl ∗ isWGS V G callSl ∗
      -- (G2, 2026-10-30) the stream's context has `inctx`'s outgoing metadata, and its key is
      -- `inctx`'s (errdesc stage 1: the metadata `om` of the precondition, `G.omd`)
      ⌜G.omd = om ∧ G.ckey = streamKeyOf om⌝ }}

end spec

end EtcdGrove
end Perennial
