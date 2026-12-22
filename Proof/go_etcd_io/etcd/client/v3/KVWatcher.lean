/-
**A watcher of etcd's KV as a persistent contract** (`client.kvWatcherW`; moved here from `dist/client/WatchWorkDefs.lean`,
#102 item 7, 2026-12-22, for the client libraries that watch: `naming`): `w.Watch(ctx, key, opts...)` with the caller's
read update of the KV, each response a read of the state (`watchStateElemPD`), its row dropped. Across machines it
holds by `kvWatcherW_of_dist`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch
public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs
public import Proof.go_etcd_io.etcd.client.v3.KVService

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3
  go_etcd_io.etcd.server.v3.etcdserver

section watcher
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A watcher of the KV `γk`** (persistent; see the file header): `watcher.Watch.spec`'s triple at the
`*watcher` `w` and `γk`, the client facts and the packages' initializations dropped. -/
def kvWatcherW (w : Loc) (γk : KVNames) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd)
      (key : GoString) (opts_sl : GoSlice) (opts : List (OpFull → OpFull)) (rev : w64)
      (Q : KVState → IProp GF),
    {{ EtcdGrove.context.watchCtx ctx ctx_desc ∗ metadata.outMD ctx om ∗ optsAt opts_sl opts ∗
        ⌜(opWatchModel key opts).isRangeWatchP rev = true ∧ ¬ opWatchPanics key opts ∧
          1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key opts)⌝ ∗
        □ (AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) }}
      (App (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!!
          go!"Watch")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
        isSpsc γw.spsc ch (watchStateElemPD γk γw (opWatchModel key opts).watchNorm Q iprop(True))
          (fun _ => iprop(True)) ∗
        spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γw.cur 0 (rev - W64 1) }})

instance kvWatcherW_persistent (w : Loc) (γk : KVNames) :
    Persistent (kvWatcherW (GF := GF) w γk) := by
  unfold kvWatcherW; infer_instance

end watcher

end client
end EtcdGrove
end Perennial
