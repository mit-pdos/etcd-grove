/-
`clientv3.NewWatchFromWatchClient(wc, c)` (`client/v3/watch.go`; (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient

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

/-- `NewWatchFromWatchClient(remote, c)` of any stub `remote` and a client `c` (its call options, its logger): a new
`*watcher` over `remote` with no stream (`watcherOver`), as a `Watcher`. Nothing is asked of the stub or the server:
the constructor only allocates. `NewWatcher`'s stub, over the connection, gives `isClientWatcherCore`
(`isClientWatcherCore_of_over`); `v3client.New`'s is the in-process server's adapter. (Until 2026-12-25 only the
first, with `watchStubAt` in the premise and `isClientWatcherCore` in the post.) -/
abbrev NewWatchFromWatchClient.spec : Prop :=
  ∀ (remote : GoInterface) (c : Loc) (sl : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      ⌜c ≠ null⌝ ∗ clientF c go!"callOpts" ↦□ sl ∗ isClientLogger c }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.NewWatchFromWatchClient)) (Val #remote))
      (Val #c))
  {{ (wi : GoInterface), RET #wi; ∃ (w lg : Loc),
      ⌜wi = GoInterface.ok (watcherIfaceOf w)⌝ ∗ watcherOver w remote sl lg }}

end spec

end EtcdGrove
end Perennial
