/-
`clientv3.NewWatcher(c)` (`client/v3/watch.go`; (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatcherCore
public import Perennial.ProgramLogic.Bounds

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

/-- `NewWatcher(c)` of a client `c` on the connection `V.conn` (its `conn` field, its call options,
its logger, its configuration's watch buffer limit, none: etcd#21203): a watcher over a new stub (`NewWatchClient`), without the server's facts
(`isClientWatcherCore`, D19f; `isClientWatcher_of_core` adds `watchConnFacts`). -/
abbrev NewWatcher.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31)] (V : WEnv GF) (c : Loc) (callSl : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      ⌜c ≠ null⌝ ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"conn" c ↦□ V.conn ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"callOpts" c ↦□ callSl ∗
      callSl ↦*□ vs ∗ callOptsOk vs ∗ isClientLogger c ∗
      -- (etcd#21203) its configuration's watch buffer limit, none (`clientCfgOk`)
      (∃ cfg : go_etcd_io.etcd.client.v3.Config,
        structFieldRef go_etcd_io.etcd.client.v3.Client go!"cfg" c ↦□ cfg ∗
        ⌜cfg.MaxWatcherBufferSize' = W64 0⌝) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.NewWatcher)) (Val #c))
  {{ (wi : GoInterface), RET #wi; ∃ (w wc lg : Loc),
      ⌜wi = GoInterface.ok (watcherIfaceOf w)⌝ ∗ isClientWatcherCore { V with wc := wc, lg := lg } w }}

end spec

end EtcdGrove
end Perennial
