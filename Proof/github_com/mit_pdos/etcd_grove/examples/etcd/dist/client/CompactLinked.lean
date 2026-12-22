/-
**The compact workload of `examples/etcd/dist/client`, linked** (#50 F5, `notes/etcd-dist-plan.md` §26):
`RunCompact.wp_proof`, `checkCompactRev.wp_proof` and (#101 item 7) `checkStream.wp_proof` (the client's linked `kv.wp_GetStream`, `wp_GetStreamToGetResponse`) at their callees' linked results, the cross-machine
clientv3 calls at the client's linked `client.v3.kv.wp_Put`, `wp_Get`, `wp_Compact` (at the client's `isKv` of
the auth-off view, stage B′) and
`etcd_dist.Watch_dist.wp_proof` (N3's, reviewed: `notes/axiom-review/n3-watch-dist.md`, and under the
watcher-environment refactor `notes/axiom-review/wenv-isnewclient.md`); `Client.Close` at its existing
trust-boundary axiom. The first result resting on `Watch_dist`: `Serve_dist`'s docstring names the watch
streams (the N3 review's F4) in the same commit. No new axiom. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkCompactRev
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkStream
public import Proof.go_etcd_io.etcd.client.v3.WithLimit
public import Proof.go_etcd_io.etcd.client.v3.WithPrefix
public import Proof.go_etcd_io.etcd.client.v3.getPrefix
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_uber_org.zap.NewNop
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.context.WithTimeoutBackgroundMd
public import Proof.strconv.Itoa
public import Proof.go_etcd_io.etcd.client.v3.WithRev
public import Proof.go_etcd_io.etcd.client.v3.Client__Close
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open etcd_dist

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **compact's `checkCompactRev`, linked.** -/
theorem wp_checkCompactRev [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : checkCompactRev.spec (GF := GF) (hG := hG) :=
  checkCompactRev.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof
    context.WithTimeoutBackgroundMd.wp_proof context.wp_ErrAny WithRev.wp_proof (Watch_dist.wp_proof client.v3.watcher.wp_Watch context.wp_ErrAny)
    etcdstart.wp_CompactRev client.v3.kv.wp_Get

/-- **compact's `checkStream`, linked** (#101 item 7). -/
theorem wp_checkStream [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : checkStream.spec (GF := GF) (hG := hG) :=
  checkStream.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    github_com.goose_lang.primitive.wp_RandomUint64 EtcdGrove.WithLimit.wp_proof (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof)
    WithRev.wp_proof client.v3.kv.wp_GetStream client.v3.wp_GetStreamToGetResponse client.v3.kv.wp_Get

/-- **compact's orchestrator, linked.** -/
theorem wp_RunCompact [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : RunCompact.spec (GF := GF) (hG := hG) :=
  RunCompact.wp_proof (newClient.wp_proof zap.NewNop.wp_proof etcdstart.wp_NewClients)
    checked.wp_proof ended.wp_proof wp_checkCompactRev wp_checkStream EtcdGrove.strconv.Itoa.wp_proof
    context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    EtcdGrove.Client.Close.wp_proof WithRev.wp_proof _root_.Perennial.time.wp_AfterFunc
    _root_.Perennial.time.Timer.wp_Stop etcdstart.wp_Collect client.v3.kv.wp_Put client.v3.kv.wp_Get
    client.v3.kv.wp_Compact (Watch_dist.wp_proof client.v3.watcher.wp_Watch context.wp_ErrAny)

end linked

end etcd_dist_client
end EtcdGrove
end Perennial
