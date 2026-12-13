/-
`leasetiming.Node(c, caches, addr, eps, maxTTL)` (`examples/etcd/dist/leasetiming`): client machine `c` of the
lease-timing workload, listening at `addr`, a cache machine if `c < caches`, else a writer, with a client of the
members' client endpoints `eps` (rotated by `c`). It is safe: it never panics (it never returns in Go once its client
is made; the post claims nothing).

`Node.specSvc` (`NodeSvc.lean`) at class T's slot update `ltUpd γ ltEop` and node share `ltNodeShare γ`
(`NodeInv.lean`), whose clock-tie premise the share discharges (`ltNodeShare_tie`): if the clock meets S3
(`ClockStepSat ReadingCond`), from the level token, the endpoints (read-only), the thread bound `NewClients` takes,
`c` a valid rotation index and the machine's share `ltNodePre (fun _ => ltUpd γ ltEop) (ltNodeShare γ) addr epsL`
(what `wlNodeShare`'s kind-11 arm holds, `client/Shares.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeSvc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeInv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist Clock
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- See the file header. -/
abbrev Node.spec : Prop :=
  ClockStepSat ReadingCond →
  ∀ (γ : LtNames) (c caches : w64) (addr : GoString) (eps : GoSlice) (epsL : List GoString) (maxTTL : w64),
  0 ≤ sint.Z c → sint.Z c + epsL.length ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ eps ↦*□ epsL ∗ ⌜threadBound GF ≤ 2 ^ 30⌝ ∗
      ltNodePre (fun _ => ltUpd γ ltEop) (ltNodeShare γ) addr epsL }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Node))
      (Val #c)) (Val #caches)) (Val #addr)) (Val #eps)) (Val #maxTTL))
  {{ RET #(); True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
