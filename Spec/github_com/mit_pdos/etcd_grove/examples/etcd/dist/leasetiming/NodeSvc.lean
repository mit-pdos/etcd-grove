/- Lean-first (no Rocq counterpart).

`leasetiming.Node(c, caches, addr, eps, maxTTL)` (`examples/etcd/dist/leasetiming`), with the machine's share: client
machine `c`, a cache machine if `c < caches`, else a writer, listening at `addr`, with a client of the members' client
endpoints `eps` (rotated by `c`). It is safe (it never returns in Go once its client is made; the post claims nothing),
from the level token, the thread bound `NewClients` takes, `c` a valid rotation index (`Rotate`'s premise: `0 ≤ c`,
`c + len(eps) ≤ 2⁶³`), and the machine's share `ltNodePre upd N addr eps` (`NodeDefs.lean`: a view `Γ`, `membersAt`,
`svcAddr (ltSvc (upd Γ)) addr`, the node side's share `N Γ`), at the slot update `upd` of the machines' service and
the share `N`, parameters (class T's: `ltUpd γ ltEop` and `ltNodeShare γ`, `client/Shares.lean`).

The strengthened form of the interim `Node.spec` (`Node.lean`), under its own name: `NodeMain`'s kind-11 arm calls
`Node.spec` (interim, `sorry`) until `CacheOp`/`WriterOp` are proved. Two premises (ledger 2026-12-09, "the cache's
`renew`/`release` answer an empty value; `CacheOp.spec` and `Node.specSvc` take the clock tie and S3"): the share's
view's clock mirrors the clock extension's (`N Γ ⊢ clockTieInv Γ.kv`, for the share's own view, existential in
`ltNodePre`; ledger 2026-12-10, "the clock tie is a mirror invariant"), and the clock meets S3 (`ClockStepSat ReadingCond`), which `CacheOp.spec` takes. Proved in `Proof/.../NodeSvc.lean` from
`CacheOp.spec upd` and `WriterOp.spec upd`, so what is unproved is the operations' specs.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockTie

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
abbrev Node.specSvc (upd : LtUpd GF) (N : DistView → IProp GF) : Prop :=
  (∀ Γ : DistView, N Γ ⊢ clockTieInv Γ.kv) →
  ClockStepSat ReadingCond →
  ∀ (c caches : w64) (addr : GoString) (eps : GoSlice) (epsL : List GoString) (maxTTL : w64),
  0 ≤ sint.Z c → sint.Z c + epsL.length ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ eps ↦*□ epsL ∗ ⌜threadBound GF ≤ 2 ^ 30⌝ ∗ ltNodePre upd N addr epsL }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Node))
      (Val #c)) (Val #caches)) (Val #addr)) (Val #eps)) (Val #maxTTL))
  {{ RET #(); True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
