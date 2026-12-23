/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

`mirrorRound(cli, i, rev)`: a round of the mirror workload at the client of `newClient` (its `KV`, `kvCallsAt`, and its
`Watcher`, `watchClientAt` at the table's watcher environment), from the revision `rev` (`0`: the current one): it does
not panic, and returns a revision, or 0.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev mirrorRound.spec : Prop :=
  ∀ [π : NetProtoGS] (cl api w : Loc) (addrs : List GoString) (tg : GName) (V0 : WEnv GF) (i rev : w64)
    (Γ : DistView) (γh : GName) (σ₀ : KVState),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → addrs ≠ [] → 0 ≤ sint.Z rev →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      kvCallsAt cl api Γ ∗ watchClientAt cl w addrs (tableWEnv Γ addrs tg V0) Γ ∗
      auth.modeTag tg auth.AuthMode.off ∗ mirKV (Gg := hG.goose_globalGS) Γ.kv γh σ₀ }}
    (App (App (App (Val (@! client.mirrorRound)) (Val #cl)) (Val #i)) (Val #rev))
  {{ (r : w64), RET #r; levelTok 0 ∗ ⌜0 ≤ sint.Z r⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
