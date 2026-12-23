/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

`mirrorWrite(cli, i)`: a round's writer: puts and deletes of keys of the workload's prefix, their outcomes ignored.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs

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
abbrev mirrorWrite.spec : Prop :=
  ∀ (cl api : Loc) (i : w64) (Γ : DistView) (γh : GName) (σ₀ : KVState),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      kvCallsAt cl api Γ ∗ mirKV (Gg := hG.goose_globalGS) Γ.kv γh σ₀ }}
    (App (App (Val (@! client.mirrorWrite)) (Val #cl)) (Val #i))
  {{ RET #(); levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
