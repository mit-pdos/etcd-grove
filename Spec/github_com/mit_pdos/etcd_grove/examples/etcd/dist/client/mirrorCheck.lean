/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

`mirrorCheck(cli, m, rev)`: does not panic when the map `m` is the prefix's copy at `rev` (`mirAt`: in a state of etcd
that reached `rev`, whatever ran since), and leaves it alone.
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
abbrev mirrorCheck.spec : Prop :=
  ∀ (cl api m : Loc) (Γ : DistView) (γh : GName) (σ₀ : KVState) (M : GMap GoString client.mirrorKV) (r : Nat),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      kvCallsAt cl api Γ ∗ mirKV (Gg := hG.goose_globalGS) Γ.kv γh σ₀ ∗ m ↦$ M ∗
      mirAt (Gg := hG.goose_globalGS) γh σ₀ M r ∗ ⌜1 ≤ r ∧ r < 2 ^ 63⌝ }}
    (App (App (App (Val (@! client.mirrorCheck)) (Val #cl)) (Val #m)) (Val #(W64 (r : Int))))
  {{ (b : Bool), RET #b; levelTok 0 ∗ m ↦$ M }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
