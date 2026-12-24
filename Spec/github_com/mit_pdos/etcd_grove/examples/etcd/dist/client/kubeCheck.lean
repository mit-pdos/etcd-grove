/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

`kubeCheck(kc, t)`, with no `kubeStep` running (every client's half at no request in flight) and the tally's counts
those recorded: it does not panic.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeTallyDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeView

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
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev kubeCheck.spec : Prop :=
  ∀ (kc t : Loc) (n : Nat → Nat) (tl : KTally) (Γ : DistView) (γ : KubeNames) (γh : GName) (σ₀ : KVState),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      kubeCl kc Γ ∗ kubeKV (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ ∗ kubeFull t γ tl ∗ kubeSeen t ∗
      [∗list] c ∈ List.range 4, kubeSlot (Gg := hG.goose_globalGS) γ c (n c, none) }}
    (App (App (Val (@! client.kubeCheck)) (Val #kc)) (Val #t))
  {{ RET #(); levelTok 0 ∗ kubeFull t γ tl ∗ kubeSeen t ∗
      [∗list] c ∈ List.range 4, kubeSlot (Gg := hG.goose_globalGS) γ c (n c, none) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
