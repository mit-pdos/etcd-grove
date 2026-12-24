/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

`kubeStep(kc, t)`, client `c`'s step in a round `ρ`: a read of a random counter, at most one request on it (`k` before
it), recorded, and the checks of its answer. It does not panic; it returns its share of the round's tally, with no
request in flight.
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
abbrev kubeStep.spec : Prop :=
  ∀ (kc t : Loc) (c k : Nat) (Γ : DistView) (γ : KubeNames) (γh : GName) (σ₀ : KVState) (ρ : KubeRound),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → c < 4 → k < 40 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      kubeCl kc Γ ∗ kubeKV (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ ∗ isKubeLock t ρ.lk ∗ isKubeRound t γ ρ ∗
      kubeSh ρ kubeQ ∗ kubeSlot (Gg := hG.goose_globalGS) γ c (k, none) }}
    (App (App (Val (@! client.kubeStep)) (Val #kc)) (Val #t))
  {{ RET #(); levelTok 0 ∗ kubeSh ρ kubeQ ∗
      ∃ k' : Nat, ⌜k' ≤ k + 1⌝ ∗ kubeSlot (Gg := hG.goose_globalGS) γ c (k', none) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
