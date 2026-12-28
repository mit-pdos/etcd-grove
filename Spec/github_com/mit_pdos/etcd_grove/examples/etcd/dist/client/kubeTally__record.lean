/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

`t.record(old, want, succeeded, err)`: client `c`'s request `i`, to move a counter from `o` to `w`, ended; what its
answer says of it (`kubeKnow`) goes into the tally, and the client has no request in flight.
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
abbrev kubeTally.record.spec : Prop :=
  ∀ (t : Loc) (γ : KubeNames) (γv : GName) (ρ : KubeRound) (c k i o w : Nat) (s : Bool) (err : GoInterface),
  c < 4 → o ≤ 160 → w ≤ 161 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      isKubeLock t ρ.lk ∗ isKubeRound t γ ρ ∗ kubeInv (Gg := hG.goose_globalGS) γ γv ∗ kubeSh ρ kubeQ ∗
      kubeSlot (Gg := hG.goose_globalGS) γ c (k, some i) ∗ kubeIs (Gg := hG.goose_globalGS) γ i (kubeD o w) ∗
      kubeKnow γ i (kubeD o w) (kubeEnd s err) }}
    (App (App (App (App (Val (t @!! go.GoType.PointerType client.kubeTally.ty @!! go!"record"))
      (Val #(W64 (o : Int)))) (Val #(W64 (w : Int)))) (Val #s)) (Val #err))
  {{ RET #(); kubeSh ρ kubeQ ∗ kubeSlot (Gg := hG.goose_globalGS) γ c (k, none) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
