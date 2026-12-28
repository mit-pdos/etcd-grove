/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

`kubeAt(ctx, kc, key, rev, want, mod)`: the counter was `o` at the revision `rev` (`kubeWas`), so a `Get` there finds it.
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
abbrev kubeAt.spec : Prop :=
  ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (kc : Loc) (key : GoString) (rev m : w64)
    (o : Option EtcdKv) (Γ : DistView) (γ : KubeNames) (γh : GName) (σ₀ : KVState),
  key.length ≤ opKeyMax → kubeCnt o → (∀ v, o = some v → v.modRev = m) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ kubeCl kc Γ ∗ kubeKV (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ ∗
      kubeWas (Gg := hG.goose_globalGS) γh σ₀ key rev o }}
    (App (App (App (App (App (App (Val (@! client.kubeAt)) (Val #(GoInterface.ok ci))) (Val #kc)) (Val #key))
      (Val #rev)) (Val #(W64 (kubeN o : Int)))) (Val #m))
  {{ RET #(); levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
