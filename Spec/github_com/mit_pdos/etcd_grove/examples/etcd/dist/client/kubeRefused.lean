/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

`kubeRefused(kv, rev)`, of a request made at the mod revision `rev` and refused, finding `kv`: it does not panic if the
counter is gone since `rev`, or was changed after it (`kube_newer`).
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
abbrev kubeRefused.spec : Prop :=
  ∀ (l : Loc) (o : Option EtcdKv) (rev : w64),
  (match o with
    | none => rev ≠ W64 0
    | some v => sint.Z rev < sint.Z v.modRev) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ kubernetes.kvOut l o }}
    (App (App (Val (@! client.kubeRefused)) (Val #l)) (Val #rev))
  {{ RET #(); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
