/- `discoverySizeKey(token)` (`examples/etcd/dist/client/discovery.go`): the key of the cluster's size under the discovery token
(v3discovery's `getClusterSizeKey`). Lean-first (no Rocq counterpart). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- The key of the size of the cluster that bootstraps under `token`. -/
def discSizeKey (token : GoString) : GoString := go!"/_etcd/registry/" ++ token ++ go!"/_config/size"

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- `discoverySizeKey(token)` returns `discSizeKey token`. -/
abbrev discoverySizeKey.spec : Prop :=
  ∀ (token : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! client.discoverySizeKey)) (Val #token))
  {{ (s : GoString), RET #s; ⌜s = discSizeKey token⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
