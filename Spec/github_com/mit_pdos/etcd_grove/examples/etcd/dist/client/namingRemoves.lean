/-
`namingRemoves(ups, addr)`: whether the updates `ups` remove the endpoint `addr`.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev namingRemoves.spec : Prop :=
  ∀ (sl : GoSlice) (us : List UpM) (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ upsAt sl us }}
    (App (App (Val (@! client.namingRemoves)) (Val #sl)) (Val #a))
  {{ (b : Bool), RET #b; ⌜b = true ↔ upMsDels us a⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
