/-
`namingSame(got, ups)`: whether the reported updates `got` start with those of the request `ups`.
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
abbrev namingSame.spec : Prop :=
  ∀ (gsl : GoSlice) (g : List EpUp) (sl : GoSlice) (us : List UpM), upMsOk us →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ updsAt gsl g ∗ upsAt sl us }}
    (App (App (Val (@! client.namingSame)) (Val #gsl)) (Val #sl))
  {{ (b : Bool), RET #b; ⌜b = true ↔ us.map upMUp <+: g⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
