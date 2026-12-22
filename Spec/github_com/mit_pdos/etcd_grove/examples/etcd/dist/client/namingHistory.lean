/-
`namingHistory(got, ops)`: the service's endpoints before and after each of the updates the watch channel
reported, `got`, when those are the updates sent, `ops`, in an order they can take effect in (`NmRun`): no check
fails.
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
abbrev namingHistory.spec : Prop :=
  ∀ (gsl osl : GoSlice) (ops : List (NmId × Bool)) (is : List NmId), NmRun ops is →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ updsAt gsl (is.map NmId.ups).flatten ∗ opsAt osl ops }}
    (App (App (Val (@! client.namingHistory)) (Val #gsl)) (Val #osl))
  {{ (sl : GoSlice), RET #sl; strsAt sl (nmHist is is.length) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
