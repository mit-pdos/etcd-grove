/-
`aaWrong(req, step)` (`examples/etcd/dist/client/authadmin.go`): the panic of an answer that is not what the
administration requests made. It always panics, so no caller may reach it: the precondition is `False`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev aaWrong.spec : Prop :=
  ∀ (req step : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ ⌜False⌝ }}
    (App (App (Val (@! client.aaWrong)) (Val #req)) (Val #step))
  {{ RET #(); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
