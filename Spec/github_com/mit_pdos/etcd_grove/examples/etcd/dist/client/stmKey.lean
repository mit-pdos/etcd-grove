/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

`stmKey(i)`: account `i`'s key.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev stmKey.spec : Prop :=
  ∀ (i : w64), 0 ≤ sint.Z i →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! client.stmKey)) (Val #i))
  {{ RET #(stmKeyOf (sint.nat i)); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
