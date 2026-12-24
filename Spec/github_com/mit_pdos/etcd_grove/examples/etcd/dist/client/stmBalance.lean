/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

`stmBalance(v)`: the balance `v` says (`stmBal`), an error if it says none. `v` is any string: an attempt of the STM that will
not be committed may have read anything.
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
abbrev stmBalance.spec : Prop :=
  ∀ (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! client.stmBalance)) (Val #v))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ⌜(err = GoInterface.nil ∧ ∃ b, stmBal v = some b ∧ n = W64 b) ∨ (err ≠ GoInterface.nil ∧ stmBal v = none)⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
