/- Lean-first (no Rocq counterpart).

`cmpBool(a, b)` (txnwork.go): -1, 0 or 1 as `a` is below, equal to or above `b` (`false` below `true`. New).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev cmpBool.spec : Prop :=
  ∀ (a b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpBool)) (Val #a)) (Val #b))
  {{ RET #(ordW (cmpB a b)); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
