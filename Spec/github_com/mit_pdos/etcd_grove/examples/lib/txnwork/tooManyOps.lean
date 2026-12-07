/- Lean-first (no Rocq counterpart).

`tooManyOps(in, t, budget)` (txnwork.go): etcd's `checkTxnRequest` (`tooManyOpsL`). New.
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
abbrev tooManyOps.spec : Prop :=
  ∀ (x : Input) (m : InM) (t : tx) (tm : TxM) (b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ txOwn t tm }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tooManyOps)) (Val #x)) (Val #t)) (Val #b))
  {{ RET #(tooManyOpsL m tm b); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
