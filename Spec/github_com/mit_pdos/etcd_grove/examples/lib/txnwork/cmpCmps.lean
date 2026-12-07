/- Lean-first (no Rocq counterpart).

`cmpCmps(a, b)` (txnwork.go): by length, then element by element (`cmpLenLex cmpCmpO`). New.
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
abbrev cmpCmps.spec : Prop :=
  ∀ (a b : GoSlice) (al bl : List Cmp) (dq dq' : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ a ↦*{dq} al ∗ b ↦*{dq'} bl }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpCmps)) (Val #a)) (Val #b))
  {{ RET #(ordW (cmpLenLex cmpCmpO al bl)); a ↦*{dq} al ∗ b ↦*{dq'} bl }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
