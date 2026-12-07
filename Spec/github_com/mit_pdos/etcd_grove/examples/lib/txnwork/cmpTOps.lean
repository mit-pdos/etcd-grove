/- Lean-first (no Rocq counterpart).

`cmpTOps(a, b)` (txnwork.go): by length, then element by element (`cmpLenLex cmpTOpO`). New.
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
abbrev cmpTOps.spec : Prop :=
  ∀ (a b : GoSlice) (al bl : List TOp) (dq dq' : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ a ↦*{dq} al ∗ b ↦*{dq'} bl }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpTOps)) (Val #a)) (Val #b))
  {{ RET #(ordW (cmpLenLex cmpTOpO al bl)); a ↦*{dq} al ∗ b ↦*{dq'} bl }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
