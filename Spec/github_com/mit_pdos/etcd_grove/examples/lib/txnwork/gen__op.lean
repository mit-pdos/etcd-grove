/- Lean-first (no Rocq counterpart).

`g.op(nb)` (txnwork.go): a transaction operation `Gen` draws (`opOkG`), a nested transaction's
within the budget `nb` (`node`): what it does to the forest is `Ext` of its reference (none unless
it is a nested transaction).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenDefs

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
abbrev gen.op.spec : Prop :=
  ∀ (g : Loc) (bud : Int) (ns : List NodeM) (nb : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z nb ∧ sint.Z nb ≤ 128 ∧ 0 ≤ bud⌝ }}
    (App (Val #(methods (go.GoType.PointerType gen.ty) go!"op" #g)) (Val #nb))
  {{ (o : TOp) (bud' : Int) (ns' : List NodeM), RET #o; genOwn g bud' ns' ∗
      ⌜opOkG o ∧ Ext ns ns' (refsOps [o]) bud bud' (sint.Z nb)⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
