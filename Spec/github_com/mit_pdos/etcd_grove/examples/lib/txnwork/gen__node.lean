/- Lean-first (no Rocq counterpart).

`g.node(b)` (txnwork.go): a new nested transaction within etcd's budget `b`, at the index
`len(subs)` it returns: `Ext` of that index (`NB`: within `b`).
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
abbrev gen.node.spec : Prop :=
  ∀ (g : Loc) (bud : Int) (ns : List NodeM) (b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z b ∧ sint.Z b ≤ 128 ∧ 0 ≤ bud⌝ }}
    (App (Val #(methods (go.GoType.PointerType gen.ty) go!"node" #g)) (Val #b))
  {{ (j : w64) (bud' : Int) (ns' : List NodeM), RET #j; genOwn g bud' ns' ∗
      ⌜sint.Z j = ns.length ∧ Ext ns ns' [sint.Z j] bud bud' (sint.Z b)⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
