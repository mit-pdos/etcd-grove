/- Lean-first (no Rocq counterpart).

`g.left(x, y)` (txnwork.go): the least of `x`, `y` and the budget left.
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
abbrev gen.left.spec : Prop :=
  ∀ (g : Loc) (bud : Int) (ns : List NodeM) (x y : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns }}
    (App (App (Val #(methods (go.GoType.PointerType gen.ty) go!"left" #g)) (Val #x)) (Val #y))
  {{ (r : w64), RET #r; genOwn g bud ns ∗ ⌜sint.Z r = min (min (sint.Z x) (sint.Z y)) bud⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
