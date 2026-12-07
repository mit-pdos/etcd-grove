/- Lean-first (no Rocq counterpart).

`g.opt()` (txnwork.go): a range's options `Gen` draws (`optOkG`: not `sortNoneLimit`).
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
abbrev gen.opt.spec : Prop :=
  ∀ (g : Loc) (bud : Int) (ns : List NodeM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns }}
    (App (Val #(methods (go.GoType.PointerType gen.ty) go!"opt" #g)) (Val #()))
  {{ (o : ROpt), RET #o; genOwn g bud ns ∗ ⌜optOkG o⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
