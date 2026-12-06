/- Lean-first (no Rocq counterpart).

`g.upTo(n)` (txnwork.go): a number in `[0, n]`, for `0 ≤ n` (`pick(n + 1)`; `n + 1` must not wrap
to `0`, where `pick` panics).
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
abbrev gen.upTo.spec : Prop :=
  ∀ (g : Loc) (bud : Int) (ns : List NodeM) (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z n ∧ sint.Z n < 2 ^ 63 - 1⌝ }}
    (App (Val #(methods (go.GoType.PointerType gen.ty) go!"upTo" #g)) (Val #n))
  {{ (r : w64), RET #r; genOwn g bud ns ∗ ⌜0 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z n⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
