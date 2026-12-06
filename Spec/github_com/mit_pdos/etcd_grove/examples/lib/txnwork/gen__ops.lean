/- Lean-first (no Rocq counterpart).

`g.ops(n, nb)` (txnwork.go): a new slice of `n` operations `op(nb)` draws.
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
abbrev gen.ops.spec : Prop :=
  ∀ (g : Loc) (bud : Int) (ns : List NodeM) (n nb : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ genOwn g bud ns ∗
      ⌜0 ≤ sint.Z n ∧ 0 ≤ sint.Z nb ∧ sint.Z nb ≤ 128 ∧ 0 ≤ bud⌝ }}
    (App (App (Val #(methods (go.GoType.PointerType gen.ty) go!"ops" #g)) (Val #n)) (Val #nb))
  {{ (s : GoSlice) (os : List TOp) (bud' : Int) (ns' : List NodeM), RET #s; genOwn g bud' ns' ∗ s ↦* os ∗
      ⌜os.length = sint.nat n ∧ (∀ o ∈ os, opOkG o) ∧ Ext ns ns' (refsOps os) bud bud' (sint.Z nb)⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
