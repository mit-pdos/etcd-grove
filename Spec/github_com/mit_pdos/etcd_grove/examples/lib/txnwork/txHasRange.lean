/- Lean-first (no Rocq counterpart).

`txHasRange(in, t, f)` (txnwork.go): `txHasRangeL` for a function `f` that computes `fm` (only `sortNoneLimit` is passed). New.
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
abbrev txHasRange.spec : Prop :=
  ∀ (x : Input) (m : InM) (t : tx) (tm : TxM) (f : GoFunc) (fm : ROpt → Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ txOwn t tm ∗ □ (∀ o : ROpt, {{ True }} (App (Val #f) (Val #o)) {{ RET #(fm o); True }}) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txHasRange)) (Val #x)) (Val #t)) (Val #f))
  {{ RET #(txHasRangeL m tm fm); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
