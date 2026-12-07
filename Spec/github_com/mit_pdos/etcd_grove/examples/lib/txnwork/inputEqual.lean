/- Lean-first (no Rocq counterpart).

`inputEqual(a, b)` (txnwork.go): `am = bm` (over the inputs' lists).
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

open Classical in
/-- See the file header. -/
abbrev inputEqual.spec : Prop :=
  ∀ (a b : Input) (am bm : InM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn a am ∗ inOwn b bm }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inputEqual)) (Val #a)) (Val #b))
  {{ RET #(decide (am = bm)); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
