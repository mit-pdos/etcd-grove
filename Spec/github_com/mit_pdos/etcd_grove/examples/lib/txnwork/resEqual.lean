/- Lean-first (no Rocq counterpart).

`resEqual(op, x, y)` (txnwork.go): `resEqualL` (only the fields its kind answers; a range's by `rangeMatch`).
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
abbrev resEqual.spec : Prop :=
  ∀ (op : TOp) (a b : TRes) (am bm : TResM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ tresOwn a am ∗ tresOwn b bm }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.resEqual)) (Val #op)) (Val #a)) (Val #b))
  {{ RET #(resEqualL op am bm); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
