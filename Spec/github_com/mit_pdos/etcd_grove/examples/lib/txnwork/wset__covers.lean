/- Lean-first (no Rocq counterpart).

`w.covers(k)` (txnwork.go): `coversL` (its deleted ranges' keys and ends of one length, as `wset`s are built). New.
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
abbrev wset.covers.spec : Prop :=
  ∀ (w : wset) (wm : WSetM) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ wsetOwn w wm ∗ ⌜wm.delKeys.length = wm.delEnds.length⌝ }}
    (App (Val #(methods wset.ty go!"covers" #w)) (Val #k))
  {{ RET #(coversL wm k); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
