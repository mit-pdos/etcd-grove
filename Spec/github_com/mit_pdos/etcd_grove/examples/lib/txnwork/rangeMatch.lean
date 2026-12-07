/- Lean-first (no Rocq counterpart).

`rangeMatch(o, got, gc, gm, all, mc, mm)` (txnwork.go): `rangeMatchL`. New.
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
abbrev rangeMatch.spec : Prop :=
  ∀ (o : ROpt) (g a : GoSlice) (gl al : List KV) (dq dq' : DFrac) (gc mc : w64) (gm mm : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ g ↦*{dq} gl ∗ a ↦*{dq'} al }}
    (App (App (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeMatch)) (Val #o)) (Val #g)) (Val #gc)) (Val #gm)) (Val #a)) (Val #mc)) (Val #mm))
  {{ RET #(rangeMatchL o gl gc gm al mc mm); g ↦*{dq} gl ∗ a ↦*{dq'} al }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
