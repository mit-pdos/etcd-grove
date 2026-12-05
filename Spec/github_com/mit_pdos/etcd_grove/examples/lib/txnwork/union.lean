/- Lean-first (no Rocq counterpart).

`union(a, b)` (txnwork.go): `unionL`. New.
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
abbrev union.spec : Prop :=
  ∀ (a b : wset) (am bm : WSetM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ wsetOwn a am ∗ wsetOwn b bm ∗ ⌜am.puts.length + bm.puts.length + am.delKeys.length + bm.delKeys.length < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.union)) (Val #a)) (Val #b))
  {{ (w : wset), RET #w; wsetOwn w (unionL am bm) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
