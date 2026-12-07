/- Lean-first (no Rocq counterpart).

`nodeTx(in, from, sub)` (txnwork.go): `nodeTxL` (a node after `from`, else the empty transaction); `from` a place
(`-1` or after: below it, a node index below `0` would panic). New.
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
abbrev nodeTx.spec : Prop :=
  ∀ (x : Input) (m : InM) (fr sub : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ ⌜-1 ≤ sint.Z fr⌝ }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx)) (Val #x)) (Val #fr)) (Val #sub))
  {{ (t : tx), RET #t; txOwn t (nodeTxL m (sint.Z fr) (sint.Z sub)) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
