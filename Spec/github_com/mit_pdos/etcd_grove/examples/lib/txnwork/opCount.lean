/- Lean-first (no Rocq counterpart).

`opCount(cmps, then, els)` (txnwork.go): the most of the three lengths. New.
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
abbrev opCount.spec : Prop :=
  ∀ (a b c : GoSlice) (n1 n2 n3 : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ ⌜sint.nat a.len = n1 ∧ sint.nat b.len = n2 ∧ sint.nat c.len = n3 ∧ 0 ≤ sint.Z a.len ∧ 0 ≤ sint.Z b.len ∧ 0 ≤ sint.Z c.len⌝ }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opCount)) (Val #a)) (Val #b)) (Val #c))
  {{ RET #(W64 (max (max n1 n2) n3)); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
