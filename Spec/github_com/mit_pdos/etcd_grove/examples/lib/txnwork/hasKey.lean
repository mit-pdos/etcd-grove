/- Lean-first (no Rocq counterpart).

`hasKey(ks, k)` (txnwork.go): `k ∈ ks`. New.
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
abbrev hasKey.spec : Prop :=
  ∀ (sl : GoSlice) (ks : List GoString) (dq : DFrac) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} ks }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.hasKey)) (Val #sl)) (Val #k))
  {{ RET #(decide (k ∈ ks)); sl ↦*{dq} ks }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
