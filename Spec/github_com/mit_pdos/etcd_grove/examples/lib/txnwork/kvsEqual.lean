/- Lean-first (no Rocq counterpart).

`kvsEqual(a, b)` (txnwork.go): `a = b`, key-value by key-value (`kvsEqualL`). New (#101 item 11).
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
abbrev kvsEqual.spec : Prop :=
  ∀ (sa sb : GoSlice) (la lb : List KV),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sa ↦*□ la ∗ sb ↦*□ lb }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsEqual)) (Val #sa)) (Val #sb))
  {{ RET #(kvsEqualL la lb); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
