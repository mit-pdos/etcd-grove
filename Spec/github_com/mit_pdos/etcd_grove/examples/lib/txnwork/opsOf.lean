/- Lean-first (no Rocq counterpart).

`opsOf(in, from, ops)` (txnwork.go): a new slice of the client's `Op`s of the transaction operations
`ops` (read-only) of the transaction at place `from` of the input `in` (`m`), in order: their trees
(`opOf`'s, `opTL`). New (the old text was over `decTOp`, without nesting).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev opsOf.spec : Prop :=
  ∀ (x : Input) (m : InM) (fr : w64) (sl : GoSlice) (ops : List TOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ inOwn x m ∗ sl ↦*□ ops ∗
      ⌜-1 ≤ sint.Z fr⌝ }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opsOf)) (Val #x))
      (Val #fr)) (Val #sl))
  {{ (out : GoSlice), RET #out; opsTAt out (ops.map (opTL m (sint.Z fr))) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
