/- Lean-first (no Rocq counterpart).

`opOf(in, from, op)` (txnwork.go): the client's `Op` of the transaction operation `op` of the
transaction at place `from` of the input `in` (`m`): its tree `opTL m from op` (`OpPut` with
`putOpts`, `OpDelete` with `delOpts`, `OpGet` with `rangeOpts`, a nested transaction's `OpTxn` of
its node's comparisons and branches). New (the old text was over `decTOp`, without nesting).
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
abbrev opOf.spec : Prop :=
  ∀ (x : Input) (m : InM) (fr : w64) (op : TOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ inOwn x m ∗ ⌜-1 ≤ sint.Z fr⌝ }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opOf)) (Val #x))
      (Val #fr)) (Val #op))
  {{ (o : go_etcd_io.etcd.client.v3.Op), RET #o; opTAtC false o (opTL m (sint.Z fr) op) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
