/- Lean-first (no Rocq counterpart).

`etcdIntervals(in, from, ops)` (txnwork.go): etcd's `checkIntervals` at the pin (`etcdIntervalsL`), for an input of the workload's size. New.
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
abbrev etcdIntervals.spec : Prop :=
  ∀ (x : Input) (m : InM) (fr : w64) (osl : GoSlice) (ops : List TOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ ⌜WorkIn m ∧ -1 ≤ sint.Z fr⌝ ∗ osl ↦*□ ops }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.etcdIntervals)) (Val #x)) (Val #fr)) (Val #osl))
  {{ (ps : GoSlice) (w : wset) (ok : Bool), RET (PairV (PairV #ps #w) #ok); ps ↦*□ (etcdIntervalsL m (sint.Z fr) ops).1 ∗ wsetOwn w (etcdIntervalsL m (sint.Z fr) ops).2.1 ∗ ⌜ok = (etcdIntervalsL m (sint.Z fr) ops).2.2⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
