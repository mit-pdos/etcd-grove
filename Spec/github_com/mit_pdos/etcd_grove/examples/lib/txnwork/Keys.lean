/- Lean-first (no Rocq counterpart).

`Keys()` (etcd_txnlin.go): the workload's keys (`workloadKeys()`), for another workload checked against
`Model` over the same key space (etcd-dist's cache workload): a new slice of `wks`.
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
abbrev Keys.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Keys)) (Val #()))
  {{ (out : GoSlice), RET #out; out ↦* wks ∗ ownSliceCap GoString out (DFrac.own 1) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
