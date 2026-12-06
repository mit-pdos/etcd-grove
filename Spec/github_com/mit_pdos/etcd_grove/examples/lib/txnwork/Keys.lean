/- Lean-first (no Rocq counterpart).

`Keys()` (txnwork.go): the workload's keys (`workloadKeys()`), for another workload checked against
`Model` over the same key space (etcd-dist's cache workload): a new slice of `wksL` (`k0000` to
`k1023`). Changed (kv scw): the keys are `wksL` (was `wks`, three keys), and the package is
initialized (`workloadKeys`' precondition).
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
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Keys)) (Val #()))
  {{ (out : GoSlice), RET #out; out ↦* wksL ∗ ownSliceCap GoString out (DFrac.own 1) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
