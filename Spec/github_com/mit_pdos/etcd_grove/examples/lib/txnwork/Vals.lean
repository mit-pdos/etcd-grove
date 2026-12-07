/- Lean-first (no Rocq counterpart).

`Vals()` (txnwork.go): the workload's values (`valName(i)` for `i` below `NVals`), for another workload
checked against `Model` over the same value space (etcd-dist's cache workload's Puts): a new slice of
`valsL` (`v0` to `v7`).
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
abbrev Vals.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Vals)) (Val #()))
  {{ (out : GoSlice), RET #out; out ↦* valsL ∗ ownSliceCap GoString out (DFrac.own 1) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
