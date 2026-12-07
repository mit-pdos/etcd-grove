/- Lean-first (no Rocq counterpart).

`holdsAll(kvs, cmps)` (txnwork.go): all comparisons hold (`holdsAllL`). New.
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
abbrev holdsAll.spec : Prop :=
  ∀ (sl : GoSlice) (es : List entry) (dq : DFrac) (csl : GoSlice) (cs : List Cmp) (dq' : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} es ∗ ⌜KeysSorted es⌝ ∗ csl ↦*{dq'} cs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsAll)) (Val #sl)) (Val #csl))
  {{ RET #(holdsAllL es cs); sl ↦*{dq} es ∗ csl ↦*{dq'} cs }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
