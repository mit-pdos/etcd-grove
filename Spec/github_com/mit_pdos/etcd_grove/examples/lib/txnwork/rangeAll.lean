/- Lean-first (no Rocq counterpart).

`rangeAll(kvs, key, end, o)` (txnwork.go): the range's key-values, sorted, before the limit, and their count (`rangeAllL`). New.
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
abbrev rangeAll.spec : Prop :=
  ∀ (sl : GoSlice) (es : List entry) (dq : DFrac) (key e : GoString) (o : ROpt),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} es }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeAll)) (Val #sl)) (Val #key)) (Val #e)) (Val #o))
  {{ (out : GoSlice) (n : w64), RET (PairV #out #n); sl ↦*{dq} es ∗ out ↦* (rangeAllL es key e o).1 ∗ ownSliceCap KV out (DFrac.own 1) ∗ ⌜n = (rangeAllL es key e o).2⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
