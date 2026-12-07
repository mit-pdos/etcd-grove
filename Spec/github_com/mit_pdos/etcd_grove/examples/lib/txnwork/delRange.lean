/- Lean-first (no Rocq counterpart).

`delRange(kvs, key, end)` (txnwork.go): a new slice without the range's keys, and how many it removed (`delRangeL`).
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
abbrev delRange.spec : Prop :=
  ∀ (sl : GoSlice) (es : List entry) (dq : DFrac) (key e : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} es }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delRange)) (Val #sl)) (Val #key)) (Val #e))
  {{ (out : GoSlice) (n : w64), RET (PairV #out #n); sl ↦*{dq} es ∗ out ↦* (delRangeL es key e).1 ∗ ownSliceCap entry out (DFrac.own 1) ∗ ⌜n = (delRangeL es key e).2⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
