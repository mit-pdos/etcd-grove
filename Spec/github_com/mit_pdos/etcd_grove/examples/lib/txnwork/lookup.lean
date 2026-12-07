/- Lean-first (no Rocq counterpart).

`lookup(kvs, k)` (txnwork.go): `k`'s value and whether it is there (`lookupL`), in the sorted `kvs` (a binary search: the premise is new).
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
abbrev lookup.spec : Prop :=
  ∀ (sl : GoSlice) (es : List entry) (dq : DFrac) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} es ∗ ⌜KeysSorted es⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup')) (Val #sl)) (Val #k))
  {{ (v : VR) (ok : Bool), RET (PairV #v #ok); sl ↦*{dq} es ∗ ⌜(v, ok) = lookupL es k⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
