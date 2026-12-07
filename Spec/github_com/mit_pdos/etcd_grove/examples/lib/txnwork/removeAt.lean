/- Lean-first (no Rocq counterpart).

`removeAt(pend, i)` (txnwork.go): a new slice without the `i`-th input (`removeAtL`), as Go values held by `ms`.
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
abbrev removeAt.spec : Prop :=
  ∀ (sl : GoSlice) (xs : List Input) (ms : List InM) (i : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*□ xs ∗ ([∗list] x;m ∈ xs;ms, inOwn x m) ∗ ⌜0 ≤ sint.Z i ∧ sint.Z i < xs.length⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.removeAt)) (Val #sl)) (Val #i))
  {{ (out : GoSlice), RET #out; ∃ ys : List Input, out ↦*□ ys ∗ [∗list] y;m ∈ ys;removeAtL ms (sint.nat i), inOwn y m }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
