/- Lean-first (no Rocq counterpart).

`insertPend(pend, in)` (txnwork.go): `insertPendL`, a new slice. New (cacheoom, 2026-12-06).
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
abbrev insertPend.spec : Prop :=
  ∀ (sl : GoSlice) (xs : List Input) (ms : List InM) (x : Input) (xm : InM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*□ xs ∗ ([∗list] a;m ∈ xs;ms, inOwn a m) ∗ inOwn x xm ∗ ⌜xs.length + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.insertPend)) (Val #sl)) (Val #x))
  {{ (out : GoSlice), RET #out; ∃ ys : List Input, out ↦*□ ys ∗ [∗list] y;m ∈ ys;insertPendL ms xm, inOwn y m }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
