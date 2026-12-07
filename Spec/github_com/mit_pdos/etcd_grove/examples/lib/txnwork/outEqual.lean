/- Lean-first (no Rocq counterpart).

`outEqual(in, ops, a, b)` (txnwork.go): an output against the model's (`outEqualL`); now takes the input and the operations of the model's results.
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
abbrev outEqual.spec : Prop :=
  ∀ (x : Input) (m : InM) (osl : GoSlice) (ops : List TOp) (a b : Output) (am bm : OutM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ osl ↦*□ ops ∗ outOwn a am ∗ outOwn b bm }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.outEqual)) (Val #x)) (Val #osl)) (Val #a)) (Val #b))
  {{ RET #(outEqualL m ops am bm); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
