/- Lean-first (no Rocq counterpart).

`addConfig(s, c)` (txnwork.go): on a sorted state, `addConfigL`; it may reuse `s`'s array, which it takes.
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
abbrev addConfig.spec : Prop :=
  ∀ (sl : GoSlice) (cs : List mcfg) (gs : List GCfg) (c : mcfg) (g : GCfg),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦* cs ∗ ownSliceCap mcfg sl (DFrac.own 1) ∗ ([∗list] c';g' ∈ cs;gs, cfgOwn c' g') ∗ cfgOwn c g ∗ ⌜CfgSorted gs ∧ gs.length + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.addConfig)) (Val #sl)) (Val #c))
  {{ (sl' : GoSlice) (cs' : List mcfg), RET #sl'; sl' ↦* cs' ∗ ownSliceCap mcfg sl' (DFrac.own 1) ∗ [∗list] c';g' ∈ cs';addConfigL gs g, cfgOwn c' g' }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
