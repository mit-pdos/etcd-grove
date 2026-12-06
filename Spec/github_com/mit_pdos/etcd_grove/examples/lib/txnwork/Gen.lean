/- Lean-first (no Rocq counterpart).

`Gen(id)` (txnwork.go): `lintest`'s generator spec at `Apply`'s input (`genInOk`: a boxed `Input`
holding an input `GenIn`: `genAny`'s shapes, not `liveBugShape`). Changed: `GenIn` is over the new
inputs (`ModelLemmas.lean`), and the spec holds once the package is initialized (`isPkgInit`, what
`genFrom`'s spec takes: `Gen` calls `genFrom` and `Full`).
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev Gen.spec : Prop :=
  isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ⊢
    lintest.genSpec (GF := GF)
      (functions github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen []) genInOk

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
