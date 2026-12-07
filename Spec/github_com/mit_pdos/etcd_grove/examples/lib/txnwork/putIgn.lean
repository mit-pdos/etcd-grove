/- Lean-first (no Rocq counterpart).

`putIgn(kvs, r, k, v, ign)` (txnwork.go): `put` with the flags `ign` (`putIgnL`). New.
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
abbrev putIgn.spec : Prop :=
  ∀ (sl : GoSlice) (es : List entry) (dq : DFrac) (r : w64) (k v : GoString) (ign : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} es ∗ ⌜KeysSorted es⌝ ∗ ⌜es.length + 1 < 2 ^ 63⌝ }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putIgn)) (Val #sl)) (Val #r)) (Val #k)) (Val #v)) (Val #ign))
  {{ (out : GoSlice), RET #out; sl ↦*{dq} es ∗ out ↦* putIgnL es r k v ign ∗ ownSliceCap entry out (DFrac.own 1) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
