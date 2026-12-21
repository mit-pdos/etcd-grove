/- Lean-first (no Rocq counterpart).

`holdsVR(r, c)` (txnwork.go): a comparison's verdict on a key's value (`holdsVRL`: any target, a lease
as `0`, any result).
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
abbrev holdsVR.spec : Prop :=
  ∀ (r : VR) (c : Cmp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsVR)) (Val #r)) (Val #c))
  {{ RET #(holdsVRL r c); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
