/- Lean-first (no Rocq counterpart).

`tgtCmp(a, b, target)` (txnwork.go): `tgtCmpL`, as -1, 0, 1. New.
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
abbrev tgtCmp.spec : Prop :=
  ∀ (a b : KV) (t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tgtCmp)) (Val #a)) (Val #b)) (Val #t))
  {{ RET #(ordW (tgtCmpL a b t)); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
