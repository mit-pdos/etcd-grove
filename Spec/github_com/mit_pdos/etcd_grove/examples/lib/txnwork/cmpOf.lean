/- Lean-first (no Rocq counterpart).

`cmpOf(c)` (txnwork.go): the client's comparison of `c` (`cmpM`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps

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
abbrev cmpOf.spec : Prop :=
  ∀ (c : Cmp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpOf)) (Val #c))
  {{ (c' : go_etcd_io.etcd.client.v3.Cmp), RET #c'; cmpAt c' (cmpM c) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
