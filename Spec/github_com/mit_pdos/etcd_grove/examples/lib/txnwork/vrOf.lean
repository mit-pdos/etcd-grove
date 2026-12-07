/- Lean-first (no Rocq counterpart).

`vrOf(kv)` (txnwork.go): the `VR` of a reply's key-value `kv` (`kvOfE`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests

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
abbrev vrOf.spec : Prop :=
  ∀ (p : Loc) (v : EtcdKv),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ txn.kvIs p v }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.vrOf)) (Val #p))
  {{ RET #(kvOfE v).R'; True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
