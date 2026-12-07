/- Lean-first (no Rocq counterpart).

`kvsFrom(kvs)` (txnwork.go): the `KV`s of a reply's key-values (`kvOfE`), read-only.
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
abbrev kvsFrom.spec : Prop :=
  ∀ (sl : GoSlice) (ps : List Loc) (kvs : List EtcdKv),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*□ ps ∗ txn.kvsIs ps kvs }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsFrom)) (Val #sl))
  {{ (out : GoSlice), RET #out; out ↦*□ kvs.map kvOfE }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
