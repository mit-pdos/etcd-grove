/-
`clientv3.OpResponse.Txn()` (`client/v3/kv.go`, translated for `client/v3/namespace`, #100). Lean-first (no
Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `r.Txn()`: the `OpResponse`'s `txn` field (a `*TxnResponse`). -/
abbrev OpResponse.Txn.spec : Prop :=
  ∀ (rp : Loc) (r : go_etcd_io.etcd.client.v3.OpResponse) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ rp ↦{dq} r }}
    (App (Val (rp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.OpResponse.ty @!! go!"Txn")) (Val #()))
  {{ RET #r.txn'; rp ↦{dq} r }}

end spec

end EtcdGrove
end Perennial
