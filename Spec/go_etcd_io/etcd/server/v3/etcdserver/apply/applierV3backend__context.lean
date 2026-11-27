/-
`apply.applierV3backend.context` (backend.go; added by etcd-io/etcd#19809). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.context()`**: the `txn.TxnContext` of the applier's options (its `Logger`, `Lessor`, `KV`
and `TxnModeWriteWithSharedBuffer`), read from the options, which are read-only. -/
abbrev apply.applierV3backend.context.spec : Prop :=
  ∀ (p : Loc) (opts : ApplierOptions),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      structFieldRef applierV3backend go!"options" p ↦□ opts }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"context")) (Val #()))
  {{ RET #(go_etcd_io.etcd.server.v3.etcdserver.txn.TxnContext.mk opts.Logger' opts.Lessor' opts.KV'
      opts.TxnModeWriteWithSharedBuffer'); True }}

end spec

end EtcdGrove
end Perennial
