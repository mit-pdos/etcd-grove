/-
`sharedBoltTx.clone` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.clone()`: a new `sharedBoltTx`
with `st`'s four fields, as a `sharedTx`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `st.clone()`: a new `*sharedBoltTx` `cst` holding `st`'s `txMu`, `tx`, `buckets` and `txWg`, as a
`sharedTx` (`stIfc cst`). -/
abbrev backend.sharedBoltTx.clone.spec : Prop :=
  ∀ (st : Loc) (dq : DFrac) (tm tx : Loc) (cm : GoMap) (wg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rtmuOf st ↦□ tm ∗ rtxOf st ↦{dq} tx ∗ rbktOf st ↦{dq} cm ∗ rwgOf st ↦{dq} wg }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"clone")) (Val #()))
  {{ (cst : Loc), RET #(stIfc cst); rtxOf st ↦{dq} tx ∗ rbktOf st ↦{dq} cm ∗ rwgOf st ↦{dq} wg ∗
      rtmuOf cst ↦ tm ∗ rtxOf cst ↦ tx ∗ rbktOf cst ↦ cm ∗ rwgOf cst ↦ wg }}

end spec

end EtcdGrove
end Perennial
