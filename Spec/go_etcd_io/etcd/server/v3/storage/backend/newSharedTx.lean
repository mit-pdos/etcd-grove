/-
`newSharedTx` (the backend, `read_tx.go`; etcd-io/etcd#22215). `newSharedTx()`: a new `sharedBoltTx` with
a new `RWMutex`, an empty buckets map, no bbolt transaction and a new `WaitGroup`, as a `sharedTx`.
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

/-- `newSharedTx()`: a new `*sharedBoltTx` `st` (as a `sharedTx`, `stIfc st`) with a new `RWMutex` `tm`, an
empty buckets map, no bbolt transaction and a new `WaitGroup`. -/
abbrev backend.newSharedTx.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend }}
    (App (Val (@! newSharedTx)) (Val #()))
  {{ (st tm : Loc) (cm : GoMap) (wg : Loc), RET #(stIfc st);
      rtmuOf st ↦ tm ∗ tm ↦ (zero_val sync.RWMutex) ∗ rtxOf st ↦ Loc.null ∗
      rbktOf st ↦ cm ∗ cm ↦$ (∅ : GMap w64 Loc) ∗ rwgOf st ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) }}

end spec

end EtcdGrove
end Perennial
