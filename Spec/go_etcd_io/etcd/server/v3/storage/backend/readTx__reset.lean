/-
`readTx.reset` (the backend, `read_tx.go`). `rt.reset(lg)` (etcd-io/etcd#22215: `rt.buf.reset()` and
`rt.tx.reset(lg)`, its `sharedBoltTx`'s): the read buffer reset, the transaction's rollback goroutine
started if one is open, a new empty buckets map, no bbolt transaction, a new `WaitGroup`.
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadSide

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

/-- `rt.reset(lg)` of the read transaction `rt` whose `sharedBoltTx` is `st`: the read buffer reset, a
new empty buckets map, no bbolt transaction, a new `WaitGroup`; the old transaction, if any, rolled back
by a goroutine over `rollbackRes` (as `sharedBoltTx.reset`). -/
abbrev backend.readTx.reset.spec : Prop :=
  ∀ (rt st : Loc) (R : RBuf) (cm : GoMap) (tx wg lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rstOf (baseOf rt) ↦□ stIfc st ∗
      ownRB (rbufOf (baseOf rt)) R ∗ rbktOf st ↦ cm ∗ rtxOf st ↦ tx ∗ rwgOf st ↦ wg ∗
      (⌜tx = Loc.null⌝ ∨ ∃ γ : BNames, rollbackRes γ tx wg) }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"reset")) (Val #lg))
  {{ (cm' : GoMap) (wg' : Loc), RET #(); ownRB (rbufOf (baseOf rt)) R.reset ∗
      rbktOf st ↦ cm' ∗ cm' ↦$ (∅ : GMap w64 Loc) ∗ rtxOf st ↦ Loc.null ∗
      rwgOf st ↦ wg' ∗ wg' ↦ (zero_val sync.WaitGroup) ∗ (⌜tx = Loc.null⌝ ∨ threadTok) }}

end spec

end EtcdGrove
end Perennial
