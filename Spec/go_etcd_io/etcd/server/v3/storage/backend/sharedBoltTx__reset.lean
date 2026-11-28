/-
`sharedBoltTx.reset` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.reset(lg)`: if a bbolt read
transaction is open, a goroutine that waits for its readers (`txWg.Wait()`) and rolls it back; then a
new empty buckets map, no bbolt transaction, a new `WaitGroup`. (Until the PR, the goroutine was
`batchTxBuffered.unsafeCommit`'s and the fields' reset `readTx.reset`'s.)
Lean-first (no Rocq counterpart); see `ReadSide.lean` (`rollbackRes`).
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

/-- `st.reset(lg)`: with no transaction (`tx` nil) the fields only; with one, its rollback goroutine
started over the interval's resources `rollbackRes` (it exits with the thread token `Rollback` gives
back, and the fork's fresh token is the caller's). -/
abbrev backend.sharedBoltTx.reset.spec : Prop :=
  ∀ (st : Loc) (cm : GoMap) (tx wg lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rbktOf st ↦ cm ∗ rtxOf st ↦ tx ∗ rwgOf st ↦ wg ∗
      (⌜tx = Loc.null⌝ ∨ ∃ γ : BNames, rollbackRes γ tx wg) }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"reset")) (Val #lg))
  {{ (cm' : GoMap) (wg' : Loc), RET #();
      rbktOf st ↦ cm' ∗ cm' ↦$ (∅ : GMap w64 Loc) ∗ rtxOf st ↦ Loc.null ∗
      rwgOf st ↦ wg' ∗ wg' ↦ (zero_val sync.WaitGroup) ∗ (⌜tx = Loc.null⌝ ∨ threadTok) }}

end spec

end EtcdGrove
end Perennial
