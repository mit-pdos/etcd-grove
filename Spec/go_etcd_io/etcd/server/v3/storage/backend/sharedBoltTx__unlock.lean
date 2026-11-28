/-
`sharedBoltTx.unlock` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.unlock()`: `st.txMu.Unlock()`.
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

/-- `st.unlock()`: `st.txMu.Unlock()`, by the writer that locked it through the guard. -/
abbrev backend.sharedBoltTx.unlock.spec : Prop :=
  ∀ (st tm : Loc) (R : Qp → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rtmuOf st ↦□ tm ∗ sync.ownRWMutexWLocked tm R ∗ ▷ R 1 }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"unlock")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
