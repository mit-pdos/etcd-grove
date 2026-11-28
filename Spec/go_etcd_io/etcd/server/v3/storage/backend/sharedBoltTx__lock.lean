/-
`sharedBoltTx.lock` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.lock()`: `st.txMu.Lock()`.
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

/-- `st.lock()`: `st.txMu.Lock()`, by a writer holding the guard of the lock's resource `R`. -/
abbrev backend.sharedBoltTx.lock.spec : Prop :=
  ∀ (st tm : Loc) (R : Qp → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rtmuOf st ↦□ tm ∗ sync.isRWMutexGuard tm R }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"lock")) (Val #()))
  {{ RET #(); sync.ownRWMutexWLocked tm R ∗ ▷ R 1 }}

end spec

end EtcdGrove
end Perennial
