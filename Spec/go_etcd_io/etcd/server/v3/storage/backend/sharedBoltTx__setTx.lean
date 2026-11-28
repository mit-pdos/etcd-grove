/-
`sharedBoltTx.setTx` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.setTx(tx)`: `st.tx = tx`.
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

/-- `st.setTx(tx')`: `st.tx = tx'`. -/
abbrev backend.sharedBoltTx.setTx.spec : Prop :=
  ∀ (st tx tx' : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ rtxOf st ↦ tx }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"setTx")) (Val #tx'))
  {{ RET #(); rtxOf st ↦ tx' }}

end spec

end EtcdGrove
end Perennial
