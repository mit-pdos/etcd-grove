/-
`sharedBoltTx.finishWait` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.finishWait()`: `st.txWg.Done()`.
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

/-- `st.finishWait()`: `st.txWg.Done()` on the interval's `WaitGroup` `wg`: the reader's share given back
to the interval's protocol, for its budget token. -/
abbrev backend.sharedBoltTx.finishWait.spec : Prop :=
  ∀ (γ : BNames) (st : Loc) (dq : DFrac) (rtx : Loc) (D : Data) (wg : Loc) (γw γo γt : GName) (k : Nat)
    (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rwgOf st ↦{dq} wg ∗ □ wgInv γ rtx D wg γw γo γt ∗ rdShare γ rtx D γo k q }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"finishWait")) (Val #()))
  {{ RET #(); rwgOf st ↦{dq} wg ∗ ownToks γ.rdt 1 }}

end spec

end EtcdGrove
end Perennial
