/-
`sharedBoltTx.addWait` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.addWait()`: `st.txWg.Add(1)`.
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

/-- `st.addWait()`: `st.txWg.Add(1)` on the interval's `WaitGroup` `wg`, open to readers (`wgOpen`): the
reader's budget token deposited, a share of the bbolt transaction and its receipt (`rdShare`). -/
abbrev backend.sharedBoltTx.addWait.spec : Prop :=
  ∀ (γ : BNames) (st : Loc) (dq : DFrac) (rtx : Loc) (D : Data) (wg : Loc) (γw γo γt : GName) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rwgOf st ↦{dq} wg ∗ □ wgInv γ rtx D wg γw γo γt ∗ wgOpen γw q ∗ ownToks γ.rdt 1 }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"addWait")) (Val #()))
  {{ RET #(); ∃ (k : Nat) (q' : Qp), rwgOf st ↦{dq} wg ∗ wgOpen γw q ∗ rdShare γ rtx D γo k q' }}

end spec

end EtcdGrove
end Perennial
