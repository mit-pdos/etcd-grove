/-
`authStore.unlockReadTx` (`server/auth/store.go`; the fork's `dd036f082`, readclose 2026-12-09:
`issues/etcd-read-after-backend-close-panic.md`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/auth/InvAuth.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `as.unlockReadTx(tx)` (`tx.RUnlock(); as.beMu.RUnlock()`): the transaction `lockedReadTx`
returned, unlocked by its `RUnlock` contract (`T`, its held token, back to `R`: what
`authReadTxLocked` and its variants give), and `beMu`'s hold (`beHeld`) released into its reader
slot (`beRd`). -/
abbrev auth.authStore.unlockReadTx.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (ti : GoInterfaceOk) (T : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      beHeld st R M ∗ T ∗
      □ {{ T }} (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #())) {{ RET #(); R }} }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"unlockReadTx")) (Val #(GoInterface.ok ti)))
  {{ RET #(); beRd st R M ∗ R }}

end spec

end EtcdGrove
end Perennial
