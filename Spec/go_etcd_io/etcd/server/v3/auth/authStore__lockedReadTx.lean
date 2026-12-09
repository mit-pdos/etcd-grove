/-
`authStore.lockedReadTx` (`server/auth/store.go`; the fork's d52eec43e, D22k (A):
`issues/etcd-auth-snapshot-closed-backend-panic.md`). Lean-first (no Rocq counterpart); see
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

/-- `as.lockedReadTx()` (read-locks `beMu` around `as.be.ReadTx()` and the transaction's
`RLock()`): a read transaction of the backend current under `beMu`, locked (`authReadTxLocked`:
the read resource `R` turned into its held token); `beMu`'s reader slot comes back. Only after
`IsAuthEnabled()` answered true (`enabledVerdict M true`, which every caller already holds:
`CheckPassword`, `isOpPermitted` and `IsAdminPermitted` each return
before it when auth is disabled; no-mode N3 m5a, 2026-12-06, until then `⌜M.isOn = true⌝`, which the
verdict implies: #89 1d.2 N1, off, the store's invariant holds no backend read contract): so a store
that never recorded an enabled state has no reader in, and can be closed (`auth.authRd_abandon_off`).

(readclose, 2026-12-09, #84 7556515091: the fork's `dd036f082`) `beMu` stays read-locked until
`unlockReadTx` (`beHeld`), and once `Close` has set `closed` it returns `ErrAuthStoreClosed`
(`closedErrIs`) with the slot and `R` back. -/

abbrev auth.authStore.lockedReadTx.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      beRd st R M ∗ R ∗ enabledVerdict M true }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"lockedReadTx")) (Val #()))
  {{ (tx err : GoInterface), RET (PairV #tx #err);
      (closedErrIs err ∗ beRd st R M ∗ R) ∨
      (⌜err = GoInterface.nil⌝ ∗ beHeld st R M ∗ authReadTxLocked tx R M) }}

end spec

end EtcdGrove
end Perennial
