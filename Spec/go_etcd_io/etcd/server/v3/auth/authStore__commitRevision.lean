/-
`authStore.commitRevision` (`server/auth/store.go`): the admin side (the auth plan's S4, 2026-10-24).
Lean-first (no Rocq counterpart); see `Proof/go_etcd_io/etcd/server/v3/auth/InvAuth.lean` (the
write side's contracts) and `Steps.lean` (the model's steps).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **`as.commitRevision(tx)`** (`atomic.AddUint64(&as.revision, 1)`, then
`tx.UnsafeSaveAuthRevision(as.Revision())`) under the batch lock's token at the pending state
`sta`, whose revision is the latest recorded state's (`st0`: the atomic holds it, `revCur`), from
the authority `hs`: the step's state `bump sta` is appended (with valid permission keys; disabled
in the mode `off`), the atomic is its revision, and the token's state has the revision written
(`revAfter`: the atomic's value plus one, which in `on γa` and the off modes is the model's; in `any`
the atomic is not tied to the model). The off modes' commit needs the revision tie's owning phase
(`authOwnF`: the store's constructor; #89 1d.2). Its one write takes the backend's per-write right for it
(`saveRevRb`, at the contract's `RbA`; trivial at the default; D67 lead 22). -/
abbrev auth.authStore.commitRevision.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (ti : GoInterfaceOk) (Lk : AuthState → IProp GF → IProp GF) (Sw : AuthSess → IProp GF)
    (sta : AuthState) (X : IProp GF)
    (hs : List AuthState) (st0 : AuthState) (BL : Loc → backend.RView → IProp GF)
    (RbA : AuthState → AuthWr → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      authBatchTxLk ti M P f T Wb Lk Sw (RbA := RbA) (BL := BL) ∗ Lk sta X ∗ authOwnF M hs ∗ capNext M hs (bump sta) ∗
      saveRevRb RbA M sta ∗
      ⌜histLast M hs st0 ∧ sta.revision = st0.revision ∧ sta.revision + 1 < 2 ^ 64 ∧
        (M.isOn = true → M ≠ .any → permKeysOk sta) ∧ (M.isOn = false → M ≠ .any → sta.enabled = false)⌝ }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"commitRevision"))
      (Val #(GoInterface.ok ti)))
  {{ RET #(); ∃ rev : Nat, ⌜revAfter M sta rev⌝ ∗ Lk { sta with revision := rev } X ∗
      authOwnF M (hs ++ [bump sta]) }}

end spec

end EtcdGrove
end Perennial
