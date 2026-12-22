/-
`authStore.RoleGet` (`server/auth/store.go`): a read of the latest state (the auth plan's E2j,
2026-10-26). Lean-first (no Rocq counterpart); see `Proof/go_etcd_io/etcd/server/v3/auth/Reads.lean`
(the replies) and `InvAuth.lean` (the backend's reads, `authBackendReads`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Reads
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie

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

/-- **`as.RoleGet(r)`** for a request naming the role `name`, with the admin side's authority at
`hs`: the backend's `GetRole` (a read transaction: the hook does not run) and the reply of the
latest state (`roleGetOut`); the authority and the write resource
(`authWRxB`: the caller's own flag, cached state and backend, so what it lent or tied comes back) kept. -/
abbrev auth.authStore.RoleGet.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (r : Loc) (name : GoString) (BL : Loc → backend.RView → IProp GF)
    (bf : Bool) (sc : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      roleGetReqIs r name ∗ authOwn M hs ∗ authWRxB st M P f T Wb bf sc be BL }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleGet")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); authOwn M hs ∗ authWRxB st M P f T Wb bf sc be BL ∗
      ∃ sta : AuthState, ⌜histLast M hs sta⌝ ∗ roleGetOut sta name resp err }}

end spec

end EtcdGrove
end Perennial
