/-
`authStore.RoleList` (`server/auth/store.go`): the latest state's roles (the auth plan's E2j,
2026-10-26; all of them only below `2 ^ 63 - 1` listed, A6 (R-c), 2026-11-19). Lean-first (no Rocq counterpart); see `Proof/go_etcd_io/etcd/server/v3/auth/Reads.lean`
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

/-- **`as.RoleList(r)`**, with the admin side's authority at `hs`: the backend's `GetAllRoles` (its
batch transaction: the lock runs the hook, `Post`; two write-back tokens `Wb`, spent by its
`Unlock`, auth-schema-fix F1) and the latest state's roles' names
(`roleListOut`: every listed role only when fewer than `2 ^ 63 - 1` are listed, A6 (R-c)); the authority and the write resource
(`authWRxB`: the caller's own flag, cached state and backend, so what it lent or tied comes back) kept.
It writes nothing: any `RbA` (#102 item 5). -/
abbrev auth.authStore.RoleList.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (BL : Loc → backend.RView → IProp GF)
    (bf : Bool) (sc : AuthState) (be : AuthBackend) (RbA : AuthState → AuthWr → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      authOwn M hs ∗ authWRxB st M P f T Wb bf sc be BL RbA ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleList")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); Post ∗ authOwn M hs ∗
      authWRxB st M P f T Wb bf sc be BL RbA ∗ ∃ sta : AuthState, ⌜histLast M hs sta⌝ ∗ roleListOut sta resp err }}

end spec

end EtcdGrove
end Perennial
