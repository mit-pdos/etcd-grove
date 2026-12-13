/-
`authStore.UserRevokeRole` (`server/auth/store.go`): the admin side (the auth plan's S4b, 2026-10-24).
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

/-- **`as.UserRevokeRole(r)`** for a request naming `name` and `role`, every stored user's name a
bbolt key (`userKeysOk`: the put contract's premise for the existing record it rewrites; nomode D3,
until then the request's name bounded): having read the flag `en` (outside `enabledMu`), the step
`userRevokeRoleF en name role`. -/
abbrev auth.authStore.UserRevokeRole.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name role : GoString) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      userRevokeRoleReqIs r name role ∗ ⌜userKeysOk M hs⌝ ∗ authOwn M hs ∗
      authWR st M P f T Wb (BL := BL) ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗
      ⌜∀ en : Bool, stepOk M hs (stepOf (userRevokeRoleF en name role))⌝ ∗
      (□ ∀ en : Bool, capNextM M hs (stepOf (userRevokeRoleF en name role))) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserRevokeRole")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWR st M P f T Wb (BL := BL) ∗
      respOk etcdserverpb.AuthUserRevokeRoleResponse resp err ∗ ∃ en : Bool, enabledVerdict M en ∗
      adminOut M hs (stepOf (userRevokeRoleF en name role)) noExtra err }}

end spec

end EtcdGrove
end Perennial
