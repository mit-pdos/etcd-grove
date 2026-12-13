/-
`authStore.UserGrantRole` (`server/auth/store.go`): the admin side (the auth plan's S4c, 2026-10-24).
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

/-- **`as.UserGrantRole(r)`** for a request naming `user` and `role`, every stored user's
name a bbolt key (`userKeysOk`: the put contract's premise for the existing record it rewrites;
nomode D3, until then the request's name bounded), the user's roles in the latest state fewer than `2^62` (`sort.Strings`'
bound, after the append): the step `userGrantRoleR user role`. -/
abbrev auth.authStore.UserGrantRole.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (user role : GoString) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      userGrantRoleReqIs r user role ∗ ⌜userKeysOk M hs⌝ ∗ authOwn M hs ∗
      authWR st M P f T Wb (BL := BL) ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL ∗
      ⌜∀ (sta : AuthState) (u : User), histLast M hs sta → sta.users !! user = some u →
        u.length < 2 ^ 62⌝ ∗
      ⌜stepOk M hs (userGrantRoleR user role)⌝ ∗ capNextM M hs (userGrantRoleR user role) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserGrantRole")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWR st M P f T Wb (BL := BL) ∗
      respOk etcdserverpb.AuthUserGrantRoleResponse resp err ∗
      adminOut M hs (userGrantRoleR user role) noExtra err }}

end spec

end EtcdGrove
end Perennial
