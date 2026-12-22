/-
`authStore.UserChangePassword` (`server/auth/store.go`): the admin side (the auth plan's S4, 2026-10-24).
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

/-- **`as.UserChangePassword(r)`** for a request naming `name` with the passwords `pw` and `hpw`,
every stored user's name a bbolt key (`userKeysOk`: the put contract's premise for the existing record
it rewrites; nomode D3, until then the request's name bounded): the step
`userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)` (`ErrUserNotFound`; `ErrNoPasswordUser` for a user with
a password whose choice `selectPassword` refuses; or the record rewritten with the same roles and
options and the revision bumped), nothing else (nomode D3 follow-up (a), 2026-11-28: until then also
`ErrNoPasswordUser` on any request). -/
abbrev auth.authStore.UserChangePassword.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name pw hpw : GoString) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗ userChangePasswordReqIs r name pw hpw ∗ ⌜userKeysOk M hs⌝ ∗ authOwn M hs ∗ authWR st M P f T Wb (BL := BL) ∗ Wb ∗ Wb ∗ tpAdmin st M ∗ srvApi.csContractA P f Pre Q Post BL ∗
      ⌜stepOk M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw)))⌝ ∗ capNextM M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserChangePassword")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); tpAdmin st M ∗ (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWR st M P f T Wb (BL := BL) ∗
      respOk etcdserverpb.AuthUserChangePasswordResponse resp err ∗ adminOut M hs (stepOf (userChangePasswordF name (selectPwOk pw hpw) (selectPwBytes pw hpw))) noExtra err }}

end spec

end EtcdGrove
end Perennial
