/-
**The apply layer's admin steps carrying a resource of the history** (the auth plan's E2v,
2026-10-26; `notes/decisions.md`, "E2v of the auth plan"). Lean-first (no Rocq counterpart).

`AuthSteps.lean`'s `isAuthSteps` and `AuthFuel.lean`'s triples carry the store's write resource as a
constant `W`, and the step's result is the authority after the step (`auth.adminOut`,
`auth.adminOutFu`). E2s's tie of the admin side's halves of the flag and the cache to the latest
state (`auth.X.specT`) depends on the history the step produces, so here the five admin requests
`examples/lib/authwork`'s `SetUp` sends carry, besides `W`, a resource `X` of the history alongside the
authority, given back at the history after (`auth.adminOutX`): `isAuthStepsX`, the backend's
`stepSpecX`, the fueled `fuelSpecX`. The real store meets `isAuthStepsX` with `X = auth.tieRes st M`
and `W = auth.authWB st M P f T Wb ∗ auth.tpAdmin st M` (`isAuthStepsX_of_authInvT`, from E2s's
`X.specT`; `UserAdd`'s from E2y's `specTSure`: E3a, its request's password choice cannot fail,
`auth.userAddSure`, and the outcome is the step's alone).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthFuel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.TieRes
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd_tieSure
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__newHeader
public import Spec.context.WithValue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReplyRo

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver.apply
  go_etcd_io.etcd.api.v3

section pure

/-- **`AuthEnable`'s step at the flag `en` its check read** (the auth plan's E3c), that flag the
latest state's in the mode `on` (`auth.stepOf (auth.authEnableF en)` alone allows the flag of any
recorded state, which is all `AuthEnable.spec` says; with the tie, `AuthEnable.specT`, it is the
admin side's half, the latest state's). -/
def authEnableR (M : auth.AuthMode) (en : Bool) : auth.StepRel :=
  fun st o => (∀ γa, M = .on γa → st.enabled = en) ∧ auth.stepOf (auth.authEnableF en) st o

theorem stepSmall_authEnableR (M : auth.AuthMode) (en : Bool) : auth.StepSmall (authEnableR M en) :=
  fun st st' h hR => auth.stepSmall_authEnable en st st' h hR.2

/-- In the mode `on`, `authEnableR` is the model's step at the state's own flag. -/
theorem authEnableR_on (γa : auth.AuthNames) (en : Bool) (st : auth.AuthState) (o : auth.Outcome)
    (h : authEnableR (.on γa) en st o) : auth.stepOf (auth.authEnableF st.enabled) st o := by
  rw [h.1 γa rfl]; exact h.2

/-- **A flag-reading step at the flag `en` its store read** (nomode D3, 2026-11-28: `AuthDisable`,
`UserDelete`, `UserRevokeRole`, `RoleDelete`, as `authEnableR`), that flag the latest state's in the
mode `on`. -/
def flagR (M : auth.AuthMode) (en : Bool) (R : auth.StepRel) : auth.StepRel :=
  fun st o => (∀ γa, M = .on γa → st.enabled = en) ∧ R st o

theorem stepSmall_flagR (M : auth.AuthMode) (en : Bool) (R : auth.StepRel) (h : auth.StepSmall R) :
    auth.StepSmall (flagR M en R) :=
  fun st st' hs hR => h st st' hs hR.2

/-- In the mode `on`, `flagR` is the step at the state's own flag. -/
theorem flagR_on (γa : auth.AuthNames) (en : Bool) (F : Bool → auth.AuthState → auth.Outcome)
    (st : auth.AuthState) (o : auth.Outcome) (h : flagR (.on γa) en (auth.stepOf (F en)) st o) :
    auth.stepOf (F st.enabled) st o := by
  rw [h.1 γa rfl]; exact h.2

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The authority with the extra resource `X` of its history. -/
@[reducible] def ownX (M : auth.AuthMode) (X : List auth.AuthState → IProp GF)
    (h : List auth.AuthState) : IProp GF :=
  iprop(auth.authOwn M h ∗ X h)

/-- **The auth store `st`'s five `SetUp` admin operations as model steps carrying `X`** (see the
file header): as `isAuthSteps`'s, with `X hs` beside the authority and given back at the history
after (`auth.adminOutX`); and (C1's A2) its `Authenticate`, at the reader resource `RD` the apply
thread lends (`kvOwn`'s `E.RD`; the real store's `auth.authRd`). -/
def isAuthStepsX (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb RD : IProp GF) (G : Prop := True) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF),
      ⌜G⌝ -∗ {{ ⌜M.isOn = true⌝ ∗ auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜∀ en : Bool, auth.stepOk M hs (auth.stepOf (auth.authEnableF en))⌝ ∗
          auth.capNextM M hs auth.authEnableOwnR }}
        (App (Val #(methods ai.ty go!"AuthEnable" ai.v)) (Val #()))
      {{ (err : GoInterface), RET #err; W ∗ applyErrIs err ∗
          ∃ en : Bool, (Post ∨ (Pre ∗ ⌜en = true⌝)) ∗ auth.enabledVerdict M en ∗
            auth.adminOutX M (ownX M X) hs (authEnableR M en) auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString) (nob : Bool),
      ⌜G⌝ -∗ {{ auth.userAddReqIs r name nob ∗ auth.userAddSure r ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗
          auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜auth.stepOk M hs (auth.stepOf (auth.userAddF name nob))⌝ ∗
          auth.capNextM M hs (auth.stepOf (auth.userAddF name nob)) }}
        (App (Val #(methods ai.ty go!"UserAdd" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthUserAddResponse resp err ∗
          auth.adminOutX M (ownX M X) hs (auth.stepOf (auth.userAddF name nob)) auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString),
      ⌜G⌝ -∗ {{ auth.roleAddReqIs r name ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ auth.authOwn M hs ∗
          X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜auth.stepOk M hs (auth.stepOf (auth.roleAddF name))⌝ ∗
          auth.capNextM M hs (auth.stepOf (auth.roleAddF name)) }}
        (App (Val #(methods ai.ty go!"RoleAdd" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthRoleAddResponse resp err ∗
          auth.adminOutX M (ownX M X) hs (auth.stepOf (auth.roleAddF name)) auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (user role : GoString),
      ⌜G⌝ -∗ {{ auth.userGrantRoleReqIs r user role ∗ ⌜auth.userKeysOk M hs⌝ ∗
          auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜∀ (sta : auth.AuthState) (u : auth.User), auth.histLast M hs sta →
            sta.users !! user = some u → u.length < 2 ^ 62⌝ ∗
          ⌜auth.stepOk M hs (auth.userGrantRoleR user role)⌝ ∗
          auth.capNextM M hs (auth.userGrantRoleR user role) }}
        (App (Val #(methods ai.ty go!"UserGrantRole" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthUserGrantRoleResponse resp err ∗
          auth.adminOutX M (ownX M X) hs (auth.userGrantRoleR user role) auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString)
        (w : Option auth.PermW),
      ⌜G⌝ -∗ {{ auth.roleGrantPermissionReqIs r name w ∗ ⌜auth.roleKeysOk M hs⌝ ∗
          auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜auth.stepOk M hs (auth.roleGrantPermissionR name w)⌝ ∗
          auth.capNextM M hs (auth.roleGrantPermissionR name w) }}
        (App (Val #(methods ai.ty go!"RoleGrantPermission" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthRoleGrantPermissionResponse resp err ∗
          auth.adminOutX M (ownX M X) hs (auth.roleGrantPermissionR name w) auth.noExtra err }}) ∗
    -- (C1's A2) `Authenticate`, which writes nothing: at the reader resource `RD` (`IsAuthEnabled`
    -- read-locks the flag) and the context `authnCtx` (the token's index, prefix and right); its
    -- error one of the auth package's. (D67, 2026-12-13) With the no-write continuation: the caller's `Pre`
    -- alone, given back (no hook run, no close)
    □ (∀ (hs : List auth.AuthState) (Pre : IProp GF) (ctx : GoInterface)
        (name pw : GoString),
      {{ ⌜M.isOn = true⌝ ∗ RD ∗ auth.authOwn M hs ∗ X hs ∗ W ∗ Pre ∗
          auth.authnCtx M ctx name ∗ ⌜auth.userKeysOk M hs⌝ }}
        (App (App (App (Val #(methods ai.ty go!"Authenticate" ai.v)) (Val #ctx)) (Val #name))
          (Val #pw))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); Pre ∗ RD ∗
          auth.authOwn M hs ∗ X hs ∗ W ∗ auth.authenticated M hs name resp err ∗
          (⌜err = GoInterface.nil⌝ ∨ ∃ e : auth.AuthErr, ⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ auth.authErrOf e err) }}) ∗
    -- (nomode D3, 2026-11-28) the six other admin requests; the flag-reading four at the flag the
    -- store read (`flagR`), their cap at the state's own flag (`auth.ownFlagR`), as `AuthEnable`
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF),
      ⌜G⌝ -∗ {{ auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜∀ en : Bool, auth.stepOk M hs (auth.stepOf (auth.authDisableF en))⌝ ∗
          auth.capNextM M hs (auth.ownFlagR auth.authDisableF) }}
        (App (Val #(methods ai.ty go!"AuthDisable" ai.v)) (Val #()))
      {{ RET #(); W ∗ ∃ en : Bool, (Post ∨ (Pre ∗ ⌜en = false⌝)) ∗ auth.enabledVerdict M en ∗
          auth.adminOutX M (ownX M X) hs (flagR M en (auth.stepOf (auth.authDisableF en)))
            auth.noExtra GoInterface.nil }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString),
      ⌜G⌝ -∗ {{ auth.userDeleteReqIs r name ∗ auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗
          srvApi.csContractA P f Pre Q Post ∗
          ⌜∀ en : Bool, auth.stepOk M hs (auth.stepOf (auth.userDeleteF en name))⌝ ∗
          auth.capNextM M hs (auth.ownFlagR (fun en => auth.userDeleteF en name)) }}
        (App (Val #(methods ai.ty go!"UserDelete" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthUserDeleteResponse resp err ∗
          ∃ en : Bool, auth.enabledVerdict M en ∗
            auth.adminOutX M (ownX M X) hs (flagR M en (auth.stepOf (auth.userDeleteF en name)))
              auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (name pw hpw : GoString),
      ⌜G⌝ -∗ {{ auth.userChangePasswordReqIs r name pw hpw ∗
          ⌜auth.userKeysOk M hs⌝ ∗ auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗
          srvApi.csContractA P f Pre Q Post ∗
          ⌜auth.stepOk M hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw)))⌝ ∗
          auth.capNextM M hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) }}
        (App (Val #(methods ai.ty go!"UserChangePassword" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthUserChangePasswordResponse resp err ∗
          auth.adminOutX M (ownX M X) hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw)))
            auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (name role : GoString),
      ⌜G⌝ -∗ {{ auth.userRevokeRoleReqIs r name role ∗ ⌜auth.userKeysOk M hs⌝ ∗
          auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜∀ en : Bool, auth.stepOk M hs (auth.stepOf (auth.userRevokeRoleF en name role))⌝ ∗
          auth.capNextM M hs (auth.ownFlagR (fun en => auth.userRevokeRoleF en name role)) }}
        (App (Val #(methods ai.ty go!"UserRevokeRole" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthUserRevokeRoleResponse resp err ∗
          ∃ en : Bool, auth.enabledVerdict M en ∗
            auth.adminOutX M (ownX M X) hs
              (flagR M en (auth.stepOf (auth.userRevokeRoleF en name role))) auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (role : GoString),
      ⌜G⌝ -∗ {{ auth.roleDeleteReqIs r role ∗ auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗
          srvApi.csContractA P f Pre Q Post ∗
          ⌜∀ en : Bool, auth.stepOk M hs (auth.stepOf (auth.roleDeleteF en role))⌝ ∗
          auth.capNextM M hs (auth.ownFlagR (fun en => auth.roleDeleteF en role)) ∗
          ⌜∀ s : auth.AuthState, auth.histLast M hs s → ∀ n : GoString, (s.users !! n).isSome →
            n.length ≤ backend.maxKeySize⌝ }}
        (App (Val #(methods ai.ty go!"RoleDelete" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthRoleDeleteResponse resp err ∗
          ∃ en : Bool, auth.enabledVerdict M en ∗
            auth.adminOutX M (ownX M X) hs (flagR M en (auth.stepOf (auth.roleDeleteF en role)))
              auth.noExtra err }}) ∗
    □ (∀ (hs : List auth.AuthState) (Pre Q Post : IProp GF) (r : Loc) (role key rangeEnd : GoString),
      ⌜G⌝ -∗ {{ auth.roleRevokePermissionReqIs r role key rangeEnd ∗ ⌜auth.roleKeysOk M hs⌝ ∗
          auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗
          ⌜auth.stepOk M hs (auth.roleRevokePermissionR role key rangeEnd)⌝ ∗
          auth.capNextM M hs (auth.roleRevokePermissionR role key rangeEnd) }}
        (App (Val #(methods ai.ty go!"RoleRevokePermission" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ W ∗
          applyErrIs err ∗ auth.respOk etcdserverpb.AuthRoleRevokePermissionResponse resp err ∗
          auth.adminOutX M (ownX M X) hs (auth.roleRevokePermissionR role key rangeEnd)
            auth.noExtra err }}) ∗
    -- (#102 item 5) the reads of the auth queries, at the latest state
    isAuthQueriesX ai P f M X W Wb RD G)

instance isAuthStepsX_persistent (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb RD : IProp GF) (G : Prop) :
    Persistent (isAuthStepsX st P f M X W Wb RD G) := by
  unfold isAuthStepsX; infer_instance

/-- **The `*applierV3backend` `p`'s auth store's admin steps carrying `X`**
(`backendAuthSteps`'s). -/
def backendAuthStepsX (E : AEnv GF) (p : Loc) (X : List auth.AuthState → IProp GF) (W : IProp GF) (G : Prop := True) :
    IProp GF :=
  iprop(∃ opts : ApplierOptions, structFieldRef applierV3backend go!"options" p ↦□ opts ∗
    □ ∀ B : mvcc.KBReal, isAuthStepsX opts.AuthStore' (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD G)

instance backendAuthStepsX_persistent (E : AEnv GF) (p : Loc) (X : List auth.AuthState → IProp GF)
    (W : IProp GF) (G : Prop) : Persistent (backendAuthStepsX E p X W G) := by
  unfold backendAuthStepsX; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

open Iris.ProofMode in
/-- **The admin steps at a larger write resource** (the auth-on snapshot plan's Prove step,
2026-11-03): `W` is only framed by the steps, so they hold at `W ∗ Y` (the server's: the write
token's resource with its half of the backend's name, `authBkCur`). -/
theorem isAuthStepsX_frameW (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Y Wb RD : IProp GF) {G : Prop} :
    isAuthStepsX (GF := GF) st P f M X W Wb RD G ⊢ isAuthStepsX st P f M X iprop(W ∗ Y) Wb RD G := by
  iunfold isAuthStepsX
  iintro ⟨%ai, %Hai, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩
  iexists ai
  isplitr
  · ipureintro; exact Hai
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Hon, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    iapply H1 $$ %hs %Pre %Q %Post %hG [Hon Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap]
    · iframe
    iintro !> %err ⟨HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %nob %hG %Φ !> ⟨Hr, Hsure, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H2 $$ %hs %Pre %Q %Post %r %name %nob %hG [Hr Hsure Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H3 $$ %hs %Pre %Q %Post %r %name %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %user %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hu, Hok, Hcap⟩ HΦ
    iapply H4 $$ %hs %Pre %Q %Post %r %user %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hu Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %w %hG %Φ !> ⟨Hr, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H5 $$ %hs %Pre %Q %Post %r %name %w %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %ctx %name %pw %Φ !> ⟨Hon, HRD, Ho, HX, ⟨HW, HY⟩, Hcs, Hctx⟩ HΦ
    iapply H6 $$ %hs %Pre %ctx %name %pw [Hon HRD Ho HX HW Hcs Hctx]
    · iframe
    iintro !> %resp %err ⟨HPP, HRD, Ho, HX, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    iapply H7 $$ %hs %Pre %Q %Post %hG [Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap]
    · iframe
    iintro !> ⟨HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H8 $$ %hs %Pre %Q %Post %r %name %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %pw %hpw %hG %Φ !> ⟨Hr, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H9 $$ %hs %Pre %Q %Post %r %name %pw %hpw %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H10 $$ %hs %Pre %Q %Post %r %name %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %hG %Φ !> ⟨Hr, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap, Hnm⟩ HΦ
    iapply H11 $$ %hs %Pre %Q %Post %r %role %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap Hnm]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %key %re %hG %Φ !> ⟨Hr, Hn, Ho, HX, ⟨HW, HY⟩, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    iapply H12 $$ %hs %Pre %Q %Post %r %role %key %re %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    iapply HΦ
    iframe
  · iapply (isAuthQueriesX_wIso ai P f M X W iprop(W ∗ Y) Wb RD (G := G) (G' := G) id)
    iframe H13
    iintro !> ⟨HW, HY⟩
    iframe HW
    iintro HW; iframe

omit package_sem in
open Iris.ProofMode in
/-- **The admin steps at a stronger gate** (D11 (β′), ledger amendment 2, 2026-12-12): the gate is only a premise of
the writing steps, so steps at `G` are steps at any `G'` that implies it (the server's: steps the store gives at
`True`, until stage (2), weakened to the environment's `E.adminGate`). -/
theorem isAuthStepsX_gate (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb RD : IProp GF) {G G' : Prop} (h : G' → G) :
    isAuthStepsX (GF := GF) st P f M X W Wb RD G ⊢ isAuthStepsX st P f M X W Wb RD G' := by
  iunfold isAuthStepsX
  iintro ⟨%ai, %Hai, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩
  iexists ai
  isplitr
  · ipureintro; exact Hai
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG
    iapply H1 $$ %hs %Pre %Q %Post %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %nob %hG
    iapply H2 $$ %hs %Pre %Q %Post %r %name %nob %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG
    iapply H3 $$ %hs %Pre %Q %Post %r %name %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %user %role %hG
    iapply H4 $$ %hs %Pre %Q %Post %r %user %role %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %w %hG
    iapply H5 $$ %hs %Pre %Q %Post %r %name %w %(h hG)
  isplitr
  · iexact H6
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG
    iapply H7 $$ %hs %Pre %Q %Post %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG
    iapply H8 $$ %hs %Pre %Q %Post %r %name %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %pw %hpw %hG
    iapply H9 $$ %hs %Pre %Q %Post %r %name %pw %hpw %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %role %hG
    iapply H10 $$ %hs %Pre %Q %Post %r %name %role %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %hG
    iapply H11 $$ %hs %Pre %Q %Post %r %role %(h hG)
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %key %re %hG
    iapply H12 $$ %hs %Pre %Q %Post %r %role %key %re %(h hG)
  · iapply (isAuthQueriesX_wIso ai P f M X W W Wb RD h)
    iframe H13
    iintro !> HW
    iframe HW
    iintro HW; iexact HW

open Iris.ProofMode in
/-- **The admin steps at other write-back tokens** (auth-schema-fix F1, 2026-11-12): the steps only
hand their tokens `Wb` to the store, so they hold at any `Wb'` that gives a `Wb` (the server's: the
tie's backend's token, `bkWTFor E`, gives its backend's `backend.wbTok d.γB`). -/
theorem isAuthStepsX_wbMono (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb Wb' RD : IProp GF) {G : Prop} :
    □ (Wb' -∗ Wb) ∗ isAuthStepsX (GF := GF) st P f M X W Wb RD G ⊢ isAuthStepsX st P f M X W Wb' RD G := by
  iunfold isAuthStepsX
  iintro ⟨#Hc, %ai, %Hai, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩
  iexists ai
  isplitr
  · ipureintro; exact Hai
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Hon, Ho, HX, HW, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    ihave Hw3 := Hc $$ Hw3
    iapply H1 $$ %hs %Pre %Q %Post %hG [Hon Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %nob %hG %Φ !> ⟨Hr, Hsure, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H2 $$ %hs %Pre %Q %Post %r %name %nob %hG [Hr Hsure Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H3 $$ %hs %Pre %Q %Post %r %name %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %user %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hu, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H4 $$ %hs %Pre %Q %Post %r %user %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hu Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %w %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H5 $$ %hs %Pre %Q %Post %r %name %w %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iexact H6
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Ho, HX, HW, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    ihave Hw3 := Hc $$ Hw3
    iapply H7 $$ %hs %Pre %Q %Post %hG [Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H8 $$ %hs %Pre %Q %Post %r %name %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %pw %hpw %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H9 $$ %hs %Pre %Q %Post %r %name %pw %hpw %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H10 $$ %hs %Pre %Q %Post %r %name %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %hG %Φ !> ⟨Hr, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap, Hnm⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H11 $$ %hs %Pre %Q %Post %r %role %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap Hnm] HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %key %re %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave Hw1 := Hc $$ Hw1
    ihave Hw2 := Hc $$ Hw2
    iapply H12 $$ %hs %Pre %Q %Post %r %role %key %re %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap] HΦ
    iframe
  · iapply (isAuthQueriesX_wbMono ai P f M X W Wb Wb' RD)
    iframe Hc H13

/-- **An admin operation's result's error** is one the apply layer can take (`adminOut_applyErrIs`
for an authority family). -/
theorem adminOutX_applyErrIs (M : auth.AuthMode) (Own : List auth.AuthState → IProp GF)
    (hs : List auth.AuthState) (R : auth.StepRel) (extra : auth.AuthErr → Prop) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      auth.adminOutX M Own hs R extra err ⊢ auth.adminOutX M Own hs R extra err ∗ applyErrIs err := by
  iintro ⟨#Hpkg, H⟩
  unfold auth.adminOutX
  icases H with (⟨%e, %hx, Ho, #He⟩ | ⟨%s, %o, %ho, Hr⟩)
  · ihave #Ha := authErrOf_applyErrIs e err $$ [$Hpkg $He]
    isplitl
    · ileft; iexists e
      isplitr
      · ipureintro; exact hx
      iframe Ho He
    iexact Ha
  · cases o with
    | err e =>
      simp only [auth.outResX] at *
      icases Hr with ⟨Ho, #He⟩
      ihave #Ha := authErrOf_applyErrIs e err $$ [$Hpkg $He]
      isplitl
      · iright; iexists s, (auth.Outcome.err e)
        isplitr
        · ipureintro; exact ho
        simp only [auth.outResX]
        iframe Ho He
      iexact Ha
    | same =>
      simp only [auth.outResX] at *
      icases Hr with ⟨Ho, %Hn⟩
      subst Hn
      isplitl
      · iright; iexists s, auth.Outcome.same
        isplitr
        · ipureintro; exact ho
        simp only [auth.outResX]
        iframe Ho
      iapply applyErrIs_nil
    | next st' =>
      simp only [auth.outResX] at *
      icases Hr with ⟨Ho, %Hn⟩
      subst Hn
      isplitl
      · iright; iexists s, (auth.Outcome.next st')
        isplitr
        · ipureintro; exact ho
        simp only [auth.outResX]
        iframe Ho
      iapply applyErrIs_nil

/-- **An admin result's relation weakened at the latest state**. -/
theorem adminOutX_rel (M : auth.AuthMode) (Own : List auth.AuthState → IProp GF)
    (hs : List auth.AuthState) (R R' : auth.StepRel) (extra : auth.AuthErr → Prop) (err : GoInterface)
    (h : ∀ st o, auth.histLast M hs st → R st o → R' st o) :
    auth.adminOutX M Own hs R extra err ⊢ auth.adminOutX M Own hs R' extra err := by
  unfold auth.adminOutX
  iintro (⟨%e, %hx, Ho, He⟩ | ⟨%st, %o, %ho, Hr⟩)
  · ileft; iexists e; iframe Ho He; ipureintro; exact hx
  · iright; iexists st, o; iframe Hr; ipureintro; exact ⟨ho.1, h st o ho.1 ho.2⟩

open Iris.ProofMode in
/-- **The admin steps at an equivalent write resource** (nomode D3, 2026-11-28): `W` is only
framed by the steps. -/
theorem isAuthStepsX_wIso (st : GoInterface) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W W' Wb RD : IProp GF) {G : Prop} :
    □ (W -∗ W') ∗ □ (W' -∗ W) ∗ isAuthStepsX (GF := GF) st P f M X W Wb RD G ⊢
      isAuthStepsX st P f M X W' Wb RD G := by
  iintro ⟨#Ha, #Hb, Hst⟩
  iunfold isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩
  iunfold isAuthStepsX
  iexists ai
  isplitr
  · ipureintro; exact Hai
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Hon, Ho, HX, HW, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H1 $$ %hs %Pre %Q %Post %hG [Hon Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap]
    · iframe
    iintro !> %err ⟨HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %nob %hG %Φ !> ⟨Hr, Hsure, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H2 $$ %hs %Pre %Q %Post %r %name %nob %hG [Hr Hsure Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H3 $$ %hs %Pre %Q %Post %r %name %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %user %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hu, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H4 $$ %hs %Pre %Q %Post %r %user %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hu Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %w %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H5 $$ %hs %Pre %Q %Post %r %name %w %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %ctx %name %pw %Φ !> ⟨Hon, HRD, Ho, HX, HW, Hcs, Hctx⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H6 $$ %hs %Pre %ctx %name %pw [Hon HRD Ho HX HW Hcs Hctx]
    · iframe
    iintro !> %resp %err ⟨HPP, HRD, Ho, HX, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Ho, HX, HW, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H7 $$ %hs %Pre %Q %Post %hG [Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap]
    · iframe
    iintro !> ⟨HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H8 $$ %hs %Pre %Q %Post %r %name %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %pw %hpw %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H9 $$ %hs %Pre %Q %Post %r %name %pw %hpw %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H10 $$ %hs %Pre %Q %Post %r %name %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %hG %Φ !> ⟨Hr, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap, Hnm⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H11 $$ %hs %Pre %Q %Post %r %role %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap Hnm]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %key %re %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ HW
    iapply H12 $$ %hs %Pre %Q %Post %r %role %key %re %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  · iapply (isAuthQueriesX_wIso ai P f M X W W' Wb RD (G := G) (G' := G) id)
    iframe H13
    iintro !> HW
    ihave HW := Hb $$ HW
    iframe HW
    iexact Ha

/-- **`isAuthStepsX` of the real store, keeping its backend** (the auth plan's E3l): as
`isAuthStepsX_of_authInvT`, with the write resource's backend `be` kept by each step (E3l's
`X.specTB`) and a persistent fact `Ψ be` of it carried along (the server's: the half of `be` it
lent is its rest's, `authBeOn`). -/
theorem isAuthStepsX_of_authInvTB
    (hEnable : auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG))
    (hUserAdd : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG))
    (hRoleAdd : auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG))
    (hUserGrantRole : auth.authStore.UserGrantRole.specTB (GF := GF) (hG := hG))
    (hRoleGrantPermission : auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG))
    (hAuthn : auth.authStore.Authenticate.specTB (GF := GF) (hG := hG))
    (hDisable : auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG))
    (hUserDelete : auth.authStore.UserDelete.specTB (GF := GF) (hG := hG))
    (hChangePassword : auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG))
    (hUserRevokeRole : auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG))
    (hRoleDelete : auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG))
    (hRoleRevokePermission : auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG))
    (hQueries : authQueryLaws (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : auth.AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (Ψ : go_etcd_io.etcd.server.v3.auth.AuthBackend → IProp GF) [hΨ : ∀ be, Persistent (Ψ be)] {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ⊢
      isAuthStepsX (auth.authIface st) P f M (auth.tieRes st M)
        iprop((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, ((auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗
          auth.authWBackendOk be M P f T Wb) ∗ T) ∗ Ψ be) ∗ auth.tpAdmin st M) Wb (auth.authRd st R M) G := by
  iintro ⟨#Hpkg, #Hinv⟩
  iunfold isAuthStepsX
  iexists (interface.mk (go.GoType.PointerType auth.authStore.ty) #st)
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %hs %Pre %Q %Post %_ %Φ !> ⟨%Hon, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hw3, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave #Hcap := auth.capNextM_authEnableOwn_at M hs b0
      (fun γa hM stl hl => by subst hM; exact ((Ht stl hl).1).symm) $$ Hcap
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hEnable st R M P f T Wb hs Pre Q Post b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR HA Hw1 Hw2 Hw3 Hcs]
    · iframe; iframe #; ipureintro; exact ⟨Hon, Hok⟩
    iintro !> %err ⟨%b, %sc, HA, HWR, %en, %Hen, HPP, #Hv, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ err b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    -- (E3c) the flag read is the admin side's half, tied to the latest state
    ihave Hout := adminOutX_rel M _ hs _ (authEnableR M en) _ err
      (fun stl o hl hR => ⟨fun γa hM => by
        subst hM; subst Hen; exact ((Ht stl hl).1).symm, hR⟩) $$ Hout
    icases adminOutX_applyErrIs M _ hs _ _ err $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HA Ha
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexists en; iframe HPP Hv; iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %nob %_ %Φ !> ⟨#Hr, #Hsure, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hUserAdd st R M P f T Wb hs Pre Q Post r name nob b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ err b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    icases adminOutX_applyErrIs M _ hs _ _ err $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %_ %Φ !> ⟨#Hr, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hRoleAdd st R M P f T Wb hs Pre Q Post r name b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ err b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    icases adminOutX_applyErrIs M _ hs _ _ err $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %user %role %_ %Φ !> ⟨#Hr, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hb, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hUserGrantRole st R M P f T Wb hs Pre Q Post r user role b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      isplitr
      · ipureintro; exact Hb
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ err b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    icases adminOutX_applyErrIs M _ hs _ _ err $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %w %_ %Φ !> ⟨#Hr, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hRoleGrantPermission st R M P f T Wb hs Pre Q Post r name w b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ err b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    icases adminOutX_applyErrIs M _ hs _ _ err $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexact Hout
  -- (C1's A2) `Authenticate`: the store's `specTB`, which keeps the backend and the halves
  isplitr
  · iintro !> %hs %Pre %ctx %name %pw %Φ !> ⟨%Hon, HRD, Ho, HX, ⟨⟨%be, ⟨⟨Hbe, #Hok⟩, HT⟩, #HΨ⟩, HA⟩, Hcs, Hctx, %Hkeys⟩ HΦ
    ihave #Hgu := auth.authGetUserOk_of_wbackendOk be M P f T Wb _ _ $$ Hok
    iunfold auth.authRd at HRD
    icases HRD with ⟨Hen, HRD'⟩
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxU st M T b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply (hAuthn st R M T hs Pre ctx name pw b0 sc0 be) $$ [Hen Ho HWR Hcs Hctx]
    · iframe; iframe #; ipureintro; exact Hkeys
    iintro !> %resp %err ⟨HPP, Hen, Ho, HWR, Hau, #He⟩
    iunfold auth.authWRxU at HWR
    icases HWR with ⟨⟨Hbe, -⟩, HT, Hfl, -, Hca, -⟩
    iapply HΦ
    iframe HPP Ho Hau He HA
    isplitl [Hen HRD']
    · iunfold auth.authRd; iframe
    isplitl [Hfl Hca]
    · iunfold auth.tieRes; iexists b0, sc0; iframe; iframe #; ipureintro; exact Ht
    iexists be; iframe Hbe Hok HT HΨ
  isplitr
  · iintro !> %hs %Pre %Q %Post %_ %Φ !> ⟨Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hw3, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave #Hcap := auth.capNextM_ownFlag_at M hs _ b0
      (fun γa hM stl hl => by subst hM; exact ((Ht stl hl).1).symm) $$ Hcap
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hDisable st R M P f T Wb hs Pre Q Post b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR HA Hw1 Hw2 Hw3 Hcs]
    · iframe; iframe #; ipureintro; exact Hok
    iintro !> ⟨%b, %sc, HA, HWR, %en, %Hen, HPP, #Hv, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    ihave Hout := adminOutX_rel M _ hs _ (flagR M en (auth.stepOf (auth.authDisableF en))) _ _
      (fun stl o hl hR => ⟨fun γa hM => by
        subst hM; subst Hen; exact ((Ht stl hl).1).symm, hR⟩) $$ Hout
    iapply HΦ
    iframe HA
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexists en; iframe HPP Hv; iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %_ %Φ !> ⟨#Hr, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave #Hcap := auth.capNextM_ownFlag_at M hs _ b0
      (fun γa hM stl hl => by subst hM; exact ((Ht stl hl).1).symm) $$ Hcap
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hUserDelete st R M P f T Wb hs Pre Q Post r name b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR HA Hw1 Hw2 Hcs]
    · iframe; iframe #; ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HA, HPP, HWR, Hresp, %en, %Hen, #Hv, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    ihave Hout := adminOutX_rel M _ hs _ (flagR M en (auth.stepOf (auth.userDeleteF en name))) _ _
      (fun stl o hl hR => ⟨fun γa hM => by
        subst hM; subst Hen; exact ((Ht stl hl).1).symm, hR⟩) $$ Hout
    icases adminOutX_applyErrIs M _ hs _ _ _ $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexists en; iframe Hv; iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %pw %hpw %_ %Φ !> ⟨#Hr, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hChangePassword st R M P f T Wb hs Pre Q Post r name pw hpw b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR HA Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HA, HPP, HWR, Hresp, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    icases adminOutX_applyErrIs M _ hs _ _ _ $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %role %_ %Φ !> ⟨#Hr, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave #Hcap := auth.capNextM_ownFlag_at M hs _ b0
      (fun γa hM stl hl => by subst hM; exact ((Ht stl hl).1).symm) $$ Hcap
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hUserRevokeRole st R M P f T Wb hs Pre Q Post r name role b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, %en, %Hen, #Hv, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    ihave Hout := adminOutX_rel M _ hs _ (flagR M en (auth.stepOf (auth.userRevokeRoleF en name role))) _ _
      (fun stl o hl hR => ⟨fun γa hM => by
        subst hM; subst Hen; exact ((Ht stl hl).1).symm, hR⟩) $$ Hout
    icases adminOutX_applyErrIs M _ hs _ _ _ $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexists en; iframe Hv; iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %_ %Φ !> ⟨#Hr, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap, %Hnm⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave #Hcap := auth.capNextM_ownFlag_at M hs _ b0
      (fun γa hM stl hl => by subst hM; exact ((Ht stl hl).1).symm) $$ Hcap
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hRoleDelete st R M P f T Wb hs Pre Q Post r role b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; ipureintro; exact ⟨Hok, Hnm⟩
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, %en, %Hen, #Hv, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    ihave Hout := adminOutX_rel M _ hs _ (flagR M en (auth.stepOf (auth.roleDeleteF en role))) _ _
      (fun stl o hl hR => ⟨fun γa hM => by
        subst hM; subst Hen; exact ((Ht stl hl).1).symm, hR⟩) $$ Hout
    icases adminOutX_applyErrIs M _ hs _ _ _ $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexists en; iframe Hv; iexact Hout
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %key %re %_ %Φ !> ⟨#Hr, %Hn, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxB st M P f T Wb b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hRoleRevokePermission st R M P f T Wb hs Pre Q Post r role key re b0 sc0 be (fun _ _ => iprop(True))) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #; isplitr
      · ipureintro; exact Hn
      ipureintro; exact Hok
    iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨Hbe, HT, Hfl, #Hev', Hca, #Hs'⟩
    ihave Hout := auth.adminOutP_tieRes st M hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
    · iframe; iframe #
    icases adminOutX_applyErrIs M _ hs _ _ _ $$ [$Hpkg $Hout] with ⟨Hout, #Ha⟩
    iapply HΦ
    iframe HPP HA Ha Hresp
    isplitl [Hbe HT]
    · iexists be; iframe Hbe HT HΨ
    iexact Hout
  · iapply (isAuthQueriesX_of_authInv hQueries st R M P f T _ Wb)
    iframe Hpkg Hinv
    iintro !> ⟨⟨%be, ⟨⟨Hbe, #Hok⟩, HT⟩, #HΨ⟩, HA⟩
    iexists be
    iframe Hbe HT
    isplitr
    · iintro !>; iapply (auth.authGetUserOk_of_wbackendOk _ M P f T Wb _ _) $$ Hok
    isplitr
    · iintro !> -; iexact Hok
    iintro Hbe HT
    iframe HA; iexists be; iframe Hbe Hok HT HΨ

/-- (I-A, I-L; zeldovich-4, codex-1 #92 7688440732) **`isAuthStepsX` of the real store, with the write contract outside
the write resource and under the gate**: as `isAuthStepsX_of_authInvTB`, at the write resource without the contract
(the store's half of `be`, the token, `Ψ be`, the provider's admin share), the contract given persistently at every `be`
with `Ψ be` under the gate `G` (the writing steps' premise), and the backend's `GetUser` unconditionally (what
`Authenticate` reads). At a gate that does not hold (the server's apply thread at `srvPr`), nothing of the write
contract is needed. -/
theorem isAuthStepsX_of_authInvTBU
    (hEnable : auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG))
    (hUserAdd : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG))
    (hRoleAdd : auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG))
    (hUserGrantRole : auth.authStore.UserGrantRole.specTB (GF := GF) (hG := hG))
    (hRoleGrantPermission : auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG))
    (hAuthn : auth.authStore.Authenticate.specTB (GF := GF) (hG := hG))
    (hDisable : auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG))
    (hUserDelete : auth.authStore.UserDelete.specTB (GF := GF) (hG := hG))
    (hChangePassword : auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG))
    (hUserRevokeRole : auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG))
    (hRoleDelete : auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG))
    (hRoleRevokePermission : auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG))
    (hQueries : authQueryLaws (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : auth.AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (Ψ : go_etcd_io.etcd.server.v3.auth.AuthBackend → IProp GF) [hΨ : ∀ be, Persistent (Ψ be)] {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ∗
      □ (⌜G⌝ -∗ ∀ be, Ψ be -∗ auth.authWBackendOk be M P f T Wb) ∗
      □ (∀ be, Ψ be -∗ auth.authGetUserOk be M T) ⊢
      isAuthStepsX (auth.authIface st) P f M (auth.tieRes st M)
        iprop((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, (auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ T) ∗
          Ψ be) ∗ auth.tpAdmin st M) Wb (auth.authRd st R M) G := by
  iintro ⟨#Hpkg, #Hinv, #Hwr, #Hgu⟩
  ihave #Hold := isAuthStepsX_of_authInvTB hEnable hUserAdd hRoleAdd hUserGrantRole hRoleGrantPermission hAuthn
    hDisable hUserDelete hChangePassword hUserRevokeRole hRoleDelete hRoleRevokePermission hQueries st R M P f T Wb Ψ (G := G)
    $$ [$Hpkg $Hinv]
  iunfold isAuthStepsX at Hold
  icases Hold with ⟨%ai, %Hai, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩
  have hai : GoInterface.ok (interface.mk (go.GoType.PointerType auth.authStore.ty) #st) = GoInterface.ok ai := Hai
  injection hai with hai
  subst hai
  ihave #Ha : iprop(□ (((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, ((auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗
          auth.authWBackendOk be M P f T Wb) ∗ T) ∗ Ψ be) ∗ auth.tpAdmin st M) -∗ ((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, (auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ T) ∗
          Ψ be) ∗ auth.tpAdmin st M))) $$ []
  · iintro !> ⟨⟨%be, ⟨⟨Hbe, -⟩, HT⟩, #HΨ⟩, HA⟩
    iframe HA; iexists be; iframe Hbe HT HΨ
  ihave #Hb : iprop(□ (⌜G⌝ -∗ ((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, (auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ T) ∗
          Ψ be) ∗ auth.tpAdmin st M) -∗ ((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, ((auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗
          auth.authWBackendOk be M P f T Wb) ∗ T) ∗ Ψ be) ∗ auth.tpAdmin st M))) $$ []
  · iintro !> %hG ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩
    ihave #Hok := Hwr $$ %hG %be HΨ
    iframe HA; iexists be; iframe Hbe Hok HT HΨ
  iunfold isAuthStepsX
  iexists (interface.mk (go.GoType.PointerType auth.authStore.ty) #st)
  isplitr
  · ipureintro; exact Hai
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Hon, Ho, HX, HW, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H1 $$ %hs %Pre %Q %Post %hG [Hon Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap]
    · iframe
    iintro !> %err ⟨HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %nob %hG %Φ !> ⟨Hr, Hsure, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H2 $$ %hs %Pre %Q %Post %r %name %nob %hG [Hr Hsure Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H3 $$ %hs %Pre %Q %Post %r %name %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %user %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hu, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H4 $$ %hs %Pre %Q %Post %r %user %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hu Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %w %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H5 $$ %hs %Pre %Q %Post %r %name %w %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %ctx %name %pw %Φ !> ⟨%Hon, HRD, Ho, HX, ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩, Hcs, Hctx, %Hkeys⟩ HΦ
    ihave #Hgu := Hgu $$ %be HΨ
    iunfold auth.authRd at HRD
    icases HRD with ⟨Hen, HRD'⟩
    iunfold auth.tieRes at HX
    icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
    ihave HWR : auth.authWRxU st M T b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply (hAuthn st R M T hs Pre ctx name pw b0 sc0 be) $$ [Hen Ho HWR Hcs Hctx]
    · iframe; iframe #; ipureintro; exact Hkeys
    iintro !> %resp %err ⟨HPP, Hen, Ho, HWR, Hau, #He⟩
    iunfold auth.authWRxU at HWR
    icases HWR with ⟨⟨Hbe, -⟩, HT, Hfl, -, Hca, -⟩
    iapply HΦ
    iframe HPP Ho Hau He HA
    isplitl [Hen HRD']
    · iunfold auth.authRd; iframe
    isplitl [Hfl Hca]
    · iunfold auth.tieRes; iexists b0, sc0; iframe; iframe #; ipureintro; exact Ht
    iexists be; iframe Hbe HT HΨ
  isplitr
  · iintro !> %hs %Pre %Q %Post %hG %Φ !> ⟨Ho, HX, HW, Hw1, Hw2, Hw3, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H7 $$ %hs %Pre %Q %Post %hG [Ho HX HW Hw1 Hw2 Hw3 Hcs Hok Hcap]
    · iframe
    iintro !> ⟨HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %hG %Φ !> ⟨Hr, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H8 $$ %hs %Pre %Q %Post %r %name %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %pw %hpw %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H9 $$ %hs %Pre %Q %Post %r %name %pw %hpw %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %name %role %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H10 $$ %hs %Pre %Q %Post %r %name %role %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %hG %Φ !> ⟨Hr, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap, Hnm⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H11 $$ %hs %Pre %Q %Post %r %role %hG [Hr Ho HX HW Hw1 Hw2 Hcs Hok Hcap Hnm]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  isplitr
  · iintro !> %hs %Pre %Q %Post %r %role %key %re %hG %Φ !> ⟨Hr, Hn, Ho, HX, HW, Hw1, Hw2, Hcs, Hok, Hcap⟩ HΦ
    ihave HW := Hb $$ %hG HW
    iapply H12 $$ %hs %Pre %Q %Post %r %role %key %re %hG [Hr Hn Ho HX HW Hw1 Hw2 Hcs Hok Hcap]
    · iframe
    iintro !> %resp %err ⟨HPP, HW, Hrest⟩
    ihave HW := Ha $$ HW
    iapply HΦ
    iframe
  · iapply (isAuthQueriesX_of_authInv hQueries st R M P f T _ Wb)
    iframe Hpkg Hinv
    iintro !> ⟨⟨%be, ⟨Hbe, HT⟩, #HΨ⟩, HA⟩
    iexists be
    iframe Hbe HT
    isplitr
    · iintro !>; iapply Hgu $$ %be HΨ
    isplitr
    · iintro !> %hG; iapply Hwr $$ %hG %be HΨ
    iintro Hbe HT
    iframe HA; iexists be; iframe Hbe HT HΨ

/-- **`isAuthStepsX` of the real store** at `st`, with `X = auth.tieRes st M` and the write
resource but the halves (`auth.authWB`) with the provider's admin share: `isAuthStepsX_of_authInvTB`
at a trivial `Ψ` (nomode D3, 2026-11-28: until then a proof of its own from E2s's `X.specT`). -/
theorem isAuthStepsX_of_authInvT
    (hEnable : auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG))
    (hUserAdd : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG))
    (hRoleAdd : auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG))
    (hUserGrantRole : auth.authStore.UserGrantRole.specTB (GF := GF) (hG := hG))
    (hRoleGrantPermission : auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG))
    (hAuthn : auth.authStore.Authenticate.specTB (GF := GF) (hG := hG))
    (hDisable : auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG))
    (hUserDelete : auth.authStore.UserDelete.specTB (GF := GF) (hG := hG))
    (hChangePassword : auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG))
    (hUserRevokeRole : auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG))
    (hRoleDelete : auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG))
    (hRoleRevokePermission : auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG))
    (hQueries : authQueryLaws (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : auth.AuthMode) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF) {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ⊢
      isAuthStepsX (auth.authIface st) P f M (auth.tieRes st M)
        iprop(auth.authWB st M P f T Wb ∗ auth.tpAdmin st M) Wb (auth.authRd st R M) G := by
  iintro ⟨#Hpkg, #Hinv⟩
  ihave #H := isAuthStepsX_of_authInvTB hEnable hUserAdd hRoleAdd hUserGrantRole
    hRoleGrantPermission hAuthn hDisable hUserDelete hChangePassword hUserRevokeRole hRoleDelete
    hRoleRevokePermission hQueries st R M P f T Wb (fun _ => iprop(True)) (G := G) $$ [$Hpkg $Hinv]
  iapply (isAuthStepsX_wIso (auth.authIface st) P f M (auth.tieRes st M)
    iprop((∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, ((auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗
      auth.authWBackendOk be M P f T Wb) ∗ T) ∗ iprop(True)) ∗ auth.tpAdmin st M)
    iprop(auth.authWB st M P f T Wb ∗ auth.tpAdmin st M) Wb (auth.authRd st R M) (G := G))
  isplitr
  · iintro !> ⟨⟨%be, ⟨Hbe, HT⟩, -⟩, HA⟩
    iframe HA
    iunfold auth.authWB
    iframe HT
    iexists be; iexact Hbe
  isplitr
  · iintro !> ⟨HW, HA⟩
    iframe HA
    iunfold auth.authWB at HW
    icases HW with ⟨⟨%be, Hbe⟩, HT⟩
    iexists be
    iframe Hbe HT
  iexact H

end proof


section stepSpecs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`a.UserAdd(r)` performs the model's step carrying `X`** (`UserAdd.stepSpec`'s). -/
abbrev applierV3backend.UserAdd.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString) (nob : Bool),
    name.length ≤ backend.maxKeySize →
    auth.stepOk E.authMode hs (auth.stepOf (auth.userAddF name nob)) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userAddReqIs r name nob ∗
        auth.userAddSure r ∗ auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.stepOf (auth.userAddF name nob)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserAdd")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX E.authMode (ownX E.authMode X) hs (auth.stepOf (auth.userAddF name nob)) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserAddRespC resp err }}

/-- **`a.RoleAdd(r)` performs the model's step carrying `X`** (`RoleAdd.stepSpec`'s). -/
abbrev applierV3backend.RoleAdd.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString),
    name.length ≤ backend.maxKeySize →
    auth.stepOk E.authMode hs (auth.stepOf (auth.roleAddF name)) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleAddReqIs r name ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.stepOf (auth.roleAddF name)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleAdd")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX E.authMode (ownX E.authMode X) hs (auth.stepOf (auth.roleAddF name)) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleAddRespC resp err }}

/-- **`a.UserGrantRole(r)` performs the model's step carrying `X`** (`UserGrantRole.stepSpec`'s). -/
abbrev applierV3backend.UserGrantRole.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (user role : GoString),
    auth.userKeysOk E.authMode hs →
    (∀ (sta : auth.AuthState) (u : auth.User), auth.histLast E.authMode hs sta →
      sta.users !! user = some u → u.length < 2 ^ 62) →
    auth.stepOk E.authMode hs (auth.userGrantRoleR user role) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userGrantRoleReqIs r user role ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.userGrantRoleR user role) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserGrantRole")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX E.authMode (ownX E.authMode X) hs (auth.userGrantRoleR user role) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserGrantRoleRespC resp err }}

/-- **`a.RoleGrantPermission(r)` performs the model's step carrying `X`** (`RoleGrantPermission.stepSpec`'s). -/
abbrev applierV3backend.RoleGrantPermission.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString) (w : Option auth.PermW),
    auth.roleKeysOk E.authMode hs →
    auth.stepOk E.authMode hs (auth.roleGrantPermissionR name w) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleGrantPermissionReqIs r name w ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.roleGrantPermissionR name w) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleGrantPermission")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX E.authMode (ownX E.authMode X) hs (auth.roleGrantPermissionR name w) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleGrantPermissionRespC resp err }}

/-- **`a.AuthEnable()` performs the model's step carrying `X`** (`AuthEnable.stepSpec`'s). -/
abbrev applierV3backend.AuthEnable.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState),
    E.authMode.isOn = true →
    (∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.authEnableF en))) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs auth.authEnableOwnR ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"AuthEnable")) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (en = true) ∗
        auth.enabledVerdict E.authMode en ∗
        auth.adminOutX E.authMode (ownX E.authMode X) hs (authEnableR E.authMode en) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthEnableRespC resp err }}

/-- **`a.UserAdd(r)` in the mode `on γa`, from the fuel, carrying `X`** (`UserAdd.fuelSpec`'s). -/
abbrev applierV3backend.UserAdd.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString) (nob : Bool),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 → name.length ≤ backend.maxKeySize →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userAddReqIs r name nob ∗
        auth.userAddSure r ∗ auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.stepOf (auth.userAddF name nob)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserAdd")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs (auth.stepOf (auth.userAddF name nob)) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserAddRespC resp err }}

/-- **`a.RoleAdd(r)` in the mode `on γa`, from the fuel, carrying `X`** (`RoleAdd.fuelSpec`'s). -/
abbrev applierV3backend.RoleAdd.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 → name.length ≤ backend.maxKeySize →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleAddReqIs r name ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.stepOf (auth.roleAddF name)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleAdd")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs (auth.stepOf (auth.roleAddF name)) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleAddRespC resp err }}

/-- **`a.UserGrantRole(r)` in the mode `on γa`, from the fuel, carrying `X`** (`UserGrantRole.fuelSpec`'s). -/
abbrev applierV3backend.UserGrantRole.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (user role : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    utf8Valid role →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userGrantRoleReqIs r user role ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.userGrantRoleR user role) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserGrantRole")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs (auth.userGrantRoleR user role) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserGrantRoleRespC resp err }}

/-- **`a.RoleGrantPermission(r)` in the mode `on γa`, from the fuel, carrying `X`** (`RoleGrantPermission.fuelSpec`'s). -/
abbrev applierV3backend.RoleGrantPermission.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString) (w : Option auth.PermW),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleGrantPermissionReqIs r name w ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.roleGrantPermissionR name w) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleGrantPermission")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs (auth.roleGrantPermissionR name w) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleGrantPermissionRespC resp err }}

/-- **`a.AuthEnable()` in the mode `on γa`, from the fuel, carrying `X`**. -/
abbrev applierV3backend.AuthEnable.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs auth.authEnableOwnR ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"AuthEnable")) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (en = true) ∗
        auth.enabledVerdict E.authMode en ∗
        auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs
          (authEnableR E.authMode en) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthEnableRespC resp err }}

/-- **`a.AuthDisable()` performs the model's step carrying `X`** (`AuthDisable.stepSpec`'s; nomode D3). -/
abbrev applierV3backend.AuthDisable.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState),
    (∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.authDisableF en))) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.ownFlagR auth.authDisableF) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"AuthDisable")) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (en = false) ∗
        auth.enabledVerdict E.authMode en ∗
        auth.adminOutX E.authMode (ownX E.authMode X) hs (flagR E.authMode en (auth.stepOf (auth.authDisableF en))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthDisableRespC resp err }}

/-- **`a.UserDelete(r)` performs the model's step carrying `X`** (`UserDelete.stepSpec`'s; nomode D3). -/
abbrev applierV3backend.UserDelete.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString),
    (∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.userDeleteF en name))) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userDeleteReqIs r name ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.ownFlagR (fun en => auth.userDeleteF en name)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserDelete")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, auth.enabledVerdict E.authMode en ∗
        auth.adminOutX E.authMode (ownX E.authMode X) hs (flagR E.authMode en (auth.stepOf (auth.userDeleteF en name))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserDeleteRespC resp err }}

/-- **`a.UserChangePassword(r)` performs the model's step carrying `X`** (`UserChangePassword.stepSpec`'s; nomode D3). -/
abbrev applierV3backend.UserChangePassword.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name pw hpw : GoString),
    auth.userKeysOk E.authMode hs →
    auth.stepOk E.authMode hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userChangePasswordReqIs r name pw hpw ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserChangePassword")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX E.authMode (ownX E.authMode X) hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserChangePasswordRespC resp err }}

/-- **`a.UserRevokeRole(r)` performs the model's step carrying `X`** (`UserRevokeRole.stepSpec`'s; nomode D3). -/
abbrev applierV3backend.UserRevokeRole.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name role : GoString),
    auth.userKeysOk E.authMode hs →
    (∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.userRevokeRoleF en name role))) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userRevokeRoleReqIs r name role ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.ownFlagR (fun en => auth.userRevokeRoleF en name role)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserRevokeRole")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, auth.enabledVerdict E.authMode en ∗
        auth.adminOutX E.authMode (ownX E.authMode X) hs (flagR E.authMode en (auth.stepOf (auth.userRevokeRoleF en name role))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserRevokeRoleRespC resp err }}

/-- **`a.RoleDelete(r)` performs the model's step carrying `X`** (`RoleDelete.stepSpec`'s; nomode D3). -/
abbrev applierV3backend.RoleDelete.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (role : GoString),
    (∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.roleDeleteF en role))) →
    (∀ s : auth.AuthState, auth.histLast E.authMode hs s → ∀ n : GoString, (s.users !! n).isSome →
      n.length ≤ backend.maxKeySize) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleDeleteReqIs r role ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.ownFlagR (fun en => auth.roleDeleteF en role)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleDelete")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, auth.enabledVerdict E.authMode en ∗
        auth.adminOutX E.authMode (ownX E.authMode X) hs (flagR E.authMode en (auth.stepOf (auth.roleDeleteF en role))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleDeleteRespC resp err }}

/-- **`a.RoleRevokePermission(r)` performs the model's step carrying `X`** (`RoleRevokePermission.stepSpec`'s; nomode D3). -/
abbrev applierV3backend.RoleRevokePermission.stepSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF) (p r : Loc) (log : mvcc.Log)
    (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (role key rangeEnd : GoString),
    auth.roleKeysOk E.authMode hs →
    auth.stepOk E.authMode hs (auth.roleRevokePermissionR role key rangeEnd) →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleRevokePermissionReqIs r role key rangeEnd ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM E.authMode hs (auth.roleRevokePermissionR role key rangeEnd) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleRevokePermission")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX E.authMode (ownX E.authMode X) hs (auth.roleRevokePermissionR role key rangeEnd) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleRevokePermissionRespC resp err }}

/-- **`a.AuthDisable()` in the mode `on γa`, from the fuel, carrying `X`** (`AuthDisable.fuelSpec`'s; nomode D3). -/
abbrev applierV3backend.AuthDisable.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.ownFlagR auth.authDisableF) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"AuthDisable")) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (en = false) ∗
        auth.enabledVerdict E.authMode en ∗
        auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs
          (flagR E.authMode en (auth.stepOf (auth.authDisableF en))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthDisableRespC resp err }}

/-- **`a.UserDelete(r)` in the mode `on γa`, from the fuel, carrying `X`** (`UserDelete.fuelSpec`'s; nomode D3). -/
abbrev applierV3backend.UserDelete.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userDeleteReqIs r name ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.ownFlagR (fun en => auth.userDeleteF en name)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserDelete")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, auth.enabledVerdict E.authMode en ∗
        auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs
          (flagR E.authMode en (auth.stepOf (auth.userDeleteF en name))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserDeleteRespC resp err }}

/-- **`a.UserChangePassword(r)` in the mode `on γa`, from the fuel, carrying `X`** (`UserChangePassword.fuelSpec`'s; nomode D3). -/
abbrev applierV3backend.UserChangePassword.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name pw hpw : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userChangePasswordReqIs r name pw hpw ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserChangePassword")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserChangePasswordRespC resp err }}

/-- **`a.UserRevokeRole(r)` in the mode `on γa`, from the fuel, carrying `X`** (`UserRevokeRole.fuelSpec`'s; nomode D3). -/
abbrev applierV3backend.UserRevokeRole.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (name role : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.userRevokeRoleReqIs r name role ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.ownFlagR (fun en => auth.userRevokeRoleF en name role)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserRevokeRole")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, auth.enabledVerdict E.authMode en ∗
        auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs
          (flagR E.authMode en (auth.stepOf (auth.userRevokeRoleF en name role))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthUserRevokeRoleRespC resp err }}

/-- **`a.RoleDelete(r)` in the mode `on γa`, from the fuel, carrying `X`** (`RoleDelete.fuelSpec`'s; nomode D3). -/
abbrev applierV3backend.RoleDelete.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (role : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleDeleteReqIs r role ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.ownFlagR (fun en => auth.roleDeleteF en role)) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleDelete")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      ∃ en : Bool, auth.enabledVerdict E.authMode en ∗
        auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs
          (flagR E.authMode en (auth.stepOf (auth.roleDeleteF en role))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleDeleteRespC resp err }}

/-- **`a.RoleRevokePermission(r)` in the mode `on γa`, from the fuel, carrying `X`** (`RoleRevokePermission.fuelSpec`'s; nomode D3). -/
abbrev applierV3backend.RoleRevokePermission.fuelSpecX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (role key rangeEnd : GoString),
    E.authMode = .on γa → receiptBound GF ≤ 2 ^ 48 →
    G →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ auth.roleRevokePermissionReqIs r role key rangeEnd ∗
        auth.authOwnFu γa hs ∗ X hs ∗ ⧗ 1 ∗ W ∗ apply.bkWTFor E ∗ apply.bkWTFor E ∗
        auth.capNextM (.on γa) hs (auth.roleRevokePermissionR role key rangeEnd) ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleRevokePermission")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ X h)) hs (auth.roleRevokePermissionR role key rangeEnd) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
        apply.adminRespRo EtcdPb.pbAuthRoleRevokePermissionRespC resp err }}

/-- **What an `Authenticate` returns, with auth on** (C1's A2, 2026-10-28): an error (one of the
auth package's, `auth.authErrOf`; `ErrAuthNotEnabled` only with auth off at a recorded state,
`auth.notEnabled`, #84 part 2 (a5)) and no response; or no error and the response, frozen (the reply
is complete when the backend returns it: `resp.Header = a.newHeader()` is its last write, and
nothing writes it later; #81 R-W D10, ledger 2026-12-05): its `Header`, the header's fields and
its `Token` read-only, both levels' hidden cells in protobuf's invariant (`EtcdPb.authenticateRespRoC`),
no unknown fields, its token issued to `name` (`auth.tokIssued`) at a positive index
(`auth.tokIdxPos`: `<prefix>.<x>`, `x ≥ 1`; #84 part 2 authnPos A′, 2026-12-08). (The margin: `x` is the
entry's index - 1; no client needs it.) -/
def authnOut (γa : auth.AuthNames) (name : GoString) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ (∃ e : auth.AuthErr, ⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ auth.authErrOf e err) ∗
      auth.notEnabled (.on γa) err) ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
      EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name ∗
        ⌜auth.tokIdxPos c.token⌝)

/-- **`a.Authenticate(r)` with auth on, carrying `X`** (C1's A2, 2026-10-28): the store's
`Authenticate` (`isAuthStepsX`'s) at a context holding the consistent index `x` that
`ConsistentIndex()` returns under the resource it borrows from the critical section's precondition
(`ciSplitAt`) and the request's token prefix, with the right to issue `<prefix>.<x>`
(`auth.tokFresh`), the prefix one the provider makes (`auth.tokPrefixOk`, 2026-10-30), `x` positive
(`1 ≤ x`: after the bootstrap conf change, P1 of #84 part 2 authnPos, 2026-12-08); the
authority, `X` and `W` back as they were (it writes nothing), the result `authnOut`. (D67, 2026-12-13) At any read
`BLf` the caller's contract lends the hook (the KV arm's `bkRd` included): the hook is not run. Every stored user's
name a bbolt key (`auth.userKeysOk`, from the fuel; landing B1 of #91, 2026-12-23). -/
abbrev applierV3backend.Authenticate.specX : Prop :=
  ∀ (G : Prop) (E : AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (hs : List auth.AuthState) (am : AuthenticateModel) (x : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF),
    E.authMode = .on γa → auth.tokPrefixOk am.simpleToken → 1 ≤ uint.Z x → auth.userKeysOk E.authMode hs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.backendIs E Ch p ∗ backendAuthStepsX E p X W G ∗ authenticateIs r am ∗
        ciSplitAt E Pre x ∗ auth.tokFresh γa (auth.simpleTok am.simpleToken x) am.name ∗
        auth.authOwn E.authMode hs ∗ X hs ∗ W ∗
        apply.applyTok E ∗
        apply.mPre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post BLf }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"Authenticate")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPost E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post ∗
      applyErrIs err ∗ auth.authOwn E.authMode hs ∗ X hs ∗ W ∗
      authnOut γa am.name resp err }}

end stepSpecs

section applier
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem applierV3backend.UserAdd.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserAdd.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs name nob hn hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, #Hsure, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, #HM, -, -, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %name %nob %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, Hout⟩
  · iframe Hcap Hr Hsure; isplitr
    · ipureintro; exact hn
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserAddRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthUserAddResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserAddRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authUserAddResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.RoleAdd.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleAdd.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs name hn hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, #HM, -, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %name %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hn
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleAddRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthRoleAddResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleAddRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authRoleAddResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.UserGrantRole.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserGrantRole.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs user role hn hb hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %user %role %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hn
    isplitr
    · ipureintro; exact hb
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserGrantRoleRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthUserGrantRoleResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserGrantRoleRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authUserGrantRoleResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.RoleGrantPermission.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleGrantPermission.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs name w hn hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %name %w %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hn
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleGrantPermissionRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthRoleGrantPermissionResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleGrantPermissionRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authRoleGrantPermissionResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.AuthEnable.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.AuthEnable.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p log Pre Q Post info hs hon hok hG
  wp_start as ⟨#Hb, #Hs, Ho, HX, HW, Hw1, Hw2, Hw3, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, #HM, -, -, -, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %hG [$Ho $HX $HW $Hw1 $Hw2 $Hw3 $Hcs] as %err ⟨HW, #HeI, %en, HPP, #Hv, Hout⟩
  · iframe Hcap; isplitr
    · ipureintro; exact hon
    ipureintro; exact hok
  rcases err with ei | _
  · -- the store's error
    wp_auto
    ihave Hrn : ⌜GoInterface.ok ei = GoInterface.nil → (null : Loc) ≠ null⌝ $$ []
    · ipureintro; intro h; cases h
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthEnableRespC (GF := GF)) null (GoInterface.ok ei) $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun h => (by cases h), rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe Htt HW HeI
    iexists en
    iframe Hv Hout Hrn Hro
    iapply apply.mPostF_backend
    iframe
  · -- enabled: a fresh response with the header
    wp_auto
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    ihave Hkv := Hkv $$ Hsw
    irename «$r0» => Hl
    generalize «$r0_ptr» = l at *
    ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
    -- the reply frozen (#81 R-W D8/D9)
    iStructNamedPrefix Hl "R"
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthEnableResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
    · iframe
    ipersist RHeader
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthEnableRespC (GF := GF)) l GoInterface.nil $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authEnableResp_roC l h hc
      iframe RHeader Hhc Hrpb; ipureintro; exact Hlnn
    imodintro
    ihave Hrn : ⌜GoInterface.nil = GoInterface.nil → l ≠ null⌝ $$ []
    · ipureintro; intro _; exact Hlnn
    iapply HΦ
    iframe Htt HW HeI
    iexists en
    iframe Hv Hout Hrn Hro
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.UserAdd.wp_fuelX
    (h : applierV3backend.UserAdd.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs name nob hM hb hn hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, Hsure, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : auth.stepOk E.authMode hs (auth.stepOf (auth.userAddF name nob)) :=
    hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userAdd name nob hn) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs name nob hn hok hG) $$ [Hr Hsure Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (auth.stepSmall_userAdd name nob hn) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.RoleAdd.wp_fuelX
    (h : applierV3backend.RoleAdd.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs name hM hb hn hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : auth.stepOk E.authMode hs (auth.stepOf (auth.roleAddF name)) :=
    hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleAdd name hn) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs name hn hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (auth.stepSmall_roleAdd name hn) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.UserGrantRole.wp_fuelX
    (h : applierV3backend.UserGrantRole.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs user role hM hb hu8 hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hn : auth.userKeysOk E.authMode hs := by
    intro s hl n hn
    rw [hM] at hl
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  have hok : auth.stepOk E.authMode hs (auth.userGrantRoleR user role) :=
    hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userGrantRole user role hu8) Hfk Hlt
  have hroles : ∀ (sta : auth.AuthState) (u : auth.User), auth.histLast E.authMode hs sta →
      sta.users !! user = some u → u.length < 2 ^ 62 := by
    intro sta u hl hu
    rw [hM] at hl
    obtain ⟨h1, h2⟩ := auth.fuelOk_last γa hs k sta Hfk hl
    have := h2.roles user u hu
    omega
  iapply (h G E Ch X W p r log Pre Q Post info hs user role hn hroles hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (auth.stepSmall_userGrantRole user role hu8) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.RoleGrantPermission.wp_fuelX
    (h : applierV3backend.RoleGrantPermission.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs name w hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hn : auth.roleKeysOk E.authMode hs := by
    intro s hl r hr
    rw [hM] at hl
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.roleNames r hr
  have hok : auth.stepOk E.authMode hs (auth.roleGrantPermissionR name w) :=
    hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleGrantPermission name w) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs name w hn hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (auth.stepSmall_roleGrantPermission name w) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.AuthEnable.wp_fuelX
    (h : applierV3backend.AuthEnable.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p log Pre Q Post info hs hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, HOF, HX, Hrc, HW, Hw1, Hw2, Hw3, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : ∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.authEnableF en)) :=
    fun en => hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_authEnable en) Hfk Hlt
  have hon : E.authMode.isOn = true := by rw [hM]; rfl
  iapply (h G E Ch X W p log Pre Q Post info hs hon hok hG) $$ [Ho HX HW Hw1 Hw2 Hw3 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, #He, HW, %en, Hpost, #Hv, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (stepSmall_authEnableR _ en) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe Htt He HW
  iexists en
  iframe Hpost Hv Hout Hrn Hro

/-- **`Authenticate.specX`** (C1's A2): the context's two values from `context.WithValue`'s
`Value` (the index at the inner one, the prefix at the outer one, whose key is of another type),
the store's `Authenticate` at the reader resource `kvOwn` lends; the header written into a
response. -/
theorem applierV3backend.Authenticate.wp_proofSpecX
    (hWV : context.WithValue.spec (GF := GF) (hG := hG))
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.Authenticate.specX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs am x BLf hM hpre hx1 hkeys
  wp_start as ⟨#Hb, #Hs, #Hr, #HSplit, Hfr, Ho, HX, HW, Htt, Hpre⟩
  iunfold apply.mPre at Hpre
  icases Hpre with ⟨⟨%cr, Hsw⟩, Hll, HRD, Hres, %B, Hbk, Htk, #Hhook, Htie, Hcs⟩
  ihave #Hb' := Hb
  iunfold apply.backendIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, -, -, -, -, -, -, #Hci, -⟩
  iunfold apply.isConsistentIndexer at Hci
  icases Hci with ⟨%cii, %Hcii, #HCI⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts', #Hopts', #Hst⟩
  ihave %Hoo := typedPointsto_agree_wand _ _ _ _ _ $$ Hopts Hopts'
  subst Hoo
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, #HA, -⟩
  iunfold apply.authenticateIs at Hr
  icases Hr with ⟨%Hrnn, #Hname, #Hpw, #Htok⟩
  iStructNamed Hopts
  wp_auto
  wp_apply context.wp_Background
  rw [Hcii]
  -- the consistent index's resource, lent out of the critical section's precondition
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨HPre, Hhk, Hfin⟩
  iunfold apply.ciSplitAt at HSplit
  icases HSplit $$ HPre with ⟨%C, %HC, HC, HCb⟩
  ihave #HCIC := HCI $$ %C %x
  ihave #HCIC := HCIC $$ []
  · ipureintro; exact HC
  wp_bind (App (Val #(methods cii.ty go!"ConsistentIndex" cii.v)) (Val #()))
  iapply HCIC $$ HC
  inext
  iintro HC
  (try wp_auto)
  ihave HPre := HCb $$ HC
  -- (no-write continuation) the hook's run and the close are not needed: `Authenticate` writes nothing
  iclear Hhk Hfin
  wp_apply (hWV context.backgroundCtxVal
      ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty, _⟩ _)
    as %c1 ⟨%Hc1, -, -, %c1', %vs1, %Hc1e, -, -, -, -, -, -, #HV1, -⟩
  · iframe #; iapply context.valueKeyOk_authParamIndex
  subst Hc1e
  wp_apply (hWV c1'
      ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty, _⟩ _)
    as %c2 ⟨%Hc2, -, -, %c2', %vs2, %Hc2e, -, -, -, -, -, -, #HV2, -⟩
  · iframe #; iapply context.valueKeyOk_authParamPrefix
  subst Hc2e
  -- the context the store's `assign` reads: the index at the inner key, the prefix at the outer
  have hty : go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty ≠
      go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty := by
    simp [go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
      go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty]
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave Hctx : auth.authnCtx E.authMode (GoInterface.ok c2') am.name $$ [Hfr]
  · rw [hM]
    iunfold auth.authnCtx
    iexists c2', x, am.simpleToken
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %xk %Φ' !> - HΦ'
      iapply _root_.Perennial.context.ctxValue_Value c2'
        (interface.mkOk go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty #xk)
        (fun w => w = interface.mkOk go.uint64 #x) $$ [] HΦ'
      iframe Pctx
      iapply context.valueFromParent_ne c1' c2'
        ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
          #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix)⟩
        (interface.mkOk go.string #am.simpleToken) _ _
        (by intro k' hk'; have h := GoInterface.ok.inj hk'; subst h; exact hty)
      iframe HV2
      cases xk
      iapply context.valueFromParent_key _ c1' _ _ (fun w => w = interface.mkOk go.uint64 #x) rfl $$ HV1
    isplitr
    · iintro !> %xk %Φ' !> - HΦ'
      iapply _root_.Perennial.context.ctxValue_Value c2'
        (interface.mkOk go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty #xk)
        (fun w => w = interface.mkOk go.string #am.simpleToken) $$ [] HΦ'
      iframe Pctx
      cases xk
      iapply context.valueFromParent_key c1' c2' _ _
        (fun w => w = interface.mkOk go.string #am.simpleToken) rfl $$ HV2
    iunfold auth.freshOk; iframe Hfr; ipureintro; exact ⟨hpre, hx1⟩
  rw [Hai]
  wp_apply HA $$ %hs %Pre %(GoInterface.ok c2') %am.name %am.password
      [$HRD $Ho $HX $HW $HPre $Hctx] as %resp %err ⟨HPP, HRD, Ho, HX, HW, Hau, #He⟩
  · ipureintro; exact ⟨by rw [hM]; rfl, hkeys⟩
  ihave HPP : iprop(Post ∨ Pre) $$ [HPP]
  · iright; iexact HPP
  ihave #HeI : applyErrIs err $$ []
  · icases He with (%He | ⟨%e, -, #He⟩)
    · subst He; iapply applyErrIs_nil
    · ihave #Hapk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
      · iPkgInit
      iapply authErrOf_applyErrIs e err $$ [Hapk He]
      iframe #
  rw [hM]
  iunfold auth.authenticated at Hau
  wp_if_destruct
  · -- no response: an error
    icases Hau with (⟨⟨%Hne, -⟩, #HnE⟩ | ⟨-, %tok, %v, Hv, -⟩)
    · iapply HΦ
      iframe Htt HeI Ho HX HW
      isplitl [Hsw Hbk Htk Htie Hll HRD HPP]
      · iapply apply.mPost_backend
        iframe HPP
        iapply (apply.kvOwn_of_split E log B cr)
        iframe Hsw Htie
        iunfold apply.kvRest
        iframe Hbk Htk Hll HRD
        iexact Hhook
      iunfold apply.authnOut
      ileft
      isplitr
      · ipureintro; exact ⟨Hne, rfl⟩
      iframe HnE
      icases He with (%He | He)
      · exact absurd He Hne
      iexact He
    · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hv
      exact absurd rfl Hnn
  · -- a response: the token issued, the header written; the reply frozen (#81 R-W D10)
    icases Hau with (⟨⟨-, %Hn⟩, -⟩ | ⟨%He0, %tok, %v, Hv, %Htv, #Hiss, -, -, %Htip⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    obtain ⟨Htv, Hvu⟩ := Htv
    subst Htv
    iStructNamed Hv
    simp only [Hvu]
    imod apply.adminResp_pbMsg etcdserverpb.AuthenticateResponse resp _ _ _ $$ [state sizeCache unknownFields] with #Hrpb
    · iframe
    ipersist Header
    ipersist Token
    ihave #Hro := apply.authenticateResp_roC resp h hc v.Token' $$ [Header Hhc Token Hrpb]
    · iframe Header Hhc Token Hrpb; ipureintro; exact Hif
    imodintro
    iapply HΦ
    iframe Htt HeI Ho HX HW
    isplitl [Hsw Hbk Htk Htie Hll HRD HPP]
    · iapply apply.mPost_backend
      iframe HPP
      iapply (apply.kvOwn_of_split E log B cr)
      iframe Hsw Htie
      iunfold apply.kvRest
      iframe Hbk Htk Hll HRD
      iexact Hhook
    iunfold apply.authnOut
    iright
    isplitr
    · ipureintro; exact He0
    iexists _
    iframe Hro
    isplitr
    · ipureintro; rfl
    iunfold auth.tokOk at Hiss
    isplitl []
    · iexact Hiss
    ipureintro; exact Htip

/-! ### The six other admin requests (nomode D3, 2026-11-28) -/

theorem applierV3backend.AuthDisable.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.AuthDisable.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p log Pre Q Post info hs hok hG
  wp_start as ⟨#Hb, #Hs, Ho, HX, HW, Hw1, Hw2, Hw3, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %hG [$Ho $HX $HW $Hw1 $Hw2 $Hw3 $Hcs] as ⟨HW, %en, HPP, #Hv, Hout⟩
  · iframe Hcap; ipureintro; exact hok
  iapply wp_fupd
  wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  ihave Hkv := Hkv $$ Hsw
  irename «$r0» => Hl
  generalize «$r0_ptr» = l at *
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  -- the reply frozen (#81 R-W D8/D9)
  iStructNamedPrefix Hl "R"
  imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod apply.adminResp_pbMsg etcdserverpb.AuthDisableResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthDisableRespC (GF := GF)) l GoInterface.nil $$ []
  · iunfold apply.adminRespRo; iright
    iapply apply.authDisableResp_roC l h hc
    iframe RHeader Hhc Hrpb; ipureintro; exact Hlnn
  imodintro
  ihave Hrn : ⌜GoInterface.nil = GoInterface.nil → l ≠ null⌝ $$ []
  · ipureintro; intro _; exact Hlnn
  ihave #HeI : applyErrIs (GF := GF) GoInterface.nil $$ []
  · iapply applyErrIs_nil
  iapply HΦ
  iframe Htt HW HeI
  iexists en
  iframe Hv Hout Hrn Hro
  iapply apply.mPostF_backend
  iframe

theorem applierV3backend.UserDelete.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserDelete.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs name hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %name %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, %en, #Hv, Hout⟩
  · iframe Hcap Hr; ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserDeleteRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthUserDeleteResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserDeleteRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authUserDeleteResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.UserChangePassword.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserChangePassword.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs name pw hpw hn hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %name %pw %hpw %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hn
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserChangePasswordRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthUserChangePasswordResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserChangePasswordRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authUserChangePasswordResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.UserRevokeRole.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.UserRevokeRole.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs name role hn hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %name %role %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, %en, #Hv, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hn
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserRevokeRoleRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthUserRevokeRoleResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthUserRevokeRoleRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authUserRevokeRoleResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.RoleDelete.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleDelete.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs role hok hnm hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, -, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %role %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, %en, #Hv, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hok
    ipureintro; exact hnm
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleDeleteRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthRoleDeleteResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleDeleteRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authRoleDeleteResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.RoleRevokePermission.wp_proofStepX
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    applierV3backend.RoleRevokePermission.stepSpecX (GF := GF) (hG := hG) := by
  intro G E Ch X W p r log Pre Q Post info hs role key rangeEnd hn hok hG
  wp_start as ⟨#Hb, #Hs, #Hr, Ho, HX, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩
  icases apply.mPre_split $$ Hpre with ⟨%cr, %B, Hsw, Hres, Hcs, Hkv⟩
  ihave #Hs' := Hs
  iunfold apply.backendAuthStepsX at Hs'
  icases Hs' with ⟨%opts, #Hopts, #Hst⟩
  ihave #Hst := Hst $$ %B
  iunfold apply.isAuthStepsX at Hst
  icases Hst with ⟨%ai, %Hai, -, -, -, -, -, -, -, -, -, -, -, #HM, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  wp_apply HM $$ %hs %Pre %Q %Post %r %role %key %rangeEnd %hG [$Ho $HX $HW $Hw1 $Hw2 $Hcs] as %resp %err ⟨HPP, HW, #HeI, Hresp, Hout⟩
  · iframe Hcap Hr; isplitr
    · ipureintro; exact hn
    ipureintro; exact hok
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleRevokePermissionRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthRoleRevokePermissionResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleRevokePermissionRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authRoleRevokePermissionResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv := Hkv $$ Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

theorem applierV3backend.AuthDisable.wp_fuelX
    (h : applierV3backend.AuthDisable.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p log Pre Q Post info hs hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, HOF, HX, Hrc, HW, Hw1, Hw2, Hw3, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : ∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.authDisableF en)) :=
    fun en => hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_authDisable en) Hfk Hlt
  iapply (h G E Ch X W p log Pre Q Post info hs hok hG) $$ [Ho HX HW Hw1 Hw2 Hw3 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, #He, HW, %en, Hpost, #Hv, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (stepSmall_flagR _ en _ (auth.stepSmall_authDisable en)) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe Htt He HW
  iexists en
  iframe Hpost Hv Hout Hrn Hro

theorem applierV3backend.UserDelete.wp_fuelX
    (h : applierV3backend.UserDelete.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs name hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : ∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.userDeleteF en name)) :=
    fun en => hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userDelete en name) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs name hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, %en, #Hv, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (stepSmall_flagR _ en _ (auth.stepSmall_userDelete en name)) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.UserChangePassword.wp_fuelX
    (h : applierV3backend.UserChangePassword.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs name pw hpw hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hn : auth.userKeysOk E.authMode hs := by
    intro s hl n hn
    rw [hM] at hl
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  have hok : auth.stepOk E.authMode hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) :=
    hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userChangePassword name _ _) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs name pw hpw hn hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (auth.stepSmall_userChangePassword name _ _) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.UserRevokeRole.wp_fuelX
    (h : applierV3backend.UserRevokeRole.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs name role hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hn : auth.userKeysOk E.authMode hs := by
    intro s hl n hn
    rw [hM] at hl
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  have hok : ∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.userRevokeRoleF en name role)) :=
    fun en => hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userRevokeRole en name role) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs name role hn hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, %en, #Hv, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (stepSmall_flagR _ en _ (auth.stepSmall_userRevokeRole en name role)) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.RoleDelete.wp_fuelX
    (h : applierV3backend.RoleDelete.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs role hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : ∀ en : Bool, auth.stepOk E.authMode hs (auth.stepOf (auth.roleDeleteF en role)) :=
    fun en => hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleDelete en role) Hfk Hlt
  have hnames : ∀ s : auth.AuthState, auth.histLast E.authMode hs s →
      ∀ n : GoString, (s.users !! n).isSome → n.length ≤ backend.maxKeySize := by
    intro s hl n hn
    rw [hM] at hl
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  iapply (h G E Ch X W p r log Pre Q Post info hs role hok hnames hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, %en, #Hv, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (stepSmall_flagR _ en _ (auth.stepSmall_roleDelete en role)) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

theorem applierV3backend.RoleRevokePermission.wp_fuelX
    (h : applierV3backend.RoleRevokePermission.stepSpecX (GF := GF) (hG := hG)) :
    applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG) := by
  intro G E Ch γa X W p r log Pre Q Post info hs role key rangeEnd hM hb hG
  iintro %Φ ⟨#Hpkg, #Hb, #Hs, Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hpre⟩ HΦ
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hn : auth.roleKeysOk E.authMode hs := by
    intro s hl r hr
    rw [hM] at hl
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.roleNames r hr
  have hok : auth.stepOk E.authMode hs (auth.roleRevokePermissionR role key rangeEnd) :=
    hM ▸ auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleRevokePermission role key rangeEnd) Hfk Hlt
  iapply (h G E Ch X W p r log Pre Q Post info hs role key rangeEnd hn hok hG) $$ [Hr Ho HX HW Hw1 Hw2 Htt Hpre]
  · rw [hM]; iframe; iframe #
  iintro !> %resp %err ⟨Htt, Hpost, #He, HW, Hout, Hrn, #Hro⟩
  rw [hM]
  ihave Hout := auth.adminOutX_fu γa X hs _ _ err (auth.stepSmall_roleRevokePermission role key rangeEnd) $$ [Hf Hout]
  · iframe
  iapply HΦ
  iframe; iframe #

end applier

end apply
end EtcdGrove
end Perennial
