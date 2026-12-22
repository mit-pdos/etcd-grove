/-
**`applyEntryNormal`'s NOSPACE branch is dead for an admin entry with auth on** (the auth plan's
E3j, 2026-10-27; E3i's "Not covered"). Lean-first (no Rocq counterpart).

E3i's `applyResultIs_notNoSpaceOn` covers the KV and cluster entries. An admitted admin entry's
result (`apply.Apply.adminSpecL`'s postcondition) is `nil` (skipped), the auth layer's rejection,
whose error `IsAdminPermitted` returned (`apply.adminRejErr`, since E3j stated over the auth
package's error variables, `authApplyErrIs`), or the admin step's, `nil` or the model's `AuthErr`'s
variable (`auth.authErrOf`, `apply.AdminReq.result`): each one of the auth package's error
variables, which the apply package's facts tell apart from `ErrNoSpace` (`authErrsApart`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceDeadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthDerive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **An admin operation's result's error** (`auth.adminOutX`) is one of the auth package's
(`authApplyErrIs`; kept). -/
theorem adminOutX_authErrVarAnyIs (M : auth.AuthMode) (Own : List auth.AuthState → IProp GF)
    (hs : List auth.AuthState) (R : auth.StepRel) (extra : auth.AuthErr → Prop) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.adminOutX M Own hs R extra err -∗
      auth.adminOutX M Own hs R extra err ∗ authErrVarAnyIs err := by
  iintro #Hpkg H
  iunfold auth.adminOutX at H
  icases H with (⟨%e, %hx, Ho, #He⟩ | ⟨%st, %o, %hp, Hr⟩)
  · ihave #HA := apply.authErrOf_authErrVarAnyIs e err $$ Hpkg He
    isplitl [Ho]
    · iunfold auth.adminOutX; ileft; iexists e; iframe Ho He; ipureintro; exact hx
    · iexact HA
  · cases o with
    | err e =>
      simp only [auth.outResX]
      icases Hr with ⟨Ho, #He⟩
      ihave #HA := apply.authErrOf_authErrVarAnyIs e err $$ Hpkg He
      isplitl [Ho]
      · iunfold auth.adminOutX; iright; iexists st, (.err e)
        isplitr
        · ipureintro; exact hp
        simp only [auth.outResX]; iframe Ho He
      · iexact HA
    | same =>
      simp only [auth.outResX]
      icases Hr with ⟨Ho, %hn⟩
      subst hn
      isplitl [Ho]
      · iunfold auth.adminOutX; iright; iexists st, .same
        isplitr
        · ipureintro; exact hp
        simp only [auth.outResX]; iframe Ho
      · iunfold authErrVarAnyIs; ileft; ipureintro; rfl
    | next st' =>
      simp only [auth.outResX]
      icases Hr with ⟨Ho, %hn⟩
      subst hn
      isplitl [Ho]
      · iunfold auth.adminOutX; iright; iexists st, (.next st')
        isplitr
        · ipureintro; exact hp
        simp only [auth.outResX]; iframe Ho
      · iunfold authErrVarAnyIs; ileft; ipureintro; rfl

/-- **An admin request's result's error** (`apply.AdminReq.result`) is one of the auth package's
(kept). -/
theorem adminReqResult_authErrVarAnyIs (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (γa : auth.AuthNames) (M : auth.AuthMode) (hs : List auth.AuthState) (resp : Loc)
    (err : GoInterface) (k : Prop) (ad : apply.AdminReq) (hst : ad.isStep) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      ad.result Own γa M hs resp err k -∗ ad.result Own γa M hs resp err k ∗ authErrVarAnyIs err := by
  iintro #Hpkg H
  cases ad with
  | userGet _ _ | userList | roleGet _ _ | roleList | authStatus => exact hst.elim
  | userAdd n nob =>
    simp only [apply.AdminReq.result]
    icases H with ⟨H, %Hrn, %Hk⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iframe H; ipureintro; exact ⟨Hrn, Hk⟩
    · iexact HA
  | roleAdd n =>
    simp only [apply.AdminReq.result]
    icases H with ⟨H, %Hrn, %Hk⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iframe H; ipureintro; exact ⟨Hrn, Hk⟩
    · iexact HA
  | userGrantRole u ro =>
    simp only [apply.AdminReq.result]
    icases H with ⟨H, %Hrn, %Hk⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iframe H; ipureintro; exact ⟨Hrn, Hk⟩
    · iexact HA
  | roleGrantPermission n w =>
    simp only [apply.AdminReq.result]
    icases H with ⟨H, %Hrn, %Hk⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iframe H; ipureintro; exact ⟨Hrn, Hk⟩
    · iexact HA
  | authEnable =>
    simp only [apply.AdminReq.result]
    icases H with ⟨%en, #Hev, H, %Hrn, %Hk⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iexists en; iframe Hev H; ipureintro; exact ⟨Hrn, Hk⟩
    · iexact HA
  | authDisable =>
    simp only [apply.AdminReq.result]
    icases H with ⟨%en, #Hev, H, %Hrn⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iexists en; iframe Hev H; ipureintro; exact Hrn
    · iexact HA
  | userDelete n =>
    simp only [apply.AdminReq.result]
    icases H with ⟨%en, #Hev, H, %Hrn⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iexists en; iframe Hev H; ipureintro; exact Hrn
    · iexact HA
  | userChangePassword n pw hpw =>
    simp only [apply.AdminReq.result]
    icases H with ⟨H, %Hrn⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iframe H; ipureintro; exact Hrn
    · iexact HA
  | userRevokeRole n ro =>
    simp only [apply.AdminReq.result]
    icases H with ⟨%en, #Hev, H, %Hrn⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iexists en; iframe Hev H; ipureintro; exact Hrn
    · iexact HA
  | roleDelete ro =>
    simp only [apply.AdminReq.result]
    icases H with ⟨%en, #Hev, H, %Hrn⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iexists en; iframe Hev H; ipureintro; exact Hrn
    · iexact HA
  | roleRevokePermission ro k e =>
    simp only [apply.AdminReq.result]
    icases H with ⟨H, %Hrn⟩
    ihave ⟨H, #HA⟩ := adminOutX_authErrVarAnyIs _ _ _ _ _ err $$ Hpkg H
    isplitl [H]
    · iframe H; ipureintro; exact Hrn
    · iexact HA
  | authenticate n pre =>
    simp only [apply.AdminReq.result]
    icases H with ⟨Ho, Hout⟩
    iunfold apply.authnOut at Hout
    icases Hout with (⟨%h, ⟨%e, %Hx, #He⟩, #HnE⟩ | ⟨%h, Hrest⟩)
    · ihave #HA := apply.authErrOf_authErrVarAnyIs e err $$ Hpkg He
      iframe Ho HA
      iunfold apply.authnOut; ileft
      isplitr
      · ipureintro; exact h
      iframe HnE
      iexists e; iframe He; ipureintro; exact Hx
    · subst h
      iframe Ho
      isplitl [Hrest]
      · iunfold apply.authnOut; iright; iframe Hrest; ipureintro; rfl
      iunfold authErrVarAnyIs; ileft; ipureintro; rfl

variable [errors_sem : _root_.Perennial.errors.Assumptions]

/-- **`apply.Apply`'s result on an admitted admin request with auth on** (given back, with the
admin outcome): `nil`, or its `Err` is not `ErrNoSpace`'s (`applyResultIs_notNoSpaceOn`'s
counterpart for the admin entries). -/
theorem applyResultIs_notNoSpaceAdmin (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (γa : auth.AuthNames) (M : auth.AuthMode) (hs : List auth.AuthState) (rq : apply.IRRModel)
    (log : mvcc.Log) (ar : Loc) (k : Prop) (out : apply.ApplyOut) (hka : apply.adminKindOk rq) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars ⊢
      apply.applyResultIs rq true log ar out -∗ apply.adminOut Own γa M hs rq true ar k out -∗
      apply.adminRejErr ar out -∗
      apply.applyResultIs rq true log ar out ∗ apply.adminOut Own γa M hs rq true ar k out ∗
      (⌜ar = null⌝ ∨ ∃ err : GoInterface,
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
        notNoSpaceErr err) := by
  iintro ⟨#Hpkg, #Hv⟩ H Hout #Hrej
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, #Hap, -⟩
  cases out with
  | skipped =>
    simp only [apply.applyResultIs]
    icases H with %h
    iframe Hout
    isplitr
    · ipureintro; exact h
    ileft; ipureintro; exact h
  | rejected =>
    simp only [apply.adminRejErr]
    icases Hrej with ⟨%v, #Hvv, #HA⟩
    iframe H Hout
    iright
    iexists v.Err'
    iunfold authApplyErrIs at HA
    icases HA with ⟨-, #HV⟩
    isplitl []
    · iapply apply.result_err_ro; iexact Hvv
    iapply authErrVarIs_notNoSpace v.Err' $$ Hap HV
  | dispatched o skip =>
    simp only [apply.adminOut, apply.adminDone, ↓reduceIte]
    icases Hout with ⟨%v, %ad, %resp, %had, #Hvv, Hres⟩
    ihave ⟨Hres, #HA⟩ := adminReqResult_authErrVarAnyIs Own γa M hs resp v.Err' k ad
      (apply.adminReqOf_isStep rq hka ad had.1) $$ Hpkg Hres
    iframe H
    isplitl [Hres]
    · iexists v, ad, resp; iframe Hvv Hres; ipureintro; exact had
    iright
    iexists v.Err'
    isplitl []
    · iapply apply.result_err_ro; iexact Hvv
    iapply authErrVarAnyIs_notNoSpace v.Err' $$ Hap HA

end iris

end EtcdGrove
end Perennial
