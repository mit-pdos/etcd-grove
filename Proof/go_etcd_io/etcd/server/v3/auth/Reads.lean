/-
**What the admin reads return** (the auth plan's E2j, 2026-10-26): the replies of `UserGet`,
`RoleGet`, `UserList` and `RoleList` of a state of the store, the latest one at the admin side's
authority (`histLast`). Lean-first (no Rocq counterpart); the specs are
`Spec/go_etcd_io/etcd/server/v3/auth/authStore__{UserGet,RoleGet,UserList,RoleList}.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`UserGet`'s reply** for the user `name` of the state `sta`: `ErrUserNotFound` and no response
if the state has no such user; else no error and a response whose `Roles` hold the user's roles
(a copy, owned). -/
def userGetOut (sta : AuthState) (name : GoString) (resp : Loc) (err : GoInterface) : IProp GF :=
  match sta.users.lookup name with
  | none => iprop(⌜resp = null⌝ ∗ authErrOf .userNotFound err)
  | some roles => iprop(⌜err = GoInterface.nil⌝ ∗
      ∃ v : etcdserverpb.AuthUserGetResponse, resp ↦ v ∗ v.Roles' ↦* roles)

/-- **`RoleGet`'s reply** for the role `name` of the state `sta`: `ErrRoleNotFound` and no response
if the state has no such role; else no error and a response which, for a role other than `root`,
holds the role's permissions as stored (read-only messages whose permissions of a known type are
the state's, in the state's order: by (key, range end), nomode X-a1; `root`'s reply is the package's `rootPerm`, whose contents the spec leaves open). -/
def roleGetOut (sta : AuthState) (name : GoString) (resp : Loc) (err : GoInterface) : IProp GF :=
  match sta.roles.lookup name with
  | none => iprop(⌜resp = null⌝ ∗ authErrOf .roleNotFound err)
  | some ps => iprop(⌜err = GoInterface.nil⌝ ∗
      ∃ v : etcdserverpb.AuthRoleGetResponse, resp ↦ v ∗
        (⌜name = rootRole⌝ ∨ ∃ (pl : List Loc) (ws : List PermW), v.Perm' ↦* pl ∗
          ⌜pl.length = ws.length ∧ ({ name := name, perms := ws } : RoleRec).toRole = ps⌝ ∗
          [∗list] x ∈ pl.zip ws, ownPermW x.1 x.2))

/-- **`UserList`'s reply** of the state `sta`: no error, and a response whose `Users` are the
state's users' names, each once (in no promised order). -/
def userListOut (sta : AuthState) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∗ ∃ (v : etcdserverpb.AuthUserListResponse) (names : List GoString),
    resp ↦ v ∗ v.Users' ↦* names ∗
    ⌜names.Nodup ∧ ∀ n, n ∈ names ↔ (sta.users.lookup n).isSome⌝)

/-- **`RoleList`'s reply** of the state `sta`: as `userListOut`, the state's roles' names
(`rolesListed`: every listed role when fewer than `2 ^ 63 - 1` are listed; A6 (R-c), 2026-11-19). -/
def roleListOut (sta : AuthState) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∗ ∃ (v : etcdserverpb.AuthRoleListResponse) (names : List GoString),
    resp ↦ v ∗ v.Roles' ↦* names ∗ ⌜rolesListed names sta⌝)

/-- **`CheckPassword`'s answer** for `username` in the mode `M`: an error, one of the package's
(`authErrOf`; C1's A4, 2026-10-29: the server returns it as its own) or `ErrAuthStoreClosed`
(`closedErrIs`: the store closed, readclose 2026-12-09); or no error, auth
enabled at some recorded state (`enabledVerdict`), the user in a recorded state and `rev` the
revision of a recorded state not earlier than it (the locked read transaction's view, `authViewSnap`:
its users' bucket and its `auth` bucket; 2026-11-16, the second refutation's fix: until then one
recorded state with the user and the revision `rev`, which Go breaks: a `UserDelete` whose revision
is written back before its delete is committed, `nonissues/etcd-auth-readtx-delete-window-mixed-state.md`).
Nothing about the password: bcrypt's answer is the trust boundary (`bcrypt.CompareHashAndPassword`,
D-AU6). -/
def passwordChecked (M : AuthMode) (username : GoString) (rev : w64) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err ≠ GoInterface.nil⌝ ∗ ((∃ e : AuthErr, authErrOf e err) ∨ closedErrIs err)) ∨
    (⌜err = GoInterface.nil⌝ ∗ enabledVerdict M true ∗
    ∃ v : BkView, authViewSnap M v ∗
      ⌜uint.nat rev = v.atAuth.revision ∧ (v.atUsers.users.lookup username).isSome⌝))

/-- A user message's `Name` (read-only) holds `n`: what `UserList` reads of `GetAllUsers`'s
messages. -/
def userNameAt (u : Loc) (n : GoString) : IProp GF :=
  iprop(∃ nm : GoSlice, structFieldRef go_etcd_io.etcd.api.v3.authpb.User go!"Name" u ↦□ nm ∗
    nm ↦*□ n)

instance userNameAt_persistent (u : Loc) (n : GoString) :
    Persistent (userNameAt (GF := GF) u n) := by
  unfold userNameAt; infer_instance

/-- A role message's `Name` (read-only) holds `n`: what `RoleList` reads. -/
def roleNameAt (r : Loc) (n : GoString) : IProp GF :=
  iprop(∃ nm : GoSlice, structFieldRef go_etcd_io.etcd.api.v3.authpb.Role go!"Name" r ↦□ nm ∗
    nm ↦*□ n)

instance roleNameAt_persistent (r : Loc) (n : GoString) :
    Persistent (roleNameAt (GF := GF) r n) := by
  unfold roleNameAt; infer_instance

end defs

end auth

open Iris Iris.BI Iris.ProofMode
section apart
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Two auth error variables of different messages are different errors** (the variables'
message cells, the auth package's facts: `errVarCells authErrMsgs`). (Moved down from
`etcdserver/AuthWhy.lean` for `notEnabled`'s proofs in the auth package, 2026-12-06; the statement
unchanged.) -/
theorem authErrOf_apart (e e' : auth.AuthErr) (m m' : GoString)
    (he : (e.var, m) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (he' : (e'.var, m') ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs) (hm : m ≠ m')
    (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf e err -∗ auth.authErrOf e' err -∗ False := by
  iintro #Hpkg #H1 #H2
  ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HVC⟩
  ihave #Hc1 := EtcdGrove.errVarCells_mem he $$ HVC
  ihave #Hc2 := EtcdGrove.errVarCells_mem he' $$ HVC
  ihave #Hap := EtcdGrove.errVarApart_of e.var e'.var m m' hm $$ Hc1 Hc2
  iunfold EtcdGrove.errVarApart at Hap
  icases Hap with ⟨%e1, %e2, #Hg1, #Hg2, %Hne⟩
  iunfold auth.authErrOf at H1
  icases H1 with ⟨%ei, #Hei, %Hei'⟩
  iunfold auth.authErrOf at H2
  icases H2 with ⟨%ej, #Hej, %Hej'⟩
  icombine Hg1 Hei gives %Heq1
  icombine Hg2 Hej gives %Heq2
  subst Hei'
  injection Hej' with Hij
  injection Heq1 with Heq1
  injection Heq2 with Heq2
  ipureintro
  exact Hne (by rw [Heq1, Heq2, Hij])

/-- **An auth error of another message says nothing about auth being off**: it is not
`ErrAuthNotEnabled` (`authErrOf_apart`), so `notEnabled` holds of it in every mode. -/
theorem auth.notEnabled_of_authErr (M : auth.AuthMode) (e : auth.AuthErr) (m : GoString)
    (he : (e.var, m) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (hm : m ≠ go!"auth: authentication is not enabled") (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf e err -∗ auth.notEnabled M err := by
  iintro #Hpkg #He
  unfold auth.notEnabled
  iintro !> #Hne
  iexfalso
  iapply (authErrOf_apart e .authNotEnabled m go!"auth: authentication is not enabled" he
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) hm err) $$ Hpkg He Hne

/-- **No auth error but `ErrAuthNotEnabled` says auth is off** (#84 part 2 (a4)): `notEnabled_of_authErr` at
each other error's message. What the token provider's `assign` errors give (`tokenProviderOk`, (iii)). -/
theorem auth.notEnabled_of_authErr_ne (M : auth.AuthMode) (e : auth.AuthErr) (he : e ≠ .authNotEnabled)
    (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf e err -∗ auth.notEnabled M err := by
  obtain ⟨m, hmem, hm⟩ : ∃ m : GoString, (e.var, m) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs ∧
      m ≠ go!"auth: authentication is not enabled" := by
    cases e
    · exact ⟨go!"auth: root user does not exist", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: root user does not have root role", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: user already exists", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: user name is empty", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: user not found", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: role already exists", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: role not found", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: role name is empty", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: permission not given", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: authentication failed, password was given for no password user", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: permission denied", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: role is not granted to the user", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: permission is not granted to the role", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: revision in header is old", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: invalid auth token", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: invalid auth management", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact ⟨go!"auth: authentication failed, invalid user ID or password", by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs], by decide⟩
    · exact absurd rfl he
  exact auth.notEnabled_of_authErr M e m hmem hm err

/-- **`ErrAuthStoreClosed` says nothing about auth being off** (readclose, 2026-12-09): it is not
`ErrAuthNotEnabled` (their message cells differ), so `notEnabled` holds of it in every mode. -/
theorem auth.notEnabled_of_closed (M : auth.AuthMode) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.closedErrIs err -∗ auth.notEnabled M err := by
  iintro #Hpkg #Hc
  unfold auth.notEnabled
  iintro !> #Hne
  iexfalso
  ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HVC⟩
  ihave #Hc1 := EtcdGrove.errVarCells_mem (GF := GF) (l := go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (show (go_etcd_io.etcd.server.v3.auth.ErrAuthStoreClosed, go!"auth: auth store is closed") ∈
      go_etcd_io.etcd.server.v3.auth.authErrMsgs by
        simp [go_etcd_io.etcd.server.v3.auth.authErrMsgs]) $$ HVC
  ihave #Hc2 := EtcdGrove.errVarCells_mem (GF := GF) (l := go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (show (auth.AuthErr.authNotEnabled.var, go!"auth: authentication is not enabled") ∈
      go_etcd_io.etcd.server.v3.auth.authErrMsgs by
        simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) $$ HVC
  ihave #Hap := EtcdGrove.errVarApart_of _ _ go!"auth: auth store is closed"
    go!"auth: authentication is not enabled" (by decide) $$ Hc1 Hc2
  iunfold EtcdGrove.errVarApart at Hap
  icases Hap with ⟨%e1, %e2, #Hg1, #Hg2, %Hne'⟩
  iunfold auth.closedErrIs at Hc
  icases Hc with ⟨%ei, #Hei, %Hei'⟩
  iunfold auth.authErrOf at Hne
  icases Hne with ⟨%ej, #Hej, %Hej'⟩
  icombine Hg1 Hei gives %Heq1
  icombine Hg2 Hej gives %Heq2
  subst Hei'
  injection Hej' with Hij
  injection Heq1 with Heq1
  injection Heq2 with Heq2
  ipureintro
  exact Hne' (by rw [Heq1, Heq2, Hij])

end apart

end EtcdGrove
end Perennial
