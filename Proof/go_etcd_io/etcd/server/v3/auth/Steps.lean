/-
**The admin side's steps** (the auth plan's S4, 2026-10-24; `notes/auth-plan.md`,
`notes/decisions.md`, "S4 of the auth plan"): what each admin operation of the auth store
(`store.go`: `AuthEnable`/`AuthDisable`, `UserAdd`/`UserDelete`/`UserChangePassword`/
`UserGrantRole`/`UserRevokeRole`, `RoleAdd`/`RoleDelete`/`RoleGrantPermission`/
`RoleRevokePermission`) does to the model's state (`AuthState`, `Model.lean`), as a relation
between the state the operation found and its outcome (`Outcome`): refused with one of the
package's errors (`AuthErr`, the state unchanged), nothing to do (`same`: `nil`, the state
unchanged), or the next state (`next`: the records written and the revision bumped,
`commitRevision`). Most steps are functions (`userAddF`, ...), written as relations of one outcome
where convenient (`roleRevokePermissionR`, `roleGrantPermissionR`); the one whose result the Go code
leaves to a sort (`UserGrantRole` sorts the user's roles) is a relation.

**The reads of `as.enabled` outside `enabledMu`** (`UserDelete`, `UserRevokeRole`, `RoleDelete`
refuse to touch `root` when auth is enabled; `AuthEnable`/`AuthDisable` read it under the lock
but before the batch transaction) are a parameter `en` of the step, the flag's value the code read
(`enabledVerdict`: some recorded state's flag), in the spirit of the verdicts' honesty about the
checks' reads (`Model.lean`): the step is relative to the flag read, not to the latest state's.

**The authority** (`authOwn M hs`): in the mode `on γa`, the admin side's half of the history
(`authHistHalf`) and half the ghost variable of the latest state (`authCurHalf`; the store's
revision invariant holds the other half, `InvAuth.lean`), held by the admin side's caller (the
server's apply thread) and threaded through the admin operations' specs: an operation whose
outcome is `next st'` appends `st'` (`adminOut`); in `off` the states stay disabled; in `any`
nothing. The history's other half is the backend's batch lock's (`authLockShare`, the auth plan's
S4f, 2026-10-25): `Lock()` gives it with the buckets' state (`authLockI`), so inside the
transaction the caller holds the whole authority (`authOwnF`), which an append needs, and
`Unlock()` takes it back with the buckets at the new latest state.

**Premises** (`stepOk`): the revision below `2^64 - 1` (the atomic `revision` is a `uint64`) and
the next state's permissions fitting the cache's trees (`permsFit`, `refreshRangePermCache`'s
premise): the records' growth is unbounded in the Go code
(`nonissues/etcd-auth-record-too-large-fatal.md`); a record's name as a bbolt key is bounded by the
write contract (`issues/etcd-auth-useradd-long-name-fatal.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI

/-! ## The errors -/

/-- The error variables the admin side and the checks return (`store.go`). -/
inductive AuthErr where
  | rootUserNotExist | rootRoleNotExist | userAlreadyExist | userEmpty | userNotFound
  | roleAlreadyExist | roleNotFound | roleEmpty | permissionNotGiven | noPasswordUser
  | permissionDenied | roleNotGranted | permissionNotGranted | authOldRevision
  | invalidAuthToken | invalidAuthMgmt
  -- `Authenticate`'s (the auth plan's S5), appended
  | authFailed | authNotEnabled
  deriving DecidableEq, Inhabited

/-- The Go variable's name. -/
def AuthErr.var [GooseExts] [GoGlobalContext] : AuthErr → GoString
  | .rootUserNotExist => go_etcd_io.etcd.server.v3.auth.ErrRootUserNotExist
  | .rootRoleNotExist => go_etcd_io.etcd.server.v3.auth.ErrRootRoleNotExist
  | .userAlreadyExist => go_etcd_io.etcd.server.v3.auth.ErrUserAlreadyExist
  | .userEmpty => go_etcd_io.etcd.server.v3.auth.ErrUserEmpty
  | .userNotFound => go_etcd_io.etcd.server.v3.auth.ErrUserNotFound
  | .roleAlreadyExist => go_etcd_io.etcd.server.v3.auth.ErrRoleAlreadyExist
  | .roleNotFound => go_etcd_io.etcd.server.v3.auth.ErrRoleNotFound
  | .roleEmpty => go_etcd_io.etcd.server.v3.auth.ErrRoleEmpty
  | .permissionNotGiven => go_etcd_io.etcd.server.v3.auth.ErrPermissionNotGiven
  | .noPasswordUser => go_etcd_io.etcd.server.v3.auth.ErrNoPasswordUser
  | .permissionDenied => go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied
  | .roleNotGranted => go_etcd_io.etcd.server.v3.auth.ErrRoleNotGranted
  | .permissionNotGranted => go_etcd_io.etcd.server.v3.auth.ErrPermissionNotGranted
  | .authOldRevision => go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision
  | .invalidAuthToken => go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthToken
  | .invalidAuthMgmt => go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthMgmt
  | .authFailed => go_etcd_io.etcd.server.v3.auth.ErrAuthFailed
  | .authNotEnabled => go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled

/-! ## The steps -/

/-- An admin operation's outcome at the state it found. -/
inductive Outcome where
  /-- refused with the error `e`, the state unchanged -/
  | err (e : AuthErr)
  /-- nothing to do (`nil`), the state unchanged -/
  | same
  /-- the next state (the records written, the revision bumped) -/
  | next (st : AuthState)

/-- A step's relation: the state found and the outcome. -/
abbrev StepRel := AuthState → Outcome → Prop

/-- `commitRevision`: the revision bumped. -/
def bump (st : AuthState) : AuthState := { st with revision := st.revision + 1 }

/-- **The auth state of freshly created buckets**: disabled, revision `0`, no user, no role. -/
def bootState : AuthState := ⟨false, 0, ∅, ∅, ∅, ∅⟩

/-- `UnsafePutUser` of a record of the name with the roles (the user's other fields are not
in the model). -/
def putUser (st : AuthState) (name : GoString) (roles : User) : AuthState :=
  { st with users := GMap.insert name roles st.users }

/-- The set of no-password users `m` with `n`'s `NoPassword` set to `b`. -/
def setNoPw (m : GMap GoString Unit) (n : GoString) (b : Bool) : GMap GoString Unit :=
  if b then GMap.insert n () m else GMap.delete n m

theorem setNoPw_lookup (m : GMap GoString Unit) (n k : GoString) (b : Bool) :
    ((setNoPw m n b) !! k).isSome = if n = k then b else (m !! k).isSome := by
  unfold setNoPw; cases b <;> by_cases h : n = k <;> simp [h]

theorem setNoPw_same (m : GMap GoString Unit) (n : GoString) (b : Bool) (h : b = (m !! n).isSome) :
    setNoPw m n b = m := by
  apply GMap.ext; intro k
  unfold setNoPw
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, GMap.lookup_delete_iff]
    by_cases hk : n = k
    · subst hk; cases hm : m !! n <;> simp_all
    · simp [hk]
  · simp only [↓reduceIte, GMap.lookup_insert_eq_iff]
    by_cases hk : n = k
    · subst hk; cases hm : m !! n <;> simp_all
    · simp [hk]

/-- The known passwords `m` with what is known of `n`'s stored password set to `k` (`none`: nothing). -/
def setPw (m : GMap GoString (List w8)) (n : GoString) (k : Option (List w8)) : GMap GoString (List w8) :=
  match k with
  | some h => GMap.insert n h m
  | none => GMap.delete n m

theorem setPw_lookup (m : GMap GoString (List w8)) (n k : GoString) (o : Option (List w8)) :
    (setPw m n o) !! k = if n = k then o else m !! k := by
  unfold setPw; cases o <;> by_cases h : n = k <;> simp [h]

theorem setPw_same (m : GMap GoString (List w8)) (n : GoString) : setPw m n (m !! n) = m := by
  apply GMap.ext; intro k
  rw [setPw_lookup]; split
  · next h => rw [h]
  · rfl

/-- `UnsafePutUser` of the record `ur`: its roles and its `NoPassword` (the store's view of a put,
`authBatchTxLk`), and what the caller says it knows of the record's password bytes (`k`: `pwKnown k ur`).
Every put but `UserAdd`'s and `UserChangePassword`'s rewrites a user with the `Options` and the password it
read (`putUserRec_same`). -/
def putUserRec (st : AuthState) (ur : UserRec) (k : Option (List w8)) : AuthState :=
  { putUser st ur.name ur.roles with
    noPwUsers := setNoPw st.noPwUsers ur.name ur.noPassword
    pws := setPw st.pws ur.name k }

theorem putUserRec_same (st : AuthState) (ur : UserRec) (k : Option (List w8))
    (h : ur.noPassword = st.noPw ur.name) (hk : k = st.pws !! ur.name) :
    putUserRec st ur k = putUser st ur.name ur.roles := by
  subst hk
  unfold putUserRec putUser; rw [setNoPw_same _ _ _ h, setPw_same]

theorem putUserRec_noPw (st : AuthState) (ur : UserRec) (o : Option (List w8)) (k : GoString) :
    (putUserRec st ur o).noPw k = if ur.name = k then ur.noPassword else st.noPw k :=
  setNoPw_lookup _ _ _ _

theorem putUserRec_pws (st : AuthState) (ur : UserRec) (o : Option (List w8)) (k : GoString) :
    (putUserRec st ur o).pws !! k = if ur.name = k then o else st.pws !! k :=
  setPw_lookup _ _ _ _

/-- `UserChangePassword`'s write: what is known of `name`'s password. -/
def changePw (st : AuthState) (name : GoString) (k : Option (List w8)) : AuthState :=
  { st with pws := setPw st.pws name k }

/-- A put of a user's record that changes only its password is `changePw`. -/
theorem putUserRec_changePw (st : AuthState) (ur : UserRec) (k : Option (List w8))
    (hr : st.users !! ur.name = some ur.roles) (hn : ur.noPassword = st.noPw ur.name) :
    putUserRec st ur k = changePw st ur.name k := by
  unfold putUserRec putUser changePw
  rw [setNoPw_same _ _ _ hn, GMap.insert_id _ _ _ hr]

/-- `UserAdd`'s write: the user `name` with no roles and the `NoPassword` option `nob`. The model says
nothing of its password (`pws`), which no client needs. -/
def addUser (st : AuthState) (name : GoString) (nob : Bool) : AuthState :=
  { putUser st name [] with
    noPwUsers := setNoPw st.noPwUsers name nob
    pws := setPw st.pws name none }

/-- `UnsafeDeleteUser`: the user record goes, and with it its `NoPassword` option (ledger 2026-12-11). -/
def delUser (st : AuthState) (name : GoString) : AuthState :=
  { st with users := GMap.delete name st.users, noPwUsers := GMap.delete name st.noPwUsers
            pws := GMap.delete name st.pws }

/-- `UnsafePutRole` of a record of the name with the permissions. -/
def putRole (st : AuthState) (name : GoString) (ps : Role) : AuthState :=
  { st with roles := GMap.insert name ps st.roles }

/-- `RoleDelete`'s writes: the role deleted, and every user's roles without it. -/
def delRole (st : AuthState) (name : GoString) : AuthState :=
  { st with
    roles := GMap.delete name st.roles
    users := GMap.fmap (fun u => u.filter fun r => r ≠ name) st.users }

/-- A functional step as a relation. -/
def stepOf (f : AuthState → Outcome) : StepRel := fun st o => o = f st

/-- `AuthEnable`, having read the flag `en`: already enabled, nothing; no root user
(`ErrRootUserNotExist`); root without the root role (`ErrRootRoleNotExist`); else enabled, the
revision as stored (`setRevision(tx.UnsafeReadAuthRevision())`). -/
def authEnableF (en : Bool) (st : AuthState) : Outcome :=
  if en then .same
  else match st.users !! rootRole with
    | none => .err .rootUserNotExist
    | some u => if isRoot u then .next { st with enabled := true } else .err .rootRoleNotExist

/-- `AuthDisable`, having read the flag `en`: disabled, the revision bumped; or nothing. -/
def authDisableF (en : Bool) (st : AuthState) : Outcome :=
  if en then .next (bump { st with enabled := false }) else .same

/-- `UserAdd(name)` with the `NoPassword` option `nob`: an empty name (`ErrUserEmpty`), an existing
user (`ErrUserAlreadyExist`), else the user with no roles and the option. (`ErrNoPasswordUser`, when
the password cannot be selected, is a refusal outside the model: `adminOut`'s `extra`; the request
model rules it out, `UserAddModel.pwSure`.) -/
def userAddF (name : GoString) (nob : Bool) (st : AuthState) : Outcome :=
  if name = [] then .err .userEmpty
  else if (st.users !! name).isSome then .err .userAlreadyExist
  else .next (bump (addUser st name nob))

/-- `UserDelete(name)`, having read the flag `en`: `root` with auth enabled
(`ErrInvalidAuthMgmt`); no such user (`ErrUserNotFound`); else deleted. -/
def userDeleteF (en : Bool) (name : GoString) (st : AuthState) : Outcome :=
  if en ∧ name = rootRole then .err .invalidAuthMgmt
  else match st.users !! name with
    | none => .err .userNotFound
    | some _ => .next (bump (delUser st name))

open Classical in
/-- `UserChangePassword(name)`, the request's password choice succeeding or not (`ok`:
`selectPwOk` of its passwords): no such user (`ErrUserNotFound`); a user with a password
(`NoPassword` false) whose choice fails (`ErrNoPasswordUser`); else the record rewritten with the same
roles and options and the new password, the revision bumped; `k` is what the request fixes of the new password's
stored bytes (`selectPwBytes`), a user with `NoPassword` storing none. (nomode D3 follow-up (a), 2026-11-28: until then
`ErrNoPasswordUser` was a refusal outside the model.) -/
def userChangePasswordF (name : GoString) (ok : Prop) (k : Option (List w8)) (st : AuthState) : Outcome :=
  match st.users !! name with
  | none => .err .userNotFound
  | some _ => if st.noPw name = true ∨ ok then .next (bump (changePw st name (if st.noPw name then none else k))) else .err .noPasswordUser

/-- `UserGrantRole(user, role)`: no such user (`ErrUserNotFound`); a role other than `root` that
does not exist (`ErrRoleNotFound`); a role the user has (nothing: "ignored"); else the user's
roles with the role, sorted (`sort.Strings`: some sorted permutation). -/
def userGrantRoleR (user role : GoString) : StepRel := fun st o =>
  match st.users !! user with
  | none => o = .err .userNotFound
  | some u =>
    if role ≠ rootRole ∧ (st.roles !! role).isNone then o = .err .roleNotFound
    else if role ∈ u then o = .same
    else ∃ u' : User, u'.Perm (u ++ [role]) ∧ u'.Pairwise go.GoStringLt ∧
      o = .next (bump (putUser st user u'))

/-- `UserRevokeRole(name, role)`, having read the flag `en`: `root`'s root role with auth
enabled (`ErrInvalidAuthMgmt`); no such user (`ErrUserNotFound`); a role the user lacks
(`ErrRoleNotGranted`); else the roles without it. -/
def userRevokeRoleF (en : Bool) (name role : GoString) (st : AuthState) : Outcome :=
  if en ∧ name = rootRole ∧ role = rootRole then .err .invalidAuthMgmt
  else match st.users !! name with
    | none => .err .userNotFound
    | some u =>
      if role ∈ u then .next (bump (putUser st name (u.filter fun r => r ≠ role)))
      else .err .roleNotGranted

/-- `RoleAdd(name)`: an empty name (`ErrRoleEmpty`), an existing role (`ErrRoleAlreadyExist`),
else the role with no permissions. -/
def roleAddF (name : GoString) (st : AuthState) : Outcome :=
  if name = [] then .err .roleEmpty
  else if (st.roles !! name).isSome then .err .roleAlreadyExist
  else .next (bump (putRole st name []))

/-- `RoleDelete(role)`, having read the flag `en`: `root` with auth enabled
(`ErrInvalidAuthMgmt`); no such role (`ErrRoleNotFound`); else the role deleted and revoked from
every user. -/
def roleDeleteF (en : Bool) (role : GoString) (st : AuthState) : Outcome :=
  if en ∧ role = rootRole then .err .invalidAuthMgmt
  else match st.roles !! role with
    | none => .err .roleNotFound
    | some _ => .next (bump (delRole st role))

/-- The permission `p` is the one `[key, rangeEnd)` (`bytes.Equal` on both). -/
def permAt (key rangeEnd : GoString) (p : Perm) : Prop := p.key = key ∧ p.rangeEnd = rangeEnd

instance permAt_decidable (key rangeEnd : GoString) (p : Perm) : Decidable (permAt key rangeEnd p) :=
  inferInstanceAs (Decidable (p.key = key ∧ p.rangeEnd = rangeEnd))

/-- `RoleRevokePermission(role, key, rangeEnd)` (`store.go:686-719`): no such role
(`ErrRoleNotFound`); else, when some stored permission is on `[key, rangeEnd)` (`bytes.Equal` on
both, whatever its type, `store.go:700-704`), the role's permissions without those, else
`ErrPermissionNotGranted` (nothing removed, `store.go:706-708`). A function of the state (nomode
X-a4: the role holds every stored permission). -/
def roleRevokePermissionR (role key rangeEnd : GoString) : StepRel := fun st o =>
  match st.roles !! role with
  | none => o = .err .roleNotFound
  | some ps =>
    if ∃ p ∈ ps, permAt key rangeEnd p then
      o = .next (bump (putRole st role (ps.filter fun p => ¬ permAt key rangeEnd p)))
    else o = .err .permissionNotGranted

/-- `p` inserted into `ps` before the first permission it is below (`permLt`): into a role sorted by
`permLt`, at its sorted place. -/
def permInsert (p : Perm) : Role → Role
  | [] => [p]
  | q :: qs => if permLt p q then p :: q :: qs else q :: permInsert p qs

/-- **The role's permissions after granting `w`**: those not on `w`'s range, with `w`'s inserted at
its place in the order `permSlice.Less` sorts by (`permInsert`), whatever its type (`store.go:845-849`
stores it unchecked; nomode X-a4). -/
def grantPerms (ps : Role) (w : PermW) : Role :=
  permInsert (permOfWire w) (ps.filter (fun p => ¬ permAt w.key w.rangeEnd p))

theorem permInsert_perm (p : Perm) : ∀ l : Role, (permInsert p l).Perm (p :: l)
  | [] => List.Perm.refl _
  | q :: qs => by
    simp only [permInsert]
    split
    · exact List.Perm.refl _
    · exact ((permInsert_perm p qs).cons q).trans (List.Perm.swap p q qs)

theorem permInsert_length (p : Perm) (l : Role) : (permInsert p l).length = l.length + 1 :=
  (permInsert_perm p l).length_eq

open Classical in
/-- `RoleGrantPermission(role, w)` for the wire permission `w` (`Buckets.lean`): no permission
given (`ErrPermissionNotGiven`, `w = none`); an invalid range (`ErrInvalidAuthMgmt`,
`isValidPermissionRange`); no such role (`ErrRoleNotFound`); else the role's permissions on `w`'s
range replaced by `w` (`grantPerms`). The fork's code (`acafa0317`, the auth plan's E3z,
2026-10-27; `issues/etcd-auth-grant-permission-same-key.md`) drops every permission on the range,
appends `w` and sorts the record by (key, range end) (`sort.Sort`, `permSlice.Less`: the fork's
`goose-lean-permsort`, nomode X-a1): a role's ranges being distinct, the sorted record is the
model's role, in order (`roleOut`). -/
def roleGrantPermissionR (role : GoString) (w : Option PermW) : StepRel := fun st o =>
  match w with
  | none => o = .err .permissionNotGiven
  | some w =>
    if ¬ rangeValid w.key w.rangeEnd then o = .err .invalidAuthMgmt
    else match st.roles !! role with
      | none => o = .err .roleNotFound
      | some ps => o = .next (bump (putRole st role (grantPerms ps w)))

/-! ## The steps keep the history's invariants -/

theorem permKeysOk_bump (st : AuthState) (h : permKeysOk st) : permKeysOk (bump st) := h

theorem permKeysOk_enabled (st : AuthState) (b : Bool) (h : permKeysOk st) :
    permKeysOk { st with enabled := b } := h

theorem permKeysOk_putUser (st : AuthState) (name : GoString) (roles : User) (h : permKeysOk st) :
    permKeysOk (putUser st name roles) := h

theorem permKeysOk_putUserRec (st : AuthState) (ur : UserRec) (k : Option (List w8))
    (h : permKeysOk st) : permKeysOk (putUserRec st ur k) := h

theorem permKeysOk_addUser (st : AuthState) (name : GoString) (nob : Bool) (h : permKeysOk st) :
    permKeysOk (addUser st name nob) := h

theorem permKeysOk_delUser (st : AuthState) (name : GoString) (h : permKeysOk st) :
    permKeysOk (delUser st name) := h

theorem permKeysOk_putRole (st : AuthState) (name : GoString) (ps : Role) (h : permKeysOk st)
    (hps : ∀ p ∈ ps, rangeValid p.key p.rangeEnd) : permKeysOk (putRole st name ps) := by
  intro r ps' hr p hp
  by_cases hrn : name = r
  · subst hrn
    simp only [putRole, GMap.lookup_insert] at hr
    cases hr
    exact hps p hp
  · simp only [putRole, GMap.lookup_insert_ne _ _ hrn] at hr
    exact h r ps' hr p hp

theorem permKeysOk_delRole (st : AuthState) (name : GoString) (h : permKeysOk st) :
    permKeysOk (delRole st name) := by
  intro r ps hr p hp
  by_cases hrn : name = r
  · subst hrn
    simp only [delRole, GMap.lookup_delete] at hr
    cases hr
  · simp only [delRole, GMap.lookup_delete_ne _ hrn] at hr
    exact h r ps hr p hp

/-- The `next` state of a step at a state with valid permission keys has them. -/
theorem permKeysOk_of_perm {ps ps' : Role} (hp : ps'.Perm ps)
    (h : ∀ p ∈ ps, rangeValid p.key p.rangeEnd) :
    ∀ p ∈ ps', rangeValid p.key p.rangeEnd := fun p hp' => h p (hp.mem_iff.1 hp')

/-! ## The authority, and an operation's outcome in the mode -/

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **The off mode's revision tie** at a share `q`, at the revision `r` (#89 1d.2, B1 option (a),
2026-12-05), in two phases: while the store's constructor owns the store, the share `q` of the ghost
variable `γo.rev` at `r` and of the one-shot `γo.frz`'s authority unshot (at `0`); afterwards the
one-shot shot (`tpShot γo.frz`) and the revision `1` ("revision stays 1 at off": `Recover` sets the
boot state's `1`, `AuthEnable` is vacuous off, `commitRevision` and a `setRevision` that appends need
the owning phase; an auth on/off switch, which would move the revision of a store built off, revisits
the frozen phase). The store's revision invariant holds a half (`revCur`), the authority (`authOwn`) a
quarter, the batch lock's share (`authLockShare`) the last quarter. -/
def offTie (γo : OffNames) (q : Qp) (r : Nat) : IProp GF :=
  iprop((ghostVar γo.rev q r ∗ monoNatAuthOwn γo.frz q 0) ∨ (tpShot γo.frz ∗ ⌜r = 1⌝))

instance offTie_timeless (γo : OffNames) (q : Qp) (r : Nat) : Timeless (offTie (GF := GF) γo q r) := by
  unfold offTie tpShot; infer_instance

/-- A share of a mono-nat's authority as two halves, both ways. -/
theorem monoNat_split_half (γ : GName) (q : Qp) (n : Nat) :
    (monoNatAuthOwn (GF := GF) γ q n : IProp GF) ⊣⊢ monoNatAuthOwn γ q.half n ∗ monoNatAuthOwn γ q.half n := by
  conv => lhs; rw [← Qp.half_add_half q]
  exact (monoNatAuthOwn_fractional γ n).fractional _ _

/-- The shot refutes an unshot share of the one-shot's authority. -/
theorem offFrz_shot (γo : OffNames) (q : Qp) :
    monoNatAuthOwn (GF := GF) γo.frz q 0 ∗ tpShot γo.frz ⊢ False := by
  unfold tpShot
  iintro ⟨Hm, #Hs⟩
  ihave %h := monoNatLbOwn_valid γo.frz q 0 1 $$ Hm Hs
  exact absurd h.2 (by decide)

/-- Two copies of the tie agree on the revision (both owning: the ghost variable's shares; both
frozen: `1`; one of each: the shot refutes the unshot authority). -/
theorem offTie_agree (γo : OffNames) (q1 q2 : Qp) (r1 r2 : Nat) :
    offTie (GF := GF) γo q1 r1 ∗ offTie γo q2 r2 ⊢ ⌜r1 = r2⌝ := by
  unfold offTie
  iintro ⟨(⟨H1, Hm1⟩ | ⟨#Hs1, %h1⟩), (⟨H2, Hm2⟩ | ⟨#Hs2, %h2⟩)⟩
  · icombine H1 H2 gives %h; ipureintro; exact h.2
  · iexfalso; iapply offFrz_shot γo q1 $$ [Hm1 Hs2]; iframe Hm1 Hs2
  · iexfalso; iapply offFrz_shot γo q2 $$ [Hm2 Hs1]; iframe Hm2 Hs1
  · ipureintro; omega

/-- A copy of the tie with the owning phase's other share is in the owning phase. -/
theorem offTie_owning (γo : OffNames) (q q' : Qp) (r : Nat) :
    offTie (GF := GF) γo q r ∗ monoNatAuthOwn γo.frz q' 0 ⊢
      ghostVar γo.rev q r ∗ monoNatAuthOwn γo.frz q 0 ∗ monoNatAuthOwn γo.frz q' 0 := by
  unfold offTie
  iintro ⟨(⟨H, Hm⟩ | ⟨#Hs, -⟩), Hm'⟩
  · iframe H Hm Hm'
  · iexfalso; iapply offFrz_shot γo q' $$ [Hm' Hs]; iframe Hm' Hs

/-- `offTie_agree`, keeping both copies. -/
theorem offTie_agreeK (γo : OffNames) (q1 q2 : Qp) (r1 r2 : Nat) :
    offTie (GF := GF) γo q1 r1 ∗ offTie γo q2 r2 ⊢ offTie γo q1 r1 ∗ offTie γo q2 r2 ∗ ⌜r1 = r2⌝ := by
  unfold offTie
  iintro ⟨(⟨H1, Hm1⟩ | ⟨#Hs1, %h1⟩), (⟨H2, Hm2⟩ | ⟨#Hs2, %h2⟩)⟩
  · icombine H1 H2 gives %h
    isplitl [H1 Hm1]; · ileft; iframe H1 Hm1
    isplitl [H2 Hm2]; · ileft; iframe H2 Hm2
    ipureintro; exact h.2
  · iexfalso; iapply offFrz_shot γo q1 $$ [Hm1 Hs2]; iframe Hm1 Hs2
  · iexfalso; iapply offFrz_shot γo q2 $$ [Hm2 Hs1]; iframe Hm2 Hs1
  · isplitl []; · iright; iframe Hs1; ipureintro; exact h1
    isplitl []; · iright; iframe Hs2; ipureintro; exact h2
    ipureintro; omega

/-- The owning phase's shares against a copy of the tie: the copy is owning too, at the same revision. -/
theorem offTie_agreeO (γo : OffNames) (q q' : Qp) (l r : Nat) :
    ghostVar (GF := GF) γo.rev q l ∗ monoNatAuthOwn γo.frz q 0 ∗ offTie γo q' r ⊢
      ⌜l = r⌝ ∗ ghostVar γo.rev q l ∗ monoNatAuthOwn γo.frz q 0 ∗ ghostVar γo.rev q' r ∗
        monoNatAuthOwn γo.frz q' 0 := by
  iintro ⟨Hg, Hm, Ht⟩
  icases offTie_owning γo q' q r $$ [Ht Hm] with ⟨Hg', Hm', Hm⟩
  · iframe Ht Hm
  icombine Hg Hg' gives %h
  iframe Hg Hm Hg' Hm'
  ipureintro; exact h.2

/-- **The admin side's authority** in the mode `M`, the history `hs` (see the file header):
`on γa`, the admin side's half of the history and half the latest state's ghost variable (the
other half is the store's revision invariant's, `InvAuth.lean`); `offN γo`, the states disabled (and
one at least), with a quarter of the revision tie at the latest state's revision (`offTie`; #89 1d.2);
`any`, nothing. -/
def authOwn (M : AuthMode) (hs : List AuthState) : IProp GF :=
  match M with
  | .on γa => iprop(authHistHalf γa hs ∗ ∃ st : AuthState, ⌜hs.getLast? = some st⌝ ∗ authCurHalf γa st)
  | .offN γo => iprop(⌜hs ≠ [] ∧ ∀ st ∈ hs, st.enabled = false⌝ ∗
      ∃ l : AuthState, ⌜hs.getLast? = some l⌝ ∗ offTie γo (1 : Qp).half.half l.revision)
  | .any => iprop(True)

/-- **The batch lock's share of the authority** (the auth plan's S4f): `on γa`, the lock's half
of the history; `offN γo` (#89 1d.2), the last quarter of the revision tie's owning phase at the latest
state's revision (so the tie is owned while the share is out: only the store's constructor commits
off); `any`, nothing. -/
def authLockShare (M : AuthMode) (hs : List AuthState) : IProp GF :=
  match M with
  | .on γa => authLockQ γa hs
  | .offN γo => iprop(∃ l : AuthState, ⌜hs.getLast? = some l⌝ ∗
      ghostVar γo.rev (1 : Qp).half.half l.revision ∗ monoNatAuthOwn γo.frz (1 : Qp).half.half 0)
  | .any => iprop(True)

/-- **The authority inside a batch transaction** (the auth plan's S4f): `on γa`, the history's
whole authority (the admin side's half joined with the lock's, `authOwnF_split`) and half the
latest state's ghost variable; `offN γo`, the states disabled with half the revision tie, in its owning
phase only (#89 1d.2: the authority's quarter and the lock's); `any`, nothing. -/
def authOwnF (M : AuthMode) (hs : List AuthState) : IProp GF :=
  match M with
  | .on γa => iprop(authHist γa hs ∗ ∃ st : AuthState, ⌜hs.getLast? = some st⌝ ∗ authCurHalf γa st)
  | .offN γo => iprop(⌜hs ≠ [] ∧ ∀ st ∈ hs, st.enabled = false⌝ ∗
      ∃ l : AuthState, ⌜hs.getLast? = some l⌝ ∗ ghostVar γo.rev (1 : Qp).half l.revision ∗
        monoNatAuthOwn γo.frz (1 : Qp).half 0)
  | .any => iprop(True)

/-- The state the backend's batch transaction finds, given the authority `hs`: `on γa`, the
latest; `offN _`, a disabled one at the latest state's revision (#89 1d.2); `any`, any. -/
def histLast (M : AuthMode) (hs : List AuthState) (st : AuthState) : Prop :=
  match M with
  | .on _ => hs.getLast? = some st
  | .offN _ => st.enabled = false ∧ ∀ l, hs.getLast? = some l → st.revision = l.revision
  | .any => True

theorem authOwn_any (hs : List AuthState) : ⊢ authOwn (GF := GF) .any hs := by
  unfold authOwn; itrivial

theorem authOwnF_any (hs : List AuthState) : ⊢ authOwnF (GF := GF) .any hs := by
  unfold authOwnF; itrivial

/-- The authority inside a transaction is the admin side's and the lock's. -/
theorem authOwnF_split (M : AuthMode) (hs : List AuthState) :
    authOwnF (GF := GF) M hs ⊣⊢ authOwn M hs ∗ authLockShare M hs := by
  cases M with
  | on γa =>
    simp only [authOwnF, authOwn, authLockShare]
    constructor
    · iintro ⟨Hh, Hc⟩
      icases (authHist_split γa hs).1 $$ Hh with ⟨H1, H2⟩
      iframe H1 Hc H2
    · iintro ⟨⟨H1, Hc⟩, H2⟩
      iframe Hc; iapply (authHist_split γa hs).2; iframe H1 H2
  | offN γo =>
    simp only [authOwnF, authOwn, authLockShare]
    constructor
    · iintro ⟨%H, %l, %Hl, Hg, Hm⟩
      icases (ghostVar_split_half γo.rev _ l.revision).1 $$ Hg with ⟨Hg1, Hg2⟩
      icases (monoNat_split_half γo.frz _ 0).1 $$ Hm with ⟨Hm1, Hm2⟩
      isplitl [Hg1 Hm1]
      · isplitr; ipureintro; exact H
        iexists l; isplitr; ipureintro; exact Hl
        unfold offTie; ileft; iframe Hg1 Hm1
      · iexists l; iframe Hg2 Hm2; ipureintro; exact Hl
    · iintro ⟨⟨%H, %l, %Hl, Ht⟩, %l', %Hl', Hg2, Hm2⟩
      rw [Hl] at Hl'; cases Hl'
      icases offTie_owning γo _ _ _ $$ [Ht Hm2] with ⟨Hg1, Hm1, Hm2⟩
      · iframe Ht Hm2
      isplitr; ipureintro; exact H
      iexists l; isplitr; ipureintro; exact Hl
      isplitl [Hg1 Hg2]
      · iapply (ghostVar_split_half γo.rev _ l.revision).2; iframe Hg1 Hg2
      · iapply (monoNat_split_half γo.frz _ 0).2; iframe Hm1 Hm2
  | any =>
    simp only [authOwnF, authOwn, authLockShare]
    constructor
    · iintro -; isplitl <;> itrivial
    · iintro -; itrivial

/-- **What the batch lock holds with the buckets at `st`** (the auth plan's S4f): its share of
some history whose latest state (`histLast`) is `st`. -/
def authLockI (M : AuthMode) (st : AuthState) : IProp GF :=
  iprop(∃ hs : List AuthState, authLockShare M hs ∗ ⌜histLast M hs st⌝)

/-- **`Lock()`'s join**: the admin side's authority and the lock's share agree on the history, so
the buckets hold the admin side's latest state. -/
theorem authOwn_lockI_join (M : AuthMode) (hs : List AuthState) (st : AuthState) :
    ⊢ authOwn (GF := GF) M hs -∗ authLockI M st -∗ authOwnF M hs ∗ ⌜histLast M hs st⌝ := by
  iintro Hown HI
  iunfold authLockI at HI
  icases HI with ⟨%hs', Hsh, %Hl⟩
  cases M with
  | on γa =>
    simp only [authOwn, authLockShare]
    icases Hown with ⟨Hh, Hc⟩
    ihave %Heq := authHistHalf_lockQ_agree γa hs hs' $$ Hh Hsh
    subst Heq
    isplitl
    · iapply (authOwnF_split (.on γa) hs).2
      simp only [authOwn, authLockShare]; iframe Hh Hc Hsh
    · ipureintro; exact Hl
  | offN γo =>
    simp only [histLast] at Hl ⊢
    iunfold authOwn at Hown
    iunfold authLockShare at Hsh
    icases Hown with ⟨%H, %l, %Hl0, Ht⟩
    icases Hsh with ⟨%l', %Hl', Hg', Hm'⟩
    icases offTie_owning γo _ _ _ $$ [Ht Hm'] with ⟨Hg, Hm, Hm'⟩
    · iframe Ht Hm'
    icombine Hg Hg' gives %Hag
    obtain ⟨-, Hrev⟩ := Hag
    isplitl
    · iapply (authOwnF_split (.offN γo) hs).2
      simp only [authOwn, authLockShare]
      isplitl [Hg Hm]
      · isplitr; ipureintro; exact H
        iexists l; isplitr; ipureintro; exact Hl0
        unfold offTie; ileft; iframe Hg Hm
      · iexists l; isplitr; ipureintro; exact Hl0
        rw [Hrev]; iframe Hg' Hm'
    · ipureintro
      refine ⟨Hl.1, fun l2 h2 => ?_⟩
      rw [Hl0] at h2; cases h2
      rw [Hl.2 l' Hl', Hrev]
  | any =>
    isplitl
    · iapply authOwnF_any
    · ipureintro; simp only [histLast]

/-- **`Unlock()`'s split**: the lock takes its share back with the buckets at the latest state. -/
theorem authOwnF_lockI_split (M : AuthMode) (hs : List AuthState) (st : AuthState)
    (hl : histLast M hs st) :
    authOwnF (GF := GF) M hs ⊢ authOwn M hs ∗ authLockI M st := by
  iintro H
  icases (authOwnF_split M hs).1 $$ H with ⟨Hown, Hsh⟩
  iframe Hown
  iunfold authLockI
  iexists hs; iframe Hsh; ipureintro; exact hl

/-- The authority keeps a recorded state (a bupd: the lower bound is taken from the authority). -/
theorem authHist_stateAt_keep (γa : AuthNames) (hs : List AuthState) (i : Nat) (st : AuthState)
    (h : hs[i]? = some st) :
    authHist (GF := GF) γa hs ⊢ |==> (authHist γa hs ∗ authStateAt γa i st) := by
  unfold authHist authStateAt
  iintro ⟨H, %Hk⟩
  ihave #Hlb := monoListLbOwn_get γa.hist _ hs $$ H
  imodintro
  iframe H
  isplitr
  · ipureintro; exact Hk
  isplitl []
  · iapply (monoListIdxOwn_get i st h) $$ Hlb
  · ipureintro; exact Hk st (List.mem_of_getElem? h)

/-- The latest state is recorded (`on γa`). -/
theorem authOwnF_last (γa : AuthNames) (hs : List AuthState) :
    authOwnF (GF := GF) (.on γa) hs ⊢ |==> (authOwnF (.on γa) hs ∗
      ∃ st : AuthState, ⌜hs.getLast? = some st⌝ ∗ authStateAt γa (hs.length - 1) st) := by
  simp only [authOwnF]
  iintro ⟨Hh, ⟨%st, %Hl, Hc⟩⟩
  have hi : hs[hs.length - 1]? = some st := by
    cases hs with
    | nil => cases Hl
    | cons x xs =>
      rw [List.getLast?_eq_getElem?] at Hl
      exact Hl
  imod (authHist_stateAt_keep γa hs (hs.length - 1) st hi) $$ Hh with ⟨Hh, #Hst⟩
  imodintro
  iframe Hh
  isplitl [Hc]
  · iexists st; iframe Hc; ipureintro; exact Hl
  · iexists st; iframe Hst; ipureintro; exact Hl

/-- **The cap's permission to append `st'` to `hs`** (persistent; H5, 2026-10-29): in `on γa`, a
lower bound of the cap at `hs ++ [st']` (`capLb`), which the store's revision invariant keeps with
its quarter of the history (`revCur`), so the history stays below the cap; in the other modes
nothing. The store's client raises the cap (`capAuth`) before a step may append. -/
def capNext (M : AuthMode) (hs : List AuthState) (st' : AuthState) : IProp GF :=
  match M with
  | .on γa => capLb γa (hs ++ [st'])
  | _ => iprop(True)

instance capNext_persistent (M : AuthMode) (hs : List AuthState) (st' : AuthState) :
    Persistent (capNext (GF := GF) M hs st') := by
  unfold capNext; cases M <;> infer_instance

/-- **The cap's permission for a step** (persistent; H5): for the step relation `R`, every `.next`
state `R` allows at the latest state of `hs` may be appended (`capNext`). An op's spec takes it of
its own step. -/
def capNextM (M : AuthMode) (hs : List AuthState) (R : StepRel) : IProp GF :=
  iprop(□ ∀ st : AuthState, ∀ st' : AuthState, ⌜histLast M hs st ∧ R st (.next st')⌝ -∗
    capNext M hs st')

instance capNextM_persistent (M : AuthMode) (hs : List AuthState) (R : StepRel) :
    Persistent (capNextM (GF := GF) M hs R) := by
  unfold capNextM; infer_instance

theorem capNextM_use (M : AuthMode) (hs : List AuthState) (R : StepRel) (st st' : AuthState)
    (hl : histLast M hs st) (hR : R st (.next st')) :
    capNextM (GF := GF) M hs R ⊢ capNext M hs st' := by
  unfold capNextM
  iintro #H
  iapply H; ipureintro; exact ⟨hl, hR⟩

/-- `AuthEnable`'s step at the state's own flag (H5): the store's step reads the flag `en`, which
in `on γa` is the latest state's (`latestTie`); the cap's permission is given at that flag. -/
def authEnableOwnR : StepRel := fun st o => o = authEnableF st.enabled st

/-- The cap's permission at every flag gives it at the state's own. -/
theorem capNextM_authEnableOwn (M : AuthMode) (hs : List AuthState) :
    (□ ∀ en : Bool, capNextM (GF := GF) M hs (stepOf (authEnableF en))) ⊢
      capNextM M hs authEnableOwnR := by
  unfold capNextM
  iintro #H !> %st %st' %h
  iapply H $$ %st.enabled %st %st'
  ipureintro; exact ⟨h.1, h.2⟩

/-- The cap's permission at the state's own flag gives it at the flag `b0` the latest state has
(in `on γa`; elsewhere `capNext` is trivial). -/
theorem capNextM_authEnableOwn_at (M : AuthMode) (hs : List AuthState) (b0 : Bool)
    (h : ∀ γa, M = .on γa → ∀ st, hs.getLast? = some st → st.enabled = b0) :
    capNextM (GF := GF) M hs authEnableOwnR ⊢ capNextM M hs (stepOf (authEnableF b0)) := by
  cases M with
  | on γa =>
    unfold capNextM
    iintro #H !> %st %st' %hh
    iapply H
    ipureintro
    refine ⟨hh.1, ?_⟩
    have he := h γa rfl st hh.1
    show _ = authEnableF st.enabled st
    rw [he]; exact hh.2
  | offN _ => iintro -; unfold capNextM capNext; iintro !> %_ %_ -; itrivial
  | any => iintro -; unfold capNextM capNext; iintro !> %_ %_ -; itrivial

/-- **A flag-reading step at the state's own flag** (nomode D3, 2026-11-28; `authEnableOwnR`'s
form for `AuthDisable`, `UserDelete`, `UserRevokeRole`, `RoleDelete`): the step `F en` at the flag
`en` the store read, which in `on γa` is the latest state's. -/
def ownFlagR (F : Bool → AuthState → Outcome) : StepRel := fun st o => o = F st.enabled st

/-- The cap's permission at every flag gives it at the state's own. -/
theorem capNextM_ownFlag (M : AuthMode) (hs : List AuthState) (F : Bool → AuthState → Outcome) :
    (□ ∀ en : Bool, capNextM (GF := GF) M hs (stepOf (F en))) ⊢ capNextM M hs (ownFlagR F) := by
  unfold capNextM
  iintro #H !> %st %st' %h
  iapply H $$ %st.enabled %st %st'
  ipureintro; exact ⟨h.1, h.2⟩

/-- The cap's permission at the state's own flag gives it at the flag `b0` the latest state has
(in `on γa`; elsewhere `capNext` is trivial). -/
theorem capNextM_ownFlag_at (M : AuthMode) (hs : List AuthState) (F : Bool → AuthState → Outcome)
    (b0 : Bool) (h : ∀ γa, M = .on γa → ∀ st, hs.getLast? = some st → st.enabled = b0) :
    capNextM (GF := GF) M hs (ownFlagR F) ⊢ capNextM M hs (stepOf (F b0)) := by
  cases M with
  | on γa =>
    unfold capNextM
    iintro #H !> %st %st' %hh
    iapply H
    ipureintro
    refine ⟨hh.1, ?_⟩
    have he := h γa rfl st hh.1
    show _ = F st.enabled st
    rw [he]; exact hh.2
  | offN _ => iintro -; unfold capNextM capNext; iintro !> %_ %_ -; itrivial
  | any => iintro -; unfold capNextM capNext; iintro !> %_ %_ -; itrivial

/-- `capNextM_use` for a step function. -/
theorem capNextM_step (M : AuthMode) (hs : List AuthState) (f : AuthState → Outcome)
    (st st' : AuthState) (hl : histLast M hs st) (h : f st = .next st') :
    capNextM (GF := GF) M hs (stepOf f) ⊢ capNext M hs st' :=
  capNextM_use M hs (stepOf f) st st' hl h.symm

theorem capNextM_off {γo : OffNames} (hs : List AuthState) (R : StepRel) :
    ⊢ capNextM (GF := GF) (.offN γo) hs R := by
  unfold capNextM capNext; iintro !> %_ %_ -; itrivial

theorem capNextM_any (hs : List AuthState) (R : StepRel) : ⊢ capNextM (GF := GF) .any hs R := by
  unfold capNextM capNext; iintro !> %_ %_ -; itrivial

end ghost

section res
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The error `err` is the variable of `e` (persistent). -/
def authErrOf (e : AuthErr) (err : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, globalAddr e.var ↦□ GoInterface.ok ei ∗ ⌜err = GoInterface.ok ei⌝)

instance authErrOf_persistent (e : AuthErr) (err : GoInterface) :
    Persistent (authErrOf (GF := GF) e err) := by
  unfold authErrOf; infer_instance

/-- The authority after the outcome `o`, with the error returned: refused, unchanged and the
error's variable; nothing, unchanged and `nil`; the next state appended and `nil`. -/
def outRes (M : AuthMode) (hs : List AuthState) (o : Outcome) (err : GoInterface) : IProp GF :=
  match o with
  | .err e => iprop(authOwn M hs ∗ authErrOf e err)
  | .same => iprop(authOwn M hs ∗ ⌜err = GoInterface.nil⌝)
  | .next st' => iprop(authOwn M (hs ++ [st']) ∗ ⌜err = GoInterface.nil⌝)

/-- **An admin operation's result** in the mode `M`, from the authority `hs`, for the step `R`
and the data-dependent refusals `extra` (errors the model does not decide, the state unchanged):
the outcome of `R` at the state the transaction found (`histLast`), with the authority after it
(`outRes`), or one of the `extra` errors. -/
def adminOut (M : AuthMode) (hs : List AuthState) (R : StepRel) (extra : AuthErr → Prop)
    (err : GoInterface) : IProp GF :=
  iprop((∃ e : AuthErr, ⌜extra e⌝ ∗ authOwn M hs ∗ authErrOf e err) ∨
    (∃ (st : AuthState) (o : Outcome), ⌜histLast M hs st ∧ R st o⌝ ∗ outRes M hs o err))

/-- No data-dependent refusal. -/
def noExtra : AuthErr → Prop := fun _ => False

/-- **An admin operation that returned without the batch lock kept the authority** (T10 step 2): an
error (`.err` outcomes and data-dependent refusals keep it; `.same` and `.next` return `nil`), or a
step whose every outcome is `.same` (`AuthEnable` already enabled, `AuthDisable` already disabled). -/
theorem adminOut_keep (M : AuthMode) (hs : List AuthState) (R : StepRel) (extra : AuthErr → Prop)
    (err : GoInterface) (h : err ≠ GoInterface.nil ∨ ∀ st o, R st o → o = .same) :
    adminOut (GF := GF) M hs R extra err ⊢ authOwn M hs := by
  iintro H
  iunfold adminOut at H
  icases H with (⟨%e, -, Ho, -⟩ | ⟨%st, %o, %hR, Ho⟩)
  · iexact Ho
  · cases o with
    | err e => iunfold outRes at Ho; icases Ho with ⟨Ho, -⟩; iexact Ho
    | same => iunfold outRes at Ho; icases Ho with ⟨Ho, -⟩; iexact Ho
    | next st' =>
      iunfold outRes at Ho; icases Ho with ⟨-, %he⟩
      exfalso
      rcases h with h | h
      · exact h he
      · exact absurd (h _ _ hR.2) (by simp)

/-- **A step's premises** (see the file header): at the state the transaction finds, the
revision fits a `uint64` after the bump, a `next` state's permissions fit the cache's trees, and
(S0's F4, 2026-11-12) the users' roles are valid UTF-8 there and in a `next` state (what
`UnsafePutUser` needs of the roles it writes), and (the re-review's m1) the stored names are
non-empty there (what `UnsafePutUser`/`UnsafePutRole` need of a stored record's name). In the off
modes `False` (#89 1d.2: the admin writes are vacuous off; until then false of a disabled state at
revision `2^64-1`, which `histLast` no longer reaches once it ties the revision). -/
def stepOk (M : AuthMode) (hs : List AuthState) (R : StepRel) : Prop :=
  match M with
  | .offN _ => False
  | _ => ∀ st : AuthState, histLast M hs st →
    st.revision + 1 < 2 ^ 64 ∧
      (∀ (o : Outcome) (st' : AuthState), R st o → o = .next st' → permsFit st' ∧ rolesUtf8 st') ∧
      rolesUtf8 st ∧ namesOk st

/-- No step is admitted off. -/
theorem stepOk_off_false {γo : OffNames} {hs : List AuthState} {R : StepRel} :
    ¬ stepOk (.offN γo) hs R := fun h => h

/-- A step admitted: not an off mode. -/
theorem stepOk_isOn {M : AuthMode} {hs : List AuthState} {R : StepRel} (h : stepOk M hs R) :
    M.isOn = true := by
  cases M with
  | offN _ => exact absurd h stepOk_off_false
  | any => rfl
  | on _ => rfl

/-- A step's premises, at a state the transaction finds. -/
theorem stepOk_at {M : AuthMode} {hs : List AuthState} {R : StepRel} (h : stepOk M hs R)
    (st : AuthState) (hl : histLast M hs st) :
    st.revision + 1 < 2 ^ 64 ∧
      (∀ (o : Outcome) (st' : AuthState), R st o → o = .next st' → permsFit st' ∧ rolesUtf8 st') ∧
      rolesUtf8 st ∧ namesOk st := by
  cases M with
  | offN _ => exact absurd h stepOk_off_false
  | any => exact h st hl
  | on γa => exact h st hl

end res

end auth
end EtcdGrove
end Perennial
