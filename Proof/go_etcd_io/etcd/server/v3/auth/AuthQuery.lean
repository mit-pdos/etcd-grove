/-
**The auth queries and their right answers** (#102 item 5, 2026-12-22), purely: `UserGet`, `UserList`, `RoleGet`,
`RoleList` and `AuthStatus` (`AuthQuery`), what each returns (`AuthQuery.Ans`), who may ask it at an auth state
(`authQueryMay`) and what the state answers (`authQueryIs`). One definition for every layer: the apply thread's reply,
the proposer's, the gRPC entries' and the client's across machines (`authQueryAns`).

A query changes nothing: it is an entry of raft's log (`v3_server.go`, each a `raftRequest`), and its answer is of the
auth state the entry meets. (The apply layer runs it beside the admin requests, `apply.AdminReq.query`, with the auth
history as it was.)
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Reads

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

/-- **An auth query** (the five auth requests that change nothing). -/
inductive AuthQuery where
  | userGet (name : GoString)
  | userList
  | roleGet (role : GoString)
  | roleList
  | authStatus

/-- **What a query returns**: `UserGet` the user's roles, `UserList` the users' names, `RoleGet` the role's permissions,
`RoleList` the roles' names, `AuthStatus` whether auth is on and the auth revision. -/
@[reducible] def AuthQuery.Ans : AuthQuery → Type
  | .userGet _ => List GoString
  | .userList => List GoString
  | .roleGet _ => List PermW
  | .roleList => List GoString
  | .authStatus => Bool × w64

/-- **The queries the apply layer runs so far**: all but `RoleGet`. Its reply holds the store's own
`*authpb.Permission` messages (`resp.Perm = append(resp.Perm, r.KeyPermission...)`, `auth/store.go`), or the package's
`rootPerm`, and nothing says yet that those are frozen protobuf messages: the backend's contract keeps a permission's size
cache in an invariant of its own and leaves its `state` out (`ownPermS`), and the package's initializer says nothing of
`rootPerm`. The layers above the store are proved for `RoleGet` too, at a reply saying so (`apply.roleGetOutFz`); once
`authStore.RoleGet` gives that one, this is `True`. -/
def AuthQuery.served : AuthQuery → Prop
  | .roleGet _ => False
  | _ => True

/-- The list queries: they need the admin permission, checked before the dispatch (`needAdminPermission`). -/
def AuthQuery.isList : AuthQuery → Prop
  | .userList | .roleList => True
  | _ => False

section defs
variable [GooseExts] [GoGlobalContext]

/-- **The user `user` may ask `q` at the state `st`** (`apply/auth.go`; `user` is the request header's, empty for a
request with no principal): `UserList` and `RoleList` an administrator (`adminOk`, which reads no revision; anyone while
auth is off); `UserGet` also the user it names; `RoleGet` also a user having the role; `AuthStatus` anyone
(`authApplierV3` has no check of it, on purpose: etcd-io/etcd#20802). -/
def authQueryMay (st : AuthState) (user : GoString) : AuthQuery → Prop
  | .userGet name => adminOk st (some ⟨user, 0⟩) ∨ user = name
  | .roleGet role => adminOk st (some ⟨user, 0⟩) ∨ ∃ u, st.users !! user = some u ∧ role ∈ u
  | .userList | .roleList => adminOk st (some ⟨user, 0⟩)
  | .authStatus => True

/-- **The answer of the state `st` to `q`** (`auth/store.go`). A user's roles and a role's permissions are the stored
ones, in the stored order; a query of an absent user or role has no answer (it fails). The lists are each name once, in no
promised order (`rolesListed`: the names `GetAllRoles` lists). The revision is the state's, which counts the changes.
Of the role `root`, `RoleGet` answers the package's `rootPerm`, whatever the role's record holds: left open here
(as `roleGetOut`; the code answers `READWRITE` on `["", "\x00")`). -/
def authQueryIs (st : AuthState) : (q : AuthQuery) → q.Ans → Prop
  | .userGet name, roles => st.users !! name = some roles
  | .userList, names => names.Nodup ∧ ∀ n, n ∈ names ↔ (st.users !! n).isSome
  | .roleGet role, ps => ∃ r, st.roles !! role = some r ∧ (role = rootRole ∨ r = ps.map permOfWire)
  | .roleList, names => rolesListed names st
  | .authStatus, a => a.1 = st.enabled ∧ uint.nat a.2 = st.revision

/-- **`a` is the answer to `q` asked by `user` at `st`**: `user` may ask it there, and it is what `st` answers. -/
def authQueryAns (st : AuthState) (user : GoString) (q : AuthQuery) (a : q.Ans) : Prop :=
  authQueryMay st user q ∧ authQueryIs st q a

/-- The administrator check reads no revision. -/
theorem adminOk_rev (st : AuthState) (user : GoString) (r r' : Nat) :
    adminOk st (some ⟨user, r⟩) ↔ adminOk st (some ⟨user, r'⟩) := by
  unfold adminOk
  constructor <;> rintro (h | ⟨a, u, ha, h1, h2, h3⟩)
  · exact Or.inl h
  · cases ha; exact Or.inr ⟨_, u, rfl, h1, h2, h3⟩
  · exact Or.inl h
  · cases ha; exact Or.inr ⟨_, u, rfl, h1, h2, h3⟩

/-- With auth on, a user without the role root (or no user at all) is no administrator. -/
theorem not_adminOk_of_not_root (st : AuthState) (user : GoString) (hen : st.enabled = true)
    (hu : ∀ u, st.users !! user = some u → ¬ isRoot u) : ¬ adminOk st (some ⟨user, 0⟩) := by
  rintro (h | ⟨a, u, ha, -, h2, h3⟩)
  · rw [hen] at h; cases h
  · cases ha; exact hu u h2 h3

/-- **Refused `UserList` and `RoleList`**: with auth on, to a user without the role root. -/
theorem authQueryMay_lists_refused (st : AuthState) (user : GoString) (hen : st.enabled = true)
    (hu : ∀ u, st.users !! user = some u → ¬ isRoot u) :
    ¬ authQueryMay st user .userList ∧ ¬ authQueryMay st user .roleList :=
  ⟨not_adminOk_of_not_root st user hen hu, not_adminOk_of_not_root st user hen hu⟩

/-- **Refused `UserGet`**: with auth on, to a user without the role root who is not the user named. -/
theorem authQueryMay_userGet_refused (st : AuthState) (user name : GoString) (hen : st.enabled = true)
    (hu : ∀ u, st.users !! user = some u → ¬ isRoot u) (hne : user ≠ name) :
    ¬ authQueryMay st user (.userGet name) := by
  rintro (h | h)
  · exact not_adminOk_of_not_root st user hen hu h
  · exact hne h

/-- **Refused `RoleGet`**: with auth on, to a user without the role root who has not the role named. -/
theorem authQueryMay_roleGet_refused (st : AuthState) (user role : GoString) (hen : st.enabled = true)
    (hu : ∀ u, st.users !! user = some u → ¬ isRoot u) (hr : ∀ u, st.users !! user = some u → role ∉ u) :
    ¬ authQueryMay st user (.roleGet role) := by
  rintro (h | ⟨u, h1, h2⟩)
  · exact not_adminOk_of_not_root st user hen hu h
  · exact hr u h1 h2

/-- Two answers to `UserGet` at one state are equal. -/
theorem authQueryIs_userGet_det (st : AuthState) (name : GoString) (a b : List GoString)
    (ha : authQueryIs st (.userGet name) a) (hb : authQueryIs st (.userGet name) b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

/-- `UserList`'s answer holds the names of any other answer at the state. -/
theorem authQueryIs_userList_perm (st : AuthState) (a b : List GoString)
    (ha : authQueryIs st .userList a) (hb : authQueryIs st .userList b) : a.Perm b :=
  (List.perm_ext_iff_of_nodup ha.1 hb.1).2 fun n => (ha.2 n).trans (hb.2 n).symm

end defs

end auth
end EtcdGrove
end Perennial
