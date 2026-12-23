/-
**The authAdmin workload's auth states** (#101 item 6, `examples/etcd/dist/client/authadmin.go`; pure): the
nineteen administration requests root (and the set-up's anonymous client) sends, in order (`aaRq k`), and what
is known of the auth state after the first `k` of them (`aaV k`, read through `aaFits`: the enabled flag, the
users, `root` and `w` at most, the roles, `rw` at most). Each request's successful step from a state of view `aaV k` changes the
state to one of view `aaV (k+1)` (`aa_next`, `aa_moves`), so the history the workload owns grows by exactly one
state per request. After a revocation the principal concerned is refused (`aaShut`): a write's permission check
(`kvGranted`) and a read's (`auth.permitted`) both fail for every header user the principal may be bound to
(`aaShut_put`, `aaShut_read`). After a grant the principal is permitted (`aaOpen`): auth is off, or its roles cover
the probes' requests (`aaProbe`). Beside the view, `aaPwFits k` follows `w`'s stored password from its creation to
its deletion: `w` has one, and after the change (request 15) it is a hash of the new password (`aaPw_next`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.go_etcd_io.etcd.server.v3.auth.PwAccepts
public import Proof.go_etcd_io.etcd.server.v3.auth.PermTree

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open auth go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- What the workload knows of an auth state: the enabled flag, the roles of `root` and `w`, the role
`rw`'s permissions (and, in `aaFits`, that there is no user with the empty name). -/
structure AAV where
  en : Bool
  root : Option (List GoString)
  w : Option (List GoString)
  rw : Option (List auth.Perm)

/-- The permission root grants role `rw`: `READWRITE` on `[au/, au0)`. -/
def aaPerm : PermW := ⟨W32 2, go!"au/", go!"au0"⟩

/-- What the view `v` says of a state at the names it knows. -/
def aaSees (v : AAV) (st : AuthState) : Prop :=
  st.enabled = v.en ∧ st.users !! ([] : GoString) = none ∧ st.users !! go!"root" = v.root ∧
    st.users !! go!"w" = v.w ∧ st.roles !! go!"rw" = v.rw

/-- **No other names** (#102 item 5, 2026-12-22: what `UserList` and `RoleList` show): every user is `root` or `w`, every
role is `rw` (`UserGrantRole root root` needs no role `root`, and makes none). -/
def aaOnly (st : AuthState) : Prop :=
  (∀ n, (st.users !! n).isSome → n = go!"root" ∨ n = go!"w") ∧ ∀ n, (st.roles !! n).isSome → n = go!"rw"

/-- **A state of view `v`.** -/
def aaFits (v : AAV) (st : AuthState) : Prop := aaSees v st ∧ aaOnly st

theorem aaOnly_boot : aaOnly srvAuthSt0 := by
  constructor <;> intro n h <;> simp [srvAuthSt0, bump, bootState] at h

theorem aaOnly_putUser (st x : AuthState) (u : GoString) (rs : User) (h : aaOnly st)
    (hu : u = go!"root" ∨ u = go!"w") (hx : x.users = GMap.insert u rs st.users) (hr : x.roles = st.roles) :
    aaOnly x := by
  refine ⟨fun n hn => ?_, by rw [hr]; exact h.2⟩
  rw [hx] at hn
  by_cases he : u = n
  · exact he ▸ hu
  · exact h.1 n (by simpa [he] using hn)

theorem aaOnly_putRole (st x : AuthState) (ps : auth.Role) (h : aaOnly st) (hx : x.users = st.users)
    (hr : x.roles = GMap.insert go!"rw" ps st.roles) : aaOnly x := by
  refine ⟨by rw [hx]; exact h.1, fun n hn => ?_⟩
  rw [hr] at hn
  by_cases he : go!"rw" = n
  · exact he.symm
  · exact h.2 n (by simpa [he] using hn)

theorem aaOnly_same (st x : AuthState) (h : aaOnly st) (hx : x.users = st.users) (hr : x.roles = st.roles) :
    aaOnly x := by
  unfold aaOnly; rw [hx, hr]; exact h

theorem aaOnly_delUser (st : AuthState) (u : GoString) (h : aaOnly st) : aaOnly (bump (delUser st u)) := by
  refine ⟨fun n hn => ?_, h.2⟩
  change (GMap.delete u st.users !! n).isSome at hn
  by_cases he : u = n
  · simp [he] at hn
  · exact h.1 n (by simpa [he] using hn)

theorem aaOnly_delRole (st : AuthState) (r : GoString) (h : aaOnly st) : aaOnly (bump (delRole st r)) := by
  refine ⟨fun n hn => h.1 n ?_, fun n hn => ?_⟩
  · simpa [bump, delRole] using hn
  · change (GMap.delete r st.roles !! n).isSome at hn
    by_cases he : r = n
    · simp [he] at hn
    · exact h.2 n (by simpa [he] using hn)

/-- **The view after the first `k` administration requests** (`authadmin.go`'s order). -/
def aaV (k : Nat) : AAV :=
  let p := permOfWire aaPerm
  match k with
  | 0 => ⟨false, none, none, none⟩
  | 1 => ⟨false, some [], none, none⟩
  | 2 => ⟨false, some [rootRole], none, none⟩
  | 3 => ⟨true, some [rootRole], none, none⟩
  | 4 => ⟨true, some [rootRole], none, some []⟩
  | 5 => ⟨true, some [rootRole], none, some [p]⟩
  | 6 => ⟨true, some [rootRole], some [], some [p]⟩
  | 7 => ⟨true, some [rootRole], some [go!"rw"], some [p]⟩
  | 8 => ⟨true, some [rootRole], some [go!"rw"], some []⟩
  | 9 => ⟨true, some [rootRole], some [go!"rw"], some [p]⟩
  | 10 => ⟨true, some [rootRole], some [], some [p]⟩
  | 11 => ⟨true, some [rootRole], some [go!"rw"], some [p]⟩
  | 12 => ⟨true, some [rootRole], some [], none⟩
  | 13 => ⟨true, some [rootRole], some [], some []⟩
  | 14 => ⟨true, some [rootRole], some [], some [p]⟩
  | 15 => ⟨true, some [rootRole], some [go!"rw"], some [p]⟩
  | 16 => ⟨true, some [rootRole], some [go!"rw"], some [p]⟩
  | 17 => ⟨true, some [rootRole], none, some [p]⟩
  | 18 => ⟨false, some [rootRole], none, some [p]⟩
  | _ => ⟨true, some [rootRole], none, some [p]⟩

/-- **The `k`-th administration request** (before the server stamps a header). -/
def aaRq (k : Nat) (rq : apply.IRRModel) : Prop :=
  match k with
  | 0 => ∃ um : apply.UserAddModel, rq = irrUserAdd um ∧ um.name = go!"root" ∧ um.noPassword = false
  | 1 => rq = irrUserGrantRole go!"root" go!"root"
  | 2 => rq = irrAuthEnable
  | 3 => rq = irrRoleAdd go!"rw"
  | 4 => rq = irrRoleGrantPermission go!"rw" (some aaPerm)
  | 5 => ∃ um : apply.UserAddModel, rq = irrUserAdd um ∧ um.name = go!"w" ∧ um.noPassword = false
  | 6 => rq = irrUserGrantRole go!"w" go!"rw"
  | 7 => rq = irrRoleRevokePermission go!"rw" go!"au/" go!"au0"
  | 8 => rq = irrRoleGrantPermission go!"rw" (some aaPerm)
  | 9 => rq = irrUserRevokeRole go!"w" go!"rw"
  | 10 => rq = irrUserGrantRole go!"w" go!"rw"
  | 11 => rq = irrRoleDelete go!"rw"
  | 12 => rq = irrRoleAdd go!"rw"
  | 13 => rq = irrRoleGrantPermission go!"rw" (some aaPerm)
  | 14 => rq = irrUserGrantRole go!"w" go!"rw"
  | 15 => ∃ cm : apply.ChangePasswordModel, rq = irrUserChangePassword cm ∧ cm.name = go!"w" ∧ cm.password = [] ∧
      ∃ hs, cm.hashed = auth.stdB64Enc hs ∧ bcrypt.isHashOf hs go!"w-pw2"
  | 16 => rq = irrUserDelete go!"w"
  | 17 => rq = irrAuthDisable
  | 18 => rq = irrAuthEnable
  | _ => False

theorem srvAuthSt0_fits : aaFits (aaV 0) srvAuthSt0 := by
  exact ⟨by simp [aaSees, aaV, srvAuthSt0, bump, bootState], aaOnly_boot⟩

/-! ### Each kind's step, as `adminStateR` and `adminStepO` give it -/

/-- An outcome's state, a refusal and nothing to do aside. -/
def stepTo (st : AuthState) (o : Outcome) (s : AuthState) : Prop := s = outState st o

theorem bump_ne' (st x : AuthState) (h : x.revision = st.revision) : bump x ≠ st := by
  intro h'
  have := congrArg AuthState.revision h'
  simp [bump, h] at this

/-- **The step of a request whose kind's step is the relation `R`** (`adminStateR`'s and `adminStepO`'s
branch for the kind): a successor of `adminStateR` is the state or an outcome's; an outcome of `adminStepO`
is one of `R`'s. -/
structure KindStep (rq : apply.IRRModel) (R : StepRel) : Prop where
  stR : ∀ hm st s, adminStateR (apply.withHeader rq hm) st s → s = st ∨ ∃ o, R st o ∧ s = outState st o
  stO : ∀ hm st o, adminStepO (apply.withHeader rq hm) st o → R st o

theorem ks_userAdd (um : apply.UserAddModel) :
    KindStep (irrUserAdd um) (stepOf (userAddF um.name um.noPassword)) := by
  have hk : apply.dispatchKind (irrUserAdd um) = .authUserAdd := by
    simp [apply.dispatchKind, irrUserAdd, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      have h' : (¬ um.pwSure ∧ s = st) ∨ authRelState (stepOf (userAddF um.name um.noPassword)) st s := h
      rcases h' with ⟨-, h⟩ | h
      · exact Or.inl h
      · exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨m, hm', ho⟩ := h
    obtain rfl : um = m := Option.some.inj (hm' : some um = some m)
    exact ho

theorem ks_roleAdd (n : GoString) : KindStep (irrRoleAdd n) (stepOf (roleAddF n)) := by
  have hk : apply.dispatchKind (irrRoleAdd n) = .authRoleAdd := by
    simp [apply.dispatchKind, irrRoleAdd, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨m, hm', ho⟩ := h
    obtain rfl : n = m := Option.some.inj (hm' : some n = some m)
    exact ho

theorem ks_ugr (u r : GoString) : KindStep (irrUserGrantRole u r) (userGrantRoleR u r) := by
  have hk : apply.dispatchKind (irrUserGrantRole u r) = .authUserGrantRole := by
    simp [apply.dispatchKind, irrUserGrantRole, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨u', r', hm', ho⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm' : some (u, r) = some (u', r')))
    exact ho

theorem ks_rgp (n : GoString) (w : Option PermW) :
    KindStep (irrRoleGrantPermission n w) (roleGrantPermissionR n w) := by
  have hk : apply.dispatchKind (irrRoleGrantPermission n w) = .authRoleGrantPermission := by
    simp [apply.dispatchKind, irrRoleGrantPermission, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨n', w', hm', ho⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm' : some (n, w) = some (n', w')))
    exact ho

theorem ks_rrp (n k e : GoString) :
    KindStep (irrRoleRevokePermission n k e) (roleRevokePermissionR n k e) := by
  have hk : apply.dispatchKind (irrRoleRevokePermission n k e) = .authRoleRevokePermission := by
    simp [apply.dispatchKind, irrRoleRevokePermission, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨n', k', e', hm', ho⟩ := h
    have h3 := Option.some.inj (hm' : some (n, k, e) = some (n', k', e'))
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact ho

theorem ks_enable : KindStep irrAuthEnable (fun st o => o = authEnableF st.enabled st) := by
  have hk : apply.dispatchKind irrAuthEnable = .authEnable := by
    simp [apply.dispatchKind, irrAuthEnable, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    exact h

theorem ks_disable : KindStep irrAuthDisable (fun st o => o = authDisableF st.enabled st) := by
  have hk : apply.dispatchKind irrAuthDisable = .authDisable := by
    simp [apply.dispatchKind, irrAuthDisable, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    exact h

theorem ks_userDelete (n : GoString) :
    KindStep (irrUserDelete n) (fun st o => o = userDeleteF st.enabled n st) := by
  have hk : apply.dispatchKind (irrUserDelete n) = .authUserDelete := by
    simp [apply.dispatchKind, irrUserDelete, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨m, hm', ho⟩ := h
    obtain rfl : n = m := Option.some.inj (hm' : some n = some m)
    exact ho

theorem ks_urr (n r : GoString) :
    KindStep (irrUserRevokeRole n r) (fun st o => o = userRevokeRoleF st.enabled n r st) := by
  have hk : apply.dispatchKind (irrUserRevokeRole n r) = .authUserRevokeRole := by
    simp [apply.dispatchKind, irrUserRevokeRole, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨n', r', hm', ho⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm' : some (n, r) = some (n', r')))
    exact ho

theorem ks_roleDelete (r : GoString) :
    KindStep (irrRoleDelete r) (fun st o => o = roleDeleteF st.enabled r st) := by
  have hk : apply.dispatchKind (irrRoleDelete r) = .authRoleDelete := by
    simp [apply.dispatchKind, irrRoleDelete, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨m, hm', ho⟩ := h
    obtain rfl : r = m := Option.some.inj (hm' : some r = some m)
    exact ho

theorem ks_changePw (cm : apply.ChangePasswordModel) :
    KindStep (irrUserChangePassword cm)
      (stepOf (userChangePasswordF cm.name (selectPwOk cm.password cm.hashed) (selectPwBytes cm.password cm.hashed))) := by
  have hk : apply.dispatchKind (irrUserChangePassword cm) = .authUserChangePassword := by
    simp [apply.dispatchKind, irrUserChangePassword, apply.irrEmpty]
  refine ⟨fun hm st s h => ?_, fun hm st o h => ?_⟩
  · unfold adminStateR at h
    split at h
    · simp only [dispatchKind_withHeader] at h
      rw [hk] at h
      exact Or.inr h
    · exact Or.inl h
  · unfold adminStepO at h
    simp only [dispatchKind_withHeader] at h
    rw [hk] at h
    obtain ⟨m, hm', ho⟩ := h
    obtain rfl : cm = m := Option.some.inj (hm' : some cm = some m)
    exact ho

/-! ### The workload's steps -/

/-- **A good step from view `v` to view `v'`**: every outcome of `R` at a state of view `v` is a refusal,
or a changed state of view `v'`. -/
def GoodStep (R : StepRel) (v v' : AAV) : Prop :=
  ∀ st o, aaFits v st → R st o → (∃ e, o = .err e) ∨ ∃ x, o = .next x ∧ x ≠ st ∧ aaFits v' x

theorem userAdd_good (n : GoString) (v v' : AAV) (hn : n ≠ [])
    (h : ∀ st, aaFits v st → st.users !! n = none → aaFits v' (bump (addUser st n false))) :
    GoodStep (stepOf (userAddF n false)) v v' := by
  intro st o hf ho
  unfold stepOf at ho
  subst ho
  unfold userAddF
  rw [if_neg hn]
  by_cases hs : (st.users !! n).isSome
  · rw [if_pos hs]; exact Or.inl ⟨_, rfl⟩
  · rw [if_neg hs]
    refine Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st hf (Option.not_isSome_iff_eq_none.1 hs)⟩

theorem roleAdd_good (n : GoString) (v v' : AAV) (hn : n ≠ [])
    (h : ∀ st, aaFits v st → st.roles !! n = none → aaFits v' (bump (putRole st n []))) :
    GoodStep (stepOf (roleAddF n)) v v' := by
  intro st o hf ho
  unfold stepOf at ho
  subst ho
  unfold roleAddF
  rw [if_neg hn]
  by_cases hs : (st.roles !! n).isSome
  · rw [if_pos hs]; exact Or.inl ⟨_, rfl⟩
  · rw [if_neg hs]
    exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st hf (Option.not_isSome_iff_eq_none.1 hs)⟩

theorem ugr_good (u r : GoString) (v v' : AAV) (hroles : ∀ st, aaFits v st → ∀ x, st.users !! u = some x → r ∉ x)
    (h : ∀ st x x', aaFits v st → st.users !! u = some x → x'.Perm (x ++ [r]) →
      aaFits v' (bump (putUser st u x'))) :
    GoodStep (userGrantRoleR u r) v v' := by
  intro st o hf ho
  unfold userGrantRoleR at ho
  split at ho
  · exact Or.inl ⟨_, ho⟩
  · rename_i x hx
    split at ho
    · exact Or.inl ⟨_, ho⟩
    · split at ho
      · exact absurd (by assumption) (hroles st hf x hx)
      · obtain ⟨x', hp, -, rfl⟩ := ho
        exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st x x' hf hx hp⟩

theorem rgp_good (n : GoString) (w : PermW) (v v' : AAV)
    (h : ∀ st ps, aaFits v st → st.roles !! n = some ps → aaFits v' (bump (putRole st n (grantPerms ps w)))) :
    GoodStep (roleGrantPermissionR n (some w)) v v' := by
  intro st o hf ho
  unfold roleGrantPermissionR at ho
  simp only at ho
  split at ho
  · exact Or.inl ⟨_, ho⟩
  · split at ho
    · exact Or.inl ⟨_, ho⟩
    · rename_i ps hps
      subst ho
      exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st ps hf hps⟩

theorem rrp_good (n k e : GoString) (v v' : AAV)
    (h : ∀ st ps, aaFits v st → st.roles !! n = some ps →
      aaFits v' (bump (putRole st n (ps.filter fun p => ¬ permAt k e p)))) :
    GoodStep (roleRevokePermissionR n k e) v v' := by
  intro st o hf ho
  unfold roleRevokePermissionR at ho
  split at ho
  · exact Or.inl ⟨_, ho⟩
  · rename_i ps hps
    split at ho
    · subst ho
      exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st ps hf hps⟩
    · exact Or.inl ⟨_, ho⟩

theorem urr_good (n r : GoString) (v v' : AAV)
    (h : ∀ st x, aaFits v st → st.users !! n = some x →
      aaFits v' (bump (putUser st n (x.filter fun r' => r' ≠ r)))) :
    GoodStep (fun st o => o = userRevokeRoleF st.enabled n r st) v v' := by
  intro st o hf ho
  subst ho
  unfold userRevokeRoleF
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inl ⟨_, rfl⟩
    · rename_i x hx
      split
      · exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st x hf hx⟩
      · exact Or.inl ⟨_, rfl⟩

theorem roleDelete_good (r : GoString) (v v' : AAV)
    (h : ∀ st ps, aaFits v st → st.roles !! r = some ps → aaFits v' (bump (delRole st r))) :
    GoodStep (fun st o => o = roleDeleteF st.enabled r st) v v' := by
  intro st o hf ho
  subst ho
  unfold roleDeleteF
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inl ⟨_, rfl⟩
    · rename_i ps hps
      exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st ps hf hps⟩

theorem userDelete_good (n : GoString) (v v' : AAV)
    (h : ∀ st x, aaFits v st → st.users !! n = some x → aaFits v' (bump (delUser st n))) :
    GoodStep (fun st o => o = userDeleteF st.enabled n st) v v' := by
  intro st o hf ho
  subst ho
  unfold userDeleteF
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inl ⟨_, rfl⟩
    · rename_i x hx
      exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st x hf hx⟩

theorem changePw_good (n : GoString) (ok : Prop) (k : Option (List w8)) (v : AAV) :
    GoodStep (stepOf (userChangePasswordF n ok k)) v v := by
  intro st o hf ho
  unfold stepOf at ho
  subst ho
  unfold userChangePasswordF
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, hf⟩
    · exact Or.inl ⟨_, rfl⟩

theorem enable_good (v v' : AAV) (hen : v.en = false)
    (h : ∀ st, aaFits v st → aaFits v' { st with enabled := true }) :
    GoodStep (fun st o => o = authEnableF st.enabled st) v v' := by
  intro st o hf ho
  subst ho
  have he : st.enabled = false := hf.1.1.trans hen
  unfold authEnableF
  rw [he]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · refine Or.inr ⟨_, rfl, fun h' => ?_, h st hf⟩
      have := congrArg AuthState.enabled h'
      simp [he] at this
    · exact Or.inl ⟨_, rfl⟩

theorem disable_good (v v' : AAV) (hen : v.en = true)
    (h : ∀ st, aaFits v st → aaFits v' (bump { st with enabled := false })) :
    GoodStep (fun st o => o = authDisableF st.enabled st) v v' := by
  intro st o hf ho
  subst ho
  have he : st.enabled = true := hf.1.1.trans hen
  unfold authDisableF
  rw [he]
  simp only [↓reduceIte]
  exact Or.inr ⟨_, rfl, bump_ne' _ _ rfl, h st hf⟩

/-- **The `k`-th request's kind step is good from `aaV k` to `aaV (k+1)`.** -/
theorem aa_good (k : Nat) (rq : apply.IRRModel) (hq : aaRq k rq) :
    ∃ R, KindStep rq R ∧ GoodStep R (aaV k) (aaV (k + 1)) := by
  match k, hq with
  | 0, h =>
    obtain ⟨um, rfl, hn, hnp⟩ := h
    refine ⟨_, ks_userAdd um, ?_⟩
    rw [hn, hnp]
    refine userAdd_good _ _ _ (by decide) ?_
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ -
    refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, addUser, putUser]
  | 1, h =>
    subst h
    refine ⟨_, ks_ugr _ _, ugr_good _ _ _ _ ?_ ?_⟩
    · rintro st ⟨⟨-, -, h3, -, -⟩, -⟩ x hx
      simp [aaV] at h3; rw [h3] at hx; cases hx; simp
    · rintro st x x' ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hx hp
      simp [aaV] at h3; rw [h3] at hx; cases hx
      have : x' = [go!"root"] := List.perm_singleton.1 hp
      subst this
      refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
      clear hd
      simp_all [aaSees, aaV, bump, putUser, rootRole]
  | 2, h =>
    subst h
    refine ⟨_, ks_enable, enable_good _ _ rfl ?_⟩
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩
    refine ⟨?_, aaOnly_same st _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV]
  | 3, h =>
    subst h
    refine ⟨_, ks_roleAdd _, roleAdd_good _ _ _ (by decide) ?_⟩
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ -
    refine ⟨?_, aaOnly_putRole st _ _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putRole]
  | 4, h =>
    subst h
    refine ⟨_, ks_rgp _ _, rgp_good _ _ _ _ ?_⟩
    rintro st ps ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hps
    simp [aaV] at h5; rw [h5] at hps; cases hps
    refine ⟨?_, aaOnly_putRole st _ _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putRole, grantPerms, permInsert]
  | 5, h =>
    obtain ⟨um, rfl, hn, hnp⟩ := h
    refine ⟨_, ks_userAdd um, ?_⟩
    rw [hn, hnp]
    refine userAdd_good _ _ _ (by decide) ?_
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ -
    refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, addUser, putUser]
  | 6, h =>
    subst h
    refine ⟨_, ks_ugr _ _, ugr_good _ _ _ _ ?_ ?_⟩
    · rintro st ⟨⟨-, -, -, h4, -⟩, -⟩ x hx
      simp [aaV] at h4; rw [h4] at hx; cases hx; simp
    · rintro st x x' ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hx hp
      simp [aaV] at h4; rw [h4] at hx; cases hx
      have : x' = [go!"rw"] := List.perm_singleton.1 hp
      subst this
      refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
      clear hd
      simp_all [aaSees, aaV, bump, putUser]
  | 7, h =>
    subst h
    refine ⟨_, ks_rrp _ _ _, rrp_good _ _ _ _ _ ?_⟩
    rintro st ps ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hps
    simp [aaV] at h5; rw [h5] at hps; cases hps
    refine ⟨?_, aaOnly_putRole st _ _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putRole, permAt, aaPerm, permOfWire]
  | 8, h =>
    subst h
    refine ⟨_, ks_rgp _ _, rgp_good _ _ _ _ ?_⟩
    rintro st ps ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hps
    simp [aaV] at h5; rw [h5] at hps; cases hps
    refine ⟨?_, aaOnly_putRole st _ _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putRole, grantPerms, permInsert]
  | 9, h =>
    subst h
    refine ⟨_, ks_urr _ _, urr_good _ _ _ _ ?_⟩
    rintro st x ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hx
    simp [aaV] at h4; rw [h4] at hx; cases hx
    refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putUser]
  | 10, h =>
    subst h
    refine ⟨_, ks_ugr _ _, ugr_good _ _ _ _ ?_ ?_⟩
    · rintro st ⟨⟨-, -, -, h4, -⟩, -⟩ x hx
      simp [aaV] at h4; rw [h4] at hx; cases hx; simp
    · rintro st x x' ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hx hp
      simp [aaV] at h4; rw [h4] at hx; cases hx
      have : x' = [go!"rw"] := List.perm_singleton.1 hp
      subst this
      refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
      clear hd
      simp_all [aaSees, aaV, bump, putUser]
  | 11, h =>
    subst h
    refine ⟨_, ks_roleDelete _, roleDelete_good _ _ _ ?_⟩
    rintro st ps ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ -
    refine ⟨?_, aaOnly_delRole _ _ hd⟩
    clear hd
    simp_all [aaSees, aaV, bump, delRole, rootRole]
  | 12, h =>
    subst h
    refine ⟨_, ks_roleAdd _, roleAdd_good _ _ _ (by decide) ?_⟩
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ -
    refine ⟨?_, aaOnly_putRole st _ _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putRole]
  | 13, h =>
    subst h
    refine ⟨_, ks_rgp _ _, rgp_good _ _ _ _ ?_⟩
    rintro st ps ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hps
    simp [aaV] at h5; rw [h5] at hps; cases hps
    refine ⟨?_, aaOnly_putRole st _ _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump, putRole, grantPerms, permInsert]
  | 14, h =>
    subst h
    refine ⟨_, ks_ugr _ _, ugr_good _ _ _ _ ?_ ?_⟩
    · rintro st ⟨⟨-, -, -, h4, -⟩, -⟩ x hx
      simp [aaV] at h4; rw [h4] at hx; cases hx; simp
    · rintro st x x' ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ hx hp
      simp [aaV] at h4; rw [h4] at hx; cases hx
      have : x' = [go!"rw"] := List.perm_singleton.1 hp
      subst this
      refine ⟨?_, aaOnly_putUser st _ _ _ hd (by decide) rfl rfl⟩
      clear hd
      simp_all [aaSees, aaV, bump, putUser]
  | 15, h =>
    obtain ⟨cm, rfl, -⟩ := h
    exact ⟨_, ks_changePw cm, changePw_good _ _ _ _⟩
  | 16, h =>
    subst h
    refine ⟨_, ks_userDelete _, userDelete_good _ _ _ ?_⟩
    rintro st x ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩ -
    refine ⟨?_, aaOnly_delUser _ _ hd⟩
    clear hd
    simp_all [aaSees, aaV, bump, delUser]
  | 17, h =>
    subst h
    refine ⟨_, ks_disable, disable_good _ _ rfl ?_⟩
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩
    refine ⟨?_, aaOnly_same st _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV, bump]
  | 18, h =>
    subst h
    refine ⟨_, ks_enable, enable_good _ _ rfl ?_⟩
    rintro st ⟨⟨h1, h2, h3, h4, h5⟩, hd⟩
    refine ⟨?_, aaOnly_same st _ hd rfl rfl⟩
    clear hd
    simp_all [aaSees, aaV]

/-- **A recorded step of the `k`-th request** (the state changed) leads to a state of view `aaV (k+1)`. -/
theorem aa_next (k : Nat) (rq : apply.IRRModel) (hq : aaRq k rq) (hm : apply.HeaderModel)
    (st s : AuthState) (hf : aaFits (aaV k) st) (hR : adminStateR (apply.withHeader rq hm) st s)
    (hne : s ≠ st) : aaFits (aaV (k + 1)) s := by
  obtain ⟨R, hk, hg⟩ := aa_good k rq hq
  rcases hk.stR hm st s hR with h | ⟨o, ho, rfl⟩
  · exact absurd h hne
  rcases hg st o hf ho with ⟨e, rfl⟩ | ⟨x, rfl, -, hx⟩
  · exact absurd rfl hne
  · exact hx

/-- **A successful step of the `k`-th request changes the state.** -/
theorem aa_moves (k : Nat) (rq : apply.IRRModel) (hq : aaRq k rq) (hm : apply.HeaderModel)
    (st s : AuthState) (hf : aaFits (aaV k) st) (hok : adminStepOk (apply.withHeader rq hm) st s) :
    s ≠ st := by
  obtain ⟨R, hk, hg⟩ := aa_good k rq hq
  obtain ⟨-, o, hO, hne, rfl⟩ := hok
  rcases hg st o hf (hk.stO hm st o hO) with ⟨e, rfl⟩ | ⟨x, rfl, hx, -⟩
  · exact absurd rfl (hne e)
  · exact hx

/-! ### `w`'s stored password -/

/-- **What the workload knows of `w`'s password after the first `k` requests**: while `w` exists it is a user
with a password, and after the password change its stored bytes are a hash of the new one. -/
def aaPwFits (k : Nat) (st : AuthState) : Prop :=
  (6 ≤ k → k ≤ 16 → st.noPw go!"w" = false) ∧
    (k = 16 → ∃ h, st.pws !! go!"w" = some h ∧ bcrypt.isHashOf h go!"w-pw2")

theorem aaPwFits_early (k : Nat) (st : AuthState) (h : k < 6 ∨ 16 < k) : aaPwFits k st :=
  ⟨fun h1 h2 => by omega, fun h1 => by omega⟩

theorem aaPwFits_keep (k : Nat) (st s : AuthState) (h1 : 6 ≤ k) (h2 : k < 15) (h : aaPwFits k st)
    (hs : s.noPwUsers = st.noPwUsers) : aaPwFits (k + 1) s :=
  ⟨fun _ _ => by unfold AuthState.noPw; rw [hs]; exact h.1 h1 (by omega), fun h1 => by omega⟩

theorem ugr_noPw (u r : GoString) (st : AuthState) (o : Outcome) (h : userGrantRoleR u r st o) :
    (outState st o).noPwUsers = st.noPwUsers := by
  unfold userGrantRoleR at h
  repeat' split at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨x', -, -, rfl⟩ := h; rfl)

theorem rgp_noPw (n : GoString) (w : Option PermW) (st : AuthState) (o : Outcome)
    (h : roleGrantPermissionR n w st o) : (outState st o).noPwUsers = st.noPwUsers := by
  unfold roleGrantPermissionR at h
  repeat' split at h
  all_goals (subst h; rfl)

theorem rrp_noPw (n k e : GoString) (st : AuthState) (o : Outcome)
    (h : roleRevokePermissionR n k e st o) : (outState st o).noPwUsers = st.noPwUsers := by
  unfold roleRevokePermissionR at h
  repeat' split at h
  all_goals (subst h; rfl)

theorem urr_noPw (en : Bool) (n r : GoString) (st : AuthState) :
    (outState st (userRevokeRoleF en n r st)).noPwUsers = st.noPwUsers := by
  unfold userRevokeRoleF
  repeat' split
  all_goals rfl

theorem roleDelete_noPw (en : Bool) (r : GoString) (st : AuthState) :
    (outState st (roleDeleteF en r st)).noPwUsers = st.noPwUsers := by
  unfold roleDeleteF
  repeat' split
  all_goals rfl

theorem roleAdd_noPw (r : GoString) (st : AuthState) :
    (outState st (roleAddF r st)).noPwUsers = st.noPwUsers := by
  unfold roleAddF
  repeat' split
  all_goals rfl

/-- **A recorded step of the `k`-th request keeps what is known of `w`'s password.** -/
theorem aaPw_next (k : Nat) (rq : apply.IRRModel) (hq : aaRq k rq) (hm : apply.HeaderModel)
    (st s : AuthState) (hp : aaPwFits k st) (hR : adminStateR (apply.withHeader rq hm) st s)
    (hne : s ≠ st) : aaPwFits (k + 1) s := by
  by_cases hk : k < 5 ∨ 15 < k
  · exact aaPwFits_early _ _ (by omega)
  have step : ∀ R : StepRel, KindStep rq R → ∃ o, R st o ∧ s = outState st o := fun R hks =>
    (hks.stR hm st s hR).resolve_left hne
  match k, hq, hk with
  | 0, _, h => omega
  | 1, _, h => omega
  | 2, _, h => omega
  | 3, _, h => omega
  | 4, _, h => omega
  | 5, h, _ =>
    obtain ⟨um, rfl, hn, hnp⟩ := h
    obtain ⟨o, ho, rfl⟩ := step _ (ks_userAdd um)
    refine ⟨fun _ _ => ?_, fun h => by omega⟩
    unfold stepOf at ho
    subst ho
    rw [hn, hnp] at hne ⊢
    unfold userAddF at hne ⊢
    rw [if_neg (by decide)] at hne ⊢
    split at hne
    · exact absurd rfl hne
    · rename_i hs
      rw [if_neg hs]
      show ((setNoPw st.noPwUsers go!"w" false) !! go!"w").isSome = false
      rw [setNoPw_lookup, if_pos rfl]
  | 6, h, _ =>
    subst h; obtain ⟨o, ho, rfl⟩ := step _ (ks_ugr _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (ugr_noPw _ _ _ _ ho)
  | 7, h, _ =>
    subst h; obtain ⟨o, ho, rfl⟩ := step _ (ks_rrp _ _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (rrp_noPw _ _ _ _ _ ho)
  | 8, h, _ =>
    subst h; obtain ⟨o, ho, rfl⟩ := step _ (ks_rgp _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (rgp_noPw _ _ _ _ ho)
  | 9, h, _ =>
    subst h; obtain ⟨o, rfl, rfl⟩ := step _ (ks_urr _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (urr_noPw _ _ _ _)
  | 10, h, _ =>
    subst h; obtain ⟨o, ho, rfl⟩ := step _ (ks_ugr _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (ugr_noPw _ _ _ _ ho)
  | 11, h, _ =>
    subst h; obtain ⟨o, rfl, rfl⟩ := step _ (ks_roleDelete _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (roleDelete_noPw _ _ _)
  | 12, h, _ =>
    subst h; obtain ⟨o, rfl, rfl⟩ := step _ (ks_roleAdd _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (roleAdd_noPw _ _)
  | 13, h, _ =>
    subst h; obtain ⟨o, ho, rfl⟩ := step _ (ks_rgp _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (rgp_noPw _ _ _ _ ho)
  | 14, h, _ =>
    subst h; obtain ⟨o, ho, rfl⟩ := step _ (ks_ugr _ _)
    exact aaPwFits_keep _ _ _ (by omega) (by omega) hp (ugr_noPw _ _ _ _ ho)
  | 15, h, _ =>
    obtain ⟨cm, rfl, hn, hpw, hs, hhs, hh⟩ := h
    obtain ⟨o, ho, rfl⟩ := step _ (ks_changePw cm)
    have h0 : st.noPw go!"w" = false := hp.1 (by omega) (by omega)
    unfold stepOf at ho
    subst ho
    rw [hn, hpw, hhs, selectPwBytes_enc] at hne ⊢
    unfold userChangePasswordF at hne ⊢
    split at hne
    · exact absurd rfl hne
    · split at hne
      · rename_i hok
        simp only [if_pos hok, h0, Bool.false_eq_true, if_false]
        refine ⟨fun _ _ => h0, fun _ => ⟨hs, ?_, hh⟩⟩
        show (setPw st.pws go!"w" (some hs)) !! go!"w" = some hs
        rw [setPw_lookup, if_pos rfl]
      · exact absurd rfl hne
  | (n + 16), _, h => omega

/-! ### The refusals -/

/-- **The principal `P` is refused at `st`**: auth enabled, no user with the empty name, and `P` anonymous
or `w`, who, if it exists, has no root role and no permission. -/
def aaShut (P : Option GoString) (st : AuthState) : Prop :=
  st.enabled = true ∧ st.users !! ([] : GoString) = none ∧
    (P = none ∨ (P = some go!"w" ∧ ∀ u, st.users !! go!"w" = some u → ¬ isRoot u ∧ userPerms st u = []))

theorem coversX_nil (st : AuthState) (u : User) (op : PermType) (k e : GoString)
    (h : userPerms st u = []) : coversX st u op k e = false := by
  unfold coversX
  rw [h]
  split
  · simp [ivlsOf]
  · simp [treeOf, ivlsOf, adt.containsT, adt.RbT.visitL]

/-- A user that `aaShut P` refuses is not granted anything. -/
theorem aaShut_user (P : Option GoString) (st : AuthState) (user : GoString) (hs : aaShut P st)
    (hu : etcd_dist.authd.userOk P user) (op : PermType) (k e : GoString) :
    ∀ u, st.users !! user = some u → ¬ (isRoot u ∨ coversX st u op k e = true) := by
  obtain ⟨-, he, hP⟩ := hs
  intro u hu' hg
  rcases hu with h | h
  · rw [show user = [] from h] at hu'; rw [he] at hu'; cases hu'
  rcases hP with rfl | ⟨rfl, hw⟩
  · cases h
  · obtain rfl : go!"w" = user := Option.some.inj h
    obtain ⟨hr, hp⟩ := hw u hu'
    rcases hg with hg | hg
    · exact hr hg
    · rw [coversX_nil st u op k e hp] at hg; cases hg

/-- **A refused principal's put is not granted** (`kvGranted`, at any header it may be bound to). -/
theorem aaShut_put (P : Option GoString) (st : AuthState) (hm : apply.HeaderModel) (o : OpFull)
    (hs : aaShut P st) (hu : etcd_dist.authd.userOk P hm.username) :
    ¬ kvGranted st (apply.withHeader (irrPut o) hm) := by
  intro h
  have hx : ((o.key, [], .write) : apply.Perm3) ∈ reqPerms (apply.withHeader (irrPut o) hm) := by
    unfold reqPerms
    rw [dispatchKind_withHeader, irrPut_kind]
    simp [apply.putPerms, apply.withHeader, irrPut]
  rcases h _ hx with hen | ⟨-, -, u, hu', hg⟩
  · rw [hs.1] at hen; cases hen
  · rw [principalOf_withHeader] at hu'
    exact aaShut_user P st hm.username hs hu _ _ _ u hu' hg

/-- **A refused principal's read is not permitted** (`auth.permitted`, at any user it may be bound to). -/
theorem aaShut_read (P : Option GoString) (st : AuthState) (user : GoString) (rv : Nat)
    (k e : GoString) (op : PermType) (hs : aaShut P st) (hu : etcd_dist.authd.userOk P user) :
    ¬ permitted st ⟨user, rv⟩ k e op := by
  rintro (hen | ⟨-, u, hu', hg⟩)
  · rw [hs.1] at hen; cases hen
  · exact aaShut_user P st user hs hu op k e u hu' hg

theorem aaShut_of_fits_w (k : Nat) (st : AuthState) (hf : aaFits (aaV k) st)
    (hk : k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 17) : aaShut (some go!"w") st := by
  obtain ⟨⟨h1, h2, -, h4, h5⟩, -⟩ := hf
  rcases hk with rfl | rfl | rfl | rfl <;> simp [aaV] at h1 h4 h5 <;>
    refine ⟨h1, h2, Or.inr ⟨rfl, fun u hu => ?_⟩⟩ <;> rw [h4] at hu <;> cases hu <;>
    simp [isRoot, rootRole, userPerms, h5]

theorem aaShut_of_fits_anon (st : AuthState) (hf : aaFits (aaV 19) st) : aaShut none st := by
  obtain ⟨⟨h1, h2, -, -, -⟩, -⟩ := hf
  exact ⟨h1, h2, Or.inl rfl⟩

/-! ### The permitted requests -/

/-- **The permissions the probes' requests need** (`aaUse`, `aaRevoked`): the write of a key under `au/`, and the read
of `[au/, au0)`. -/
def aaProbe (p : apply.Perm3) : Prop :=
  (∃ key : GoString, p = (go!"au/" ++ key, [], .write)) ∨ p = (go!"au/", go!"au0", .read)

/-- **The principal `P` is permitted the probes at `st`**: auth is off, or `P` names a user (not `anon`, the client with
no credentials) that `st` has and whose roles cover every probe. The dual of `aaShut`. -/
def aaOpen (anon : Bool) (P : Option GoString) (st : AuthState) : Prop :=
  st.enabled = false ∨ (anon = false ∧ ∃ (user : GoString) (u : User), P = some user ∧
    st.users !! user = some u ∧ ∀ p, aaProbe p → coversX st u p.2.2 p.1 p.2.1 = true)

/-- A key under `au/` is in `[au/, au0)`. -/
theorem aa_inIvl (key : GoString) : adt.inIvl (go!"au/", go!"au0") (go!"au/" ++ key) := by
  unfold adt.inIvl adt.affLt
  constructor
  · rintro ⟨-, h | h⟩
    · cases h
    · by_cases hk : key = []
      · subst hk
        rw [List.append_nil] at h
        exact go.goStringLt_irrefl _ h
      · exact go.goStringLt_asymm h (go.goStringLt_append _ _ hk)
  · refine ⟨by simp, Or.inr ?_⟩
    exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))

/-- The intervals of the workload's one permission, for either operation. -/
theorem aa_ivlsOf (op : PermType) (h : op = .read ∨ op = .write) :
    ivlsOf op [permOfWire aaPerm] = [(go!"au/", go!"au0")] := by
  rcases h with rfl | rfl <;> decide

/-- **`READWRITE` on `[au/, au0)` covers the probes.** -/
theorem aa_covers (st : AuthState) (u : User) (h : userPerms st u = [permOfWire aaPerm]) (p : apply.Perm3)
    (hp : aaProbe p) : coversX st u p.2.2 p.1 p.2.1 = true := by
  rcases hp with ⟨key, rfl⟩ | rfl
  · refine (coversX_point st u .write _).2 ?_
    rw [h, aa_ivlsOf _ (Or.inr rfl)]
    exact ⟨_, List.mem_singleton_self _, aa_inIvl key⟩
  · refine (coversX_range st u .read _ _ (by decide) (by decide) (Or.inr (by decide))).2 ?_
    intro x hx
    rw [h, aa_ivlsOf _ (Or.inl rfl)]
    exact ⟨_, List.mem_singleton_self _, hx⟩

theorem aaOpen_of_fits_w (k : Nat) (st : AuthState) (hf : aaFits (aaV k) st)
    (hk : k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 15 ∨ k = 16) : aaOpen false (some go!"w") st := by
  obtain ⟨⟨-, -, -, h4, h5⟩, -⟩ := hf
  refine Or.inr ⟨rfl, go!"w", [go!"rw"], rfl, ?_, aa_covers st _ ?_⟩
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact h4
  · have h5' : st.roles !! go!"rw" = some [permOfWire aaPerm] := by
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact h5
    simp [userPerms, h5']

theorem aaOpen_of_fits_anon (P : Option GoString) (st : AuthState) (hf : aaFits (aaV 18) st) : aaOpen true P st :=
  Or.inl hf.1.1

end pure

end etcd_dist_client
end EtcdGrove
end Perennial
