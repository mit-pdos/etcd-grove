/-
**The authAdmin workload's auth queries: their answers** (#102 item 5, 2026-12-22; pure): at a state of view `v`
(`aaFits`), what an answer (`auth.authQueryAns`) to `UserList`, `RoleList`, `UserGet w`, `RoleGet rw` or `AuthStatus`
is, stated as a check of what the administration requests made (`AASt`: the user `w`, its role `rw`, the role's
permission, the flag); and that a principal without the role `root` is told nothing by four of them (`aaNotAdmin_refused`).
The auth revision is not compared. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminModel
public import Proof.go_etcd_io.etcd.server.v3.auth.AuthQuery

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open auth go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **What the requests so far made**: whether the user `w` exists and has the role `rw`, whether the role `rw`
exists and has its permission, and whether auth is on. -/
structure AASt where
  user : Bool
  held : Bool
  role : Bool
  perm : Bool
  on : Bool

/-- The view a check's expected state is of (`root` has the role `root` from the set-up on). -/
def AASt.view (s : AASt) : AAV where
  en := s.on
  root := some [rootRole]
  w := if s.user then some (if s.held then [go!"rw"] else []) else none
  rw := if s.role then some (if s.perm then [permOfWire aaPerm] else []) else none

theorem aaV_7 : aaV 7 = AASt.view ⟨true, true, true, true, true⟩ := rfl
theorem aaV_8 : aaV 8 = AASt.view ⟨true, true, true, false, true⟩ := rfl
theorem aaV_10 : aaV 10 = AASt.view ⟨true, false, true, true, true⟩ := rfl
theorem aaV_12 : aaV 12 = AASt.view ⟨true, false, false, false, true⟩ := rfl
theorem aaV_16 : aaV 16 = AASt.view ⟨true, true, true, true, true⟩ := rfl
theorem aaV_17 : aaV 17 = AASt.view ⟨false, false, true, true, true⟩ := rfl
theorem aaV_18 : aaV 18 = AASt.view ⟨false, false, true, true, false⟩ := rfl
theorem aaV_19 : aaV 19 = AASt.view ⟨false, false, true, true, true⟩ := rfl

theorem nodup_one (l : List GoString) (a : GoString) (hn : l.Nodup) (h : ∀ n, n ∈ l ↔ n = a) : l = [a] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hn (by simp)).2 fun n => by simp [h])

theorem nodup_two (l : List GoString) (a b : GoString) (hab : a ≠ b) (hn : l.Nodup)
    (h : ∀ n, n ∈ l ↔ n = a ∨ n = b) : l = [a, b] ∨ l = [b, a] := by
  have hp : l.Perm [a, b] := (List.perm_ext_iff_of_nodup hn (by simp [hab])).2 fun n => by simp [h]
  match l, hp.length_eq, hp, hn, h with
  | [x, y], _, _, hn, h =>
    have hxy : x ≠ y := by simpa using hn
    have hx := (h x).1 (by simp)
    have hy := (h y).1 (by simp)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxy

/-- **`UserList`**: `root`, and `w` if it exists, each once, in some order. -/
theorem aaAns_userList (s : AASt) (st : AuthState) (user : GoString) (names : List GoString)
    (hf : aaFits s.view st) (h : authQueryAns st user .userList names) :
    if s.user then names = [go!"root", go!"w"] ∨ names = [go!"w", go!"root"] else names = [go!"root"] := by
  obtain ⟨⟨-, -, h3, h4, -⟩, ho, -⟩ := hf
  obtain ⟨-, hn, hm⟩ := h
  have hr : (st.users !! go!"root").isSome := by rw [h3]; rfl
  split
  · rename_i hu
    refine nodup_two _ _ _ (by decide) hn fun n => (hm n).trans ⟨ho n, ?_⟩
    rintro (rfl | rfl)
    · exact hr
    · rw [h4]; simp [AASt.view, hu]
  · rename_i hu
    refine nodup_one _ _ hn fun n => (hm n).trans ⟨fun hs => ?_, fun he => he ▸ hr⟩
    rcases ho n hs with rfl | rfl
    · rfl
    · rw [h4] at hs; simp [AASt.view, hu] at hs

/-- **`RoleList`**: `rw` if it exists, and no other. -/
theorem aaAns_roleList (s : AASt) (st : AuthState) (user : GoString) (names : List GoString)
    (hf : aaFits s.view st) (h : authQueryAns st user .roleList names) :
    names = if s.role then [go!"rw"] else [] := by
  obtain ⟨⟨-, -, -, -, h5⟩, -, ho⟩ := hf
  obtain ⟨-, hn, hm, hall⟩ := h
  have hin : ∀ n ∈ names, n = go!"rw" := fun n h => ho n (hm n h).1
  split
  · rename_i hr
    refine nodup_one _ _ hn fun n => ⟨hin n, ?_⟩
    rintro rfl
    refine hall ?_ _ ?_ ⟨by decide, by decide⟩
    · have := (List.subperm_of_subset hn (l₂ := [go!"rw"]) (fun n h => by simp [hin n h])).length_le
      simp only [List.length_cons, List.length_nil] at this
      omega
    · change (st.roles !! go!"rw").isSome; rw [h5]; simp [AASt.view, hr]
  · rename_i hr
    refine List.eq_nil_iff_forall_not_mem.2 fun n h => ?_
    have h' : (st.roles !! n).isSome := (hm n h).1
    rw [hin n h, h5] at h'; simp [AASt.view, hr] at h'

/-- **`UserGet w`** has an answer only if `w` exists: `rw` if it has it, else no role. -/
theorem aaAns_userGet (s : AASt) (st : AuthState) (user : GoString) (roles : List GoString)
    (hf : aaFits s.view st) (h : authQueryAns st user (.userGet go!"w") roles) :
    s.user = true ∧ roles = if s.held then [go!"rw"] else [] := by
  obtain ⟨⟨-, -, -, h4, -⟩, -⟩ := hf
  have h' : st.users !! go!"w" = some roles := h.2
  rw [h4] at h'
  cases hu : s.user <;> simp [AASt.view, hu] at h'
  exact ⟨rfl, h'.symm⟩

theorem permOfWire_inj (p q : PermW) (h : permOfWire p = permOfWire q) : p = q := by
  cases p; cases q; simp only [permOfWire, Perm.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- **`RoleGet rw`** has an answer only if `rw` exists: the one permission `READWRITE` on `[au/, au0)` if granted
(`aaPerm`), else none. -/
theorem aaAns_roleGet (s : AASt) (st : AuthState) (user : GoString) (ps : List PermW)
    (hf : aaFits s.view st) (h : authQueryAns st user (.roleGet go!"rw") ps) :
    s.role = true ∧ ps = if s.perm then [aaPerm] else [] := by
  obtain ⟨⟨-, -, -, -, h5⟩, -⟩ := hf
  obtain ⟨-, r, hr, hp⟩ := h
  rw [ite_eq_right (by decide : (go!"rw" : GoString) ≠ rootRole)] at hp
  subst hp
  rw [h5] at hr
  cases hu : s.role <;> simp only [AASt.view, hu, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq,
    Option.some.injEq] at hr
  refine ⟨rfl, ?_⟩
  split at hr <;> rename_i hq
  · rw [ite_eq_left hq]
    have hr' : ps.map permOfWire = [aaPerm].map permOfWire := hr.symm
    exact List.map_inj_right (fun p q => permOfWire_inj p q) |>.1 hr'
  · rw [ite_eq_right hq]; exact List.map_eq_nil_iff.1 hr.symm

/-- **`AuthStatus`**'s flag. -/
theorem aaAns_authStatus (s : AASt) (st : AuthState) (user : GoString) (a : Bool × w64)
    (hf : aaFits s.view st) (h : authQueryAns st user .authStatus a) : a.1 = s.on :=
  h.2.1.trans hf.1.1

/-- **A principal that is no administrator is told nothing** (`aaNotAdmin`): `w` after `UserRevokeRole` (request 10), and
a client with no credentials after the last `AuthEnable` (19), whatever header user the call was bound to. -/
theorem aaNotAdmin_refused (k : Nat) (P : Option GoString) (st : AuthState) (user : GoString)
    (hk : (k = 10 ∧ P = some go!"w") ∨ (k = 19 ∧ P = none)) (hf : aaFits (aaV k) st)
    (hu : etcd_dist.authd.userOk P user) :
    (∀ a, ¬ authQueryAns st user .userList a) ∧ (∀ a, ¬ authQueryAns st user .roleList a) ∧
      (∀ a, ¬ authQueryAns st user (.userGet go!"root") a) ∧ (∀ a, ¬ authQueryAns st user (.roleGet go!"rw") a) := by
  obtain ⟨⟨h1, h2, -, h4, -⟩, -⟩ := hf
  have key : st.enabled = true ∧ (∀ u, st.users !! user = some u → u = []) ∧ user ≠ go!"root" := by
    have hen : st.enabled = true := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact h1
    rcases hu with hu | hu
    · have hu : user = [] := hu
      subst hu
      exact ⟨hen, fun u h => (by rw [h2] at h; cases h), by decide⟩
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : go!"w" = user := Option.some.inj hu
        exact ⟨hen, fun u h => (Option.some.inj (h4.symm.trans h)).symm, by decide⟩
      · cases hu
  obtain ⟨hen, hn, hne⟩ := key
  have hr : ∀ u, st.users !! user = some u → ¬ isRoot u := fun u h => by rw [hn u h]; simp [isRoot]
  have hl := authQueryMay_lists_refused st user hen hr
  exact ⟨fun _ h => hl.1 h.1, fun _ h => hl.2 h.1,
    fun _ h => authQueryMay_userGet_refused st user _ hen hr hne h.1,
    fun _ h => authQueryMay_roleGet_refused st user _ hen hr (fun u hu => by rw [hn u hu]; simp) h.1⟩

end pure

end etcd_dist_client
end EtcdGrove
end Perennial
