/-
**The size of the auth store's records** (#91, landing B2, 2026-12-23): `proto.Marshal` of a user or a role takes
the encoding's length below `2 ^ 48` (`proto.MarshalUser.spec`, `proto.MarshalRole.spec`). A stored record is within
bbolt's entry bound (`userOut`, `roleOut`: what the reads give); a request adds at most fields of `reqFieldMax` bytes
(`userAddReqIs`, `userChangePasswordReqIs`, `roleGrantPermissionReqIs`), so what a step puts back is far below.
Pure: the store's proofs use `userEncode_lt`, `roleEncode_lt` and the bounds of a stored record's fields.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets
public import Proof.go_etcd_io.raft.v3.PbEntryDecSize
public import Proof.encoding.base64.Base

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace auth

open EtcdPb

theorem lenSize_le_two (bs : List w8) : EtcdPb.lenSize bs ≤ 2 + 2 * bs.length := by
  unfold EtcdPb.lenSize
  have := varintSize_le_succ_rep bs.length
  split <;> omega

theorem le_lenSize (bs : List w8) : bs.length ≤ EtcdPb.lenSize bs := by
  unfold EtcdPb.lenSize
  split
  · rename_i h; subst h; simp
  · omega

theorem sum_perm {l l' : List Nat} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => omega

/-! ## A decoded password hash -/

theorem b64Dec_len (α : List w8) : ∀ (l out : List w8), EtcdGrove.base64.b64Dec α true l = some out →
    out.length ≤ l.length
  | [], out, h => by simp only [EtcdGrove.base64.b64Dec] at h; cases h; simp
  | [_], out, h => by simp [EtcdGrove.base64.b64Dec] at h
  | [_, _], out, h => by simp [EtcdGrove.base64.b64Dec] at h
  | [_, _, _], out, h => by simp [EtcdGrove.base64.b64Dec] at h
  | a :: b :: c :: d :: rest, out, h => by
    rw [EtcdGrove.base64.b64Dec] at h
    split at h
    · cases hr : EtcdGrove.base64.b64Dec α true rest with
      | none => rw [hr] at h; simp at h
      | some r =>
        rw [hr] at h
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
        subst h
        have := b64Dec_len α rest r hr
        simp only [EtcdGrove.base64.grpBytes, List.length_append, List.length_cons, List.length_nil]
        omega
    · split at h
      · cases h; simp only [List.length_take, List.length_cons]; omega
      · split at h
        · cases h; simp only [List.length_take, List.length_cons]; omega
        · cases h

/-- What `StdEncoding.DecodeString` returns without an error is no longer than its text. -/
theorem stdDec_ok_le (s : GoString) (bs : List w8) (h : (_root_.Perennial.encoding.base64.stdDec s).isSome)
    (hb : ∀ out, _root_.Perennial.encoding.base64.stdDec s = some out → bs = out) : bs.length ≤ 60 + s.length := by
  obtain ⟨out, ho⟩ := Option.isSome_iff_exists.1 h
  rw [hb out ho]
  have h1 := b64Dec_len _ _ _ ho
  have h2 : (_root_.Perennial.encoding.base64.dropNL s).length ≤ s.length := List.length_filter_le _ _
  omega

/-! ## Users -/

/-- **A user record of bounded fields is encoded below `2 ^ 48` bytes.** -/
theorem userEncode_lt (x : UserRec) (hn : x.name.length ≤ 2 ^ 33) (hp : x.password.length ≤ 2 ^ 33)
    (hr : bytesRepSize x.roles ≤ 2 ^ 34) (ho : ∀ u, x.optsUF = some u → u.length ≤ 2 ^ 33) :
    (userEncode x).length < 2 ^ 48 := by
  rw [userEncode_length]
  unfold authUserSize userC
  simp only [List.length_nil]
  have h1 := lenSize_le_two x.name
  have h2 := lenSize_le_two x.password
  have h3 : EtcdPb.optLenSize ((x.optsUF.map fun u => (⟨x.noPassword, u⟩ : UserAddOptsC)).map userAddOptsSize) ≤
      2 ^ 35 := by
    cases h : x.optsUF with
    | none => simp [EtcdPb.optLenSize]
    | some u =>
      have hu := ho u h
      simp only [Option.map_some, EtcdPb.optLenSize]
      have h4 : userAddOptsSize ⟨x.noPassword, u⟩ ≤ 2 + u.length := by
        unfold userAddOptsSize; simp only; split <;> omega
      have h5 := varintSize_le_succ_rep (userAddOptsSize ⟨x.noPassword, u⟩)
      omega
  omega

/-- A record's fields are no longer than its encoding. -/
theorem userEncode_fields (x : UserRec) : x.name.length ≤ (userEncode x).length ∧
    x.password.length ≤ (userEncode x).length ∧ bytesRepSize x.roles ≤ (userEncode x).length ∧
    ∀ u, x.optsUF = some u → u.length ≤ (userEncode x).length := by
  rw [userEncode_length]
  unfold authUserSize userC
  simp only [List.length_nil]
  have h1 := le_lenSize x.name
  have h2 := le_lenSize x.password
  refine ⟨by omega, by omega, by omega, fun u hu => ?_⟩
  rw [hu]
  simp only [Option.map_some, EtcdPb.optLenSize]
  have : u.length ≤ userAddOptsSize ⟨x.noPassword, u⟩ := by unfold userAddOptsSize; simp only; omega
  omega

/-- A role list with fewer roles is encoded in fewer bytes. -/
theorem bytesRepSize_filter (l : List (List w8)) (p : List w8 → Bool) :
    bytesRepSize (l.filter p) ≤ bytesRepSize l := by
  unfold bytesRepSize
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] at ih ⊢ <;> omega

theorem bytesRepSize_perm {l l' : List (List w8)} (h : l.Perm l') : bytesRepSize l = bytesRepSize l' :=
  sum_perm (h.map bytesRecSize)

/-- **A stored user with a new password**: below `2 ^ 48` bytes. -/
theorem userEncode_lt_pw (ur x : UserRec) (h : (userEncode ur).length ≤ bbolt.bboltEntryMax)
    (hn : x.name.length ≤ 2 ^ 33) (hp : x.password.length ≤ 2 ^ 33) (hr : x.roles = ur.roles)
    (ho : x.optsUF = ur.optsUF) : (userEncode x).length < 2 ^ 48 := by
  unfold bbolt.bboltEntryMax at h
  obtain ⟨-, -, h3, h4⟩ := userEncode_fields ur
  refine userEncode_lt x hn hp (by rw [hr]; omega) (fun u hu => ?_)
  have := h4 u (by rw [← ho]; exact hu)
  omega

/-- **A stored user with other roles**, encoded in at most `2 ^ 34` bytes: below `2 ^ 48` bytes. -/
theorem userEncode_lt_roles (ur : UserRec) (rs : List GoString) (h : (userEncode ur).length ≤ bbolt.bboltEntryMax)
    (hr : bytesRepSize rs ≤ 2 ^ 34) : (userEncode { ur with roles := rs }).length < 2 ^ 48 := by
  unfold bbolt.bboltEntryMax at h
  obtain ⟨h1, h2, -, h4⟩ := userEncode_fields ur
  exact userEncode_lt _ (by show ur.name.length ≤ _; omega) (by show ur.password.length ≤ _; omega) hr
    (fun u hu => by have := h4 u hu; omega)

/-- A stored user with some of its roles. -/
theorem userEncode_lt_filter (ur : UserRec) (p : GoString → Bool)
    (h : (userEncode ur).length ≤ bbolt.bboltEntryMax) :
    (userEncode { ur with roles := ur.roles.filter p }).length < 2 ^ 48 := by
  refine userEncode_lt_roles ur _ h ?_
  have h1 := bytesRepSize_filter ur.roles p
  have h2 := (userEncode_fields ur).2.2.1
  unfold bbolt.bboltEntryMax at h
  omega

/-- A stored user with one more role, of a name below `2 ^ 32` bytes. -/
theorem userEncode_lt_grant (ur : UserRec) (r : GoString) (rs : List GoString)
    (h : (userEncode ur).length ≤ bbolt.bboltEntryMax) (hr : r.length ≤ 2 ^ 32)
    (hp : rs.Perm (ur.roles ++ [r])) : (userEncode { ur with roles := rs }).length < 2 ^ 48 := by
  refine userEncode_lt_roles ur _ h ?_
  rw [bytesRepSize_perm hp, bytesRepSize_append]
  have h1 := bytesRecSize_le r
  have h2 := (userEncode_fields ur).2.2.1
  unfold bbolt.bboltEntryMax at h
  omega

/-! ## Roles -/

/-- A stored permission's bytes in its role's encoding, with their tag and length. -/
def permWSize (w : PermW) : Nat := permRecSize ⟨w.ty, w.key, w.rangeEnd, []⟩

theorem permWSize_le [GooseExts] (w : PermW) : permWSize w ≤ 40 + 4 * w.key.length + 4 * w.rangeEnd.length := by
  unfold permWSize permRecSize
  have h1 := varintSize_le_succ_rep (permSize ⟨w.ty, w.key, w.rangeEnd, []⟩)
  have h2 : permSize ⟨w.ty, w.key, w.rangeEnd, []⟩ ≤ 15 + 2 * w.key.length + 2 * w.rangeEnd.length := by
    unfold permSize varSize
    have h3 := lenSize_le_two w.key
    have h4 := lenSize_le_two w.rangeEnd
    have h5 := varintSize_lt_two_pow_64 (uint.nat (W64 (sint.Z w.ty))) (by
      have h := (W64 (sint.Z w.ty)).isLt
      simpa [uint.nat, uint.Z] using h)
    simp only [List.length_nil]
    split <;> omega
  omega

theorem roleEncode_size (x : RoleRec) :
    (roleEncode x).length = EtcdPb.lenSize x.name + (x.perms.map permWSize).sum := by
  rw [roleEncode_length]
  unfold authRoleSize roleC permRepSize
  simp only [List.map_map, List.length_nil, Nat.add_zero]
  rfl

/-- A record's name is no longer than its encoding. -/
theorem roleEncode_name (x : RoleRec) : x.name.length ≤ (roleEncode x).length := by
  rw [roleEncode_size]; have := le_lenSize x.name; omega

/-- A role without permissions. -/
theorem roleEncode_lt_nil (name : GoString) (h : name.length ≤ 2 ^ 33) :
    (roleEncode ⟨name, []⟩).length < 2 ^ 48 := by
  rw [roleEncode_size]; have := lenSize_le_two name
  simp only [List.map_nil, List.sum_nil]; omega

theorem permWSize_filter (l : List PermW) (p : PermW → Bool) :
    ((l.filter p).map permWSize).sum ≤ (l.map permWSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] at ih ⊢ <;> omega

/-- **A stored role with some of its permissions.** -/
theorem roleEncode_lt_filter (rr : RoleRec) (p : PermW → Bool)
    (h : (roleEncode rr).length ≤ bbolt.bboltEntryMax) :
    (roleEncode { rr with perms := rr.perms.filter p }).length < 2 ^ 48 := by
  rw [roleEncode_size] at h ⊢
  unfold bbolt.bboltEntryMax at h
  have := permWSize_filter rr.perms p
  show EtcdPb.lenSize rr.name + ((rr.perms.filter p).map permWSize).sum < _
  omega

/-- **A stored role with some of its permissions and one more**, its key and range end at most `2 ^ 32` bytes. -/
theorem roleEncode_lt_grant [GooseExts] (rr : RoleRec) (p : PermW → Bool) (w : PermW) (ps : List PermW)
    (h : (roleEncode rr).length ≤ bbolt.bboltEntryMax) (hk : w.key.length ≤ 2 ^ 32)
    (he : w.rangeEnd.length ≤ 2 ^ 32) (hp : (rr.perms.filter p ++ [w]).Perm ps) :
    (roleEncode { rr with perms := ps }).length < 2 ^ 48 := by
  rw [roleEncode_size] at h ⊢
  unfold bbolt.bboltEntryMax at h
  have h1 := permWSize_filter rr.perms p
  have h2 := permWSize_le w
  have h3 := sum_perm (hp.map permWSize)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3
  show EtcdPb.lenSize rr.name + (ps.map permWSize).sum < _
  omega

end auth
end EtcdGrove
end Perennial
