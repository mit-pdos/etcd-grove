/- The leasing workload's keys (`examples/etcd/dist/client/leasing.go`, #102 item 14): `"ld/" + l + "/" + r`, one for each
loop `l` and round `r`, all different, none under the leasing prefix `"le/"`; and what is held for each of them, dealt out
to the loops and rounds. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingWorkOwner
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.Defs
public import Proof.strconv.FormatIntDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client leasing

/-- A non-negative int's decimal digits. -/
def ldNum (n : Nat) : GoString := internal.strconv.fmtInt (W64 (n : Int)) (W64 10)

theorem ldNum_uint {n : Nat} (h : n < 2 ^ 63) : ldNum n = internal.strconv.fmtUint (W64 (n : Int)) (W64 10) := by
  unfold ldNum internal.strconv.fmtInt
  rw [if_neg (by word)]

theorem ldNum_noSlash {n : Nat} (h : n < 2 ^ 63) : ∀ b ∈ ldNum n, b ≠ W8 47 := by
  intro b hb he
  rw [ldNum_uint h] at hb
  have := github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.fmtUint10_digits _ b hb
  subst he
  unfold github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.isDigit at this
  revert this; decide

theorem ldNum_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : ldNum a = ldNum b) : a = b := by
  rw [ldNum_uint ha, ldNum_uint hb] at h
  have := github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.fmtUint10_inj h
  have h1 : uint.Z (W64 (a : Int)) = uint.Z (W64 (b : Int)) := by rw [this]
  word

/-- The key of the loop `l`'s round `r`. -/
def ldKey (l r : Nat) : GoString := go!"ld/" ++ ldNum l ++ go!"/" ++ ldNum r

/-- Two strings split at their first `/`. -/
theorem split_slash {a b a' b' : GoString} (ha : ∀ x ∈ a, x ≠ W8 47) (ha' : ∀ x ∈ a', x ≠ W8 47)
    (h : a ++ W8 47 :: b = a' ++ W8 47 :: b') : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa using h
    | cons c a' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (ha' c (by simp))
  | cons c a ih =>
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (ha c (by simp))
    | cons c' a' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih (fun x hx => ha x (by simp [hx])) (fun x hx => ha' x (by simp [hx])) h.2
      exact ⟨by rw [h.1, h1], h2⟩

theorem ldKey_inj {l r l' r' : Nat} (hl : l < 2 ^ 63) (hr : r < 2 ^ 63) (hl' : l' < 2 ^ 63) (hr' : r' < 2 ^ 63)
    (h : ldKey l r = ldKey l' r') : l = l' ∧ r = r' := by
  unfold ldKey at h
  simp only [List.append_assoc] at h
  have h' := List.append_cancel_left h
  obtain ⟨h1, h2⟩ := split_slash (ldNum_noSlash hl) (ldNum_noSlash hl') h'
  exact ⟨ldNum_inj hl hl' h1, ldNum_inj hr hr' h2⟩

theorem ldKey_len (l r : Nat) : (ldKey l r).length ≤ 2 ^ 20 := by
  have h1 := fmtInt_length_le (W64 (l : Int)) (W64 10)
  have h2 := fmtInt_length_le (W64 (r : Int)) (W64 10)
  have h1' : (ldNum l).length ≤ 66 := h1
  have h2' : (ldNum r).length ≤ 66 := h2
  simp only [ldKey, List.length_append, List.length_cons, List.length_nil]
  omega

/-- No key of the workload's is a lease record. -/
theorem ldKey_data (l r : Nat) : LeasingDataKey lwPfx (ldKey l r) := by
  unfold LeasingDataKey
  rintro ⟨t, ht⟩
  have := congrArg (fun s : GoString => s[1]?) ht
  revert this
  simp [ldKey, lwPfx]

/-- One loop's keys. -/
def ldRow (R l : Nat) : List GoString := (List.range R).map (ldKey l)

/-- All of them. -/
def ldKeys (L R : Nat) : List GoString := (List.range L).flatMap (ldRow R)

theorem ldKeys_mem {L R : Nat} {k : GoString} : k ∈ ldKeys L R ↔ ∃ l < L, ∃ r < R, ldKey l r = k := by
  simp [ldKeys, ldRow]

theorem ldKeys_nodup {L R : Nat} (hL : L ≤ 2 ^ 63) (hR : R ≤ 2 ^ 63) : (ldKeys L R).Nodup := by
  unfold ldKeys List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun l hl => ?_, ?_⟩
  · unfold ldRow
    rw [List.mem_range] at hl
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := R))
    intro r r' hr hr' hne h
    rw [List.mem_range] at hr hr'
    exact hne (ldKey_inj (by omega) (by omega) (by omega) (by omega) h).2
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := L))
    intro l l' hl hl' hne k hk k' hk' h
    rw [List.mem_range] at hl hl'
    simp only [ldRow, List.mem_map, List.mem_range] at hk hk'
    obtain ⟨r, hr, rfl⟩ := hk
    obtain ⟨r', hr', rfl⟩ := hk'
    exact hne (ldKey_inj (by omega) (by omega) (by omega) (by omega) h).1

end etcd_dist_client
end EtcdGrove
end Perennial
