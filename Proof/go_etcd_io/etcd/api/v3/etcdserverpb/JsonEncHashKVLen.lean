/-
**The hashKV handler's `200` body is short** (#99 helper "mux", 2026-12-20): `hkvJson x`, the JSON of an answer, is
shorter than `2^60` bytes (at most four members, each a short key and at most 21 digits), so the raft protocol's
length clause at `/members/hashkv` (`raftRespOk`) admits it. Pure. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonEncHashKV
public import Net.Proof.models_lab.jsoncodec.DecLen

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

section pure
variable [GooseExts]

/-- A signed `int64` in decimal: at most 21 bytes. -/
theorem hkv_decI64_length_le (x : w64) : (models_lab.jsoncodec.decI64 x).length ≤ 21 := by
  unfold models_lab.jsoncodec.decI64
  split
  · simp only [List.length_append, List.length_singleton]
    have := models_lab.jsoncodec.decU64_length_le (-x)
    omega
  · have := models_lab.jsoncodec.decU64_length_le x
    omega

/-- A `uint32`'s value in decimal: at most 21 bytes. -/
theorem hkv_decNat32_length_le (x : w32) : (models_lab.jsoncodec.decNat x.toNat).length ≤ 21 := by
  have := models_lab.jsoncodec.decNat_length_le 9 x.toNat (Nat.lt_trans x.isLt (by decide))
  omega

/-- The members' bytes, each a member's and a separator at most. -/
theorem hkvJFields_length_le (b : Bool) (ms : List (List w8 × List w8)) :
    (hkvJFields b ms).length ≤ (ms.map fun m => m.1.length + m.2.length + 4).sum := by
  induction ms generalizing b with
  | nil => simp [hkvJFields]
  | cons m ms ih =>
    have := ih false
    simp only [hkvJFields, hkvJMember, List.length_append, List.length_singleton, List.map_cons, List.sum_cons]
    split <;> simp <;> omega

/-- A sum of at most `n` terms each at most `B`. -/
theorem hkv_sum_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (ms : List α), (∀ m ∈ ms, f m ≤ B) → (ms.map f).sum ≤ ms.length * B
  | [], _ => by simp
  | m :: ms, h => by
    have h1 := h m (List.mem_cons_self ..)
    have h2 := hkv_sum_le f B ms (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- An object of members each at most `B` bytes (key and value). -/
theorem hkvJObj_length_le (ms : List (List w8 × List w8)) (B : Nat)
    (h : ∀ m ∈ ms, m.1.length + m.2.length ≤ B) :
    (hkvJObj ms).length ≤ 2 + ms.length * (B + 4) := by
  rw [hkvJObj_fields]
  have h1 := hkvJFields_length_le true ms
  have h2 := hkv_sum_le (fun m : List w8 × List w8 => m.1.length + m.2.length + 4) (B + 4) ms
    (fun m hm => by have := h m hm; omega)
  simp only [List.length_append, List.length_singleton]
  omega

theorem hkvOptI_mem {k : List w8} {x : w64} {m : List w8 × List w8} (h : m ∈ hkvOptI k x) :
    m.1 = k ∧ m.2.length ≤ 21 := by
  unfold hkvOptI at h
  split at h
  · simp at h
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨rfl, hkv_decI64_length_le x⟩

theorem hkvOptI_length (k : List w8) (x : w64) : (hkvOptI k x).length ≤ 1 := by
  unfold hkvOptI; split <;> simp

theorem hkvOptU32_mem {k : List w8} {x : w32} {m : List w8 × List w8} (h : m ∈ hkvOptU32 k x) :
    m.1 = k ∧ m.2.length ≤ 21 := by
  unfold hkvOptU32 at h
  split at h
  · simp at h
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨rfl, hkv_decNat32_length_le x⟩

theorem hkvOptU32_length (k : List w8) (x : w32) : (hkvOptU32 k x).length ≤ 1 := by
  unfold hkvOptU32; split <;> simp

/-- **The JSON of an answer is short** (see the file header). -/
theorem hkvJson_length_lt (x : HkvAnsM) : (hkvJson x).length < 2 ^ 60 := by
  unfold hkvJson
  have k0 : (go!"header" : List w8).length ≤ 16 := by decide
  have k1 : (go!"revision" : List w8).length ≤ 16 := by decide
  have k2 : (go!"hash" : List w8).length ≤ 16 := by decide
  have k3 : (go!"compact_revision" : List w8).length ≤ 16 := by decide
  have k4 : (go!"hash_revision" : List w8).length ≤ 16 := by decide
  have hin : (hkvJObj (hkvOptI go!"revision" x.cur)).length ≤ 2 + 1 * (50 + 4) := by
    have h := hkvJObj_length_le (hkvOptI go!"revision" x.cur) 50 (fun m hm => by
      obtain ⟨h1, h2⟩ := hkvOptI_mem hm
      rw [h1]; omega)
    have := hkvOptI_length go!"revision" x.cur
    have : (hkvOptI go!"revision" x.cur).length * (50 + 4) ≤ 1 * (50 + 4) := Nat.mul_le_mul_right _ this
    omega
  have h := hkvJObj_length_le ([(go!"header", hkvJObj (hkvOptI go!"revision" x.cur))] ++
    hkvOptU32 go!"hash" x.hash ++ hkvOptI go!"compact_revision" x.crev ++ hkvOptI go!"hash_revision" x.hrev) 100
    (fun m hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with ((rfl | hm) | hm) | hm
      · simp only; omega
      · obtain ⟨h1, h2⟩ := hkvOptU32_mem hm; rw [h1]; omega
      · obtain ⟨h1, h2⟩ := hkvOptI_mem hm; rw [h1]; omega
      · obtain ⟨h1, h2⟩ := hkvOptI_mem hm; rw [h1]; omega)
  have l1 := hkvOptU32_length go!"hash" x.hash
  have l2 := hkvOptI_length go!"compact_revision" x.crev
  have l3 := hkvOptI_length go!"hash_revision" x.hrev
  simp only [List.length_append, List.length_singleton] at h
  have hb : (1 + (hkvOptU32 go!"hash" x.hash).length + (hkvOptI go!"compact_revision" x.crev).length +
      (hkvOptI go!"hash_revision" x.hrev).length) * (100 + 4) ≤ 4 * (100 + 4) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end pure

end EtcdGrove
end Perennial

end
