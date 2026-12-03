/-
**A decoded `ConfState` grows by at most twice its bytes** (#37 S5; moved from walpb's `PbSnapshotDecSize.lean` on
2026-12-03, names unchanged, for raft's `Message`, `PbMsgDecSize.lean`): `csDecodeInto_size` (each list element a
tag and its minimal varint, a packed list one byte of tag per element besides each element's varint, hence the 2,
`packedVarints_size`; `AutoLeave` 2 bytes), and the size facts a nested level's decoder needs: a scalar record's
re-encoded size (`lvSize`, `optW64Size_or`), a length prefix's growth (`lenSize_grow`, `lenSize_new`). Pure.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfStateDec
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 PbDec

section pure
variable [GooseExts]

theorem repW64Size_append (xs ys : List w64) : repW64Size (xs ++ ys) = repW64Size xs + repW64Size ys := by
  simp [repW64Size, List.map_append, List.sum_append]

/-- Packed varints: each one byte of tag and its minimal varint, at most twice what was read. -/
theorem packedVarints_size : ∀ (fuel : Nat) (bs : List w8) (ns : List Nat),
    packedVarints fuel bs = some ns → repW64Size (ns.map (BitVec.ofNat 64)) ≤ 2 * bs.length := by
  intro fuel
  induction fuel with
  | zero => intro bs ns h; simp [packedVarints] at h
  | succ fuel ih =>
    intro bs ns h
    rw [packedVarints] at h
    by_cases hne : bs = []
    · simp only [hne, ite_true, Option.some.injEq] at h
      subst h
      simp [repW64Size]
    simp only [hne, ite_false] at h
    cases hv : Wire.readVarint bs with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨v, r⟩ := p
      simp only [hv] at h
      cases hp : packedVarints fuel r with
      | none => simp [hp] at h
      | some ns' =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst h
        have h1 := ih r ns' hp
        have h2 := (readVarint_size hv).1
        have h3 := varintSize_ofNat_le v
        have h4 := varintSize_pos1 v
        have e : repW64Size ((v :: ns').map (BitVec.ofNat 64)) =
            (1 + varintSize (uint.Z (BitVec.ofNat 64 v)).toNat) + repW64Size (ns'.map (BitVec.ofNat 64)) := by
          simp [repW64Size]
        rw [e]
        omega

theorem csRep_size {xs ys : List w64} {v : Wire.FVal} (h : csRep xs v = some ys) :
    repW64Size ys ≤ repW64Size xs + 2 * v.payload.length := by
  cases v with
  | varint n =>
    simp only [csRep, Option.some.injEq] at h
    subst h
    rw [repW64Size_append]
    have h3 := varintSize_ofNat_le n
    have h4 := varintSize_pos1 n
    simp only [repW64Size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Wire.FVal.payload]
    simp only [varintSize] at h3 h4 ⊢
    omega
  | len bs =>
    simp only [csRep] at h
    cases hp : packedVarints (bs.length + 1) bs with
    | none => simp [hp] at h
    | some ns =>
      simp only [hp, Option.map_some, Option.some.injEq] at h
      subst h
      rw [repW64Size_append]
      have := packedVarints_size _ _ _ hp
      simp only [Wire.FVal.payload, List.length_append]
      omega
  | i64 n => simp only [csRep, Option.some.injEq] at h; subst h; omega
  | i32 n => simp only [csRep, Option.some.injEq] at h; subst h; omega

theorem optBoolSize_le (o : Option Bool) : optBoolSize o ≤ 2 := by cases o <;> simp [optBoolSize]

/-- **One record into a conf state**: its size grows by at most twice the record's length. -/
theorem csApplyK_size {c c' : CSC} {p : Nat × Wire.FVal} (h : csApplyK c p = some c') :
    csSize c' ≤ csSize c + 2 * (Wire.record p.1 p.2).length ∧ c'.uf = c.uf := by
  obtain ⟨num, v⟩ := p
  have ht := tag_length_pos num v.wt
  have hrl : (Wire.record num v).length = (Wire.tag num v.wt).length + v.payload.length := by
    simp [Wire.record]
  rw [hrl]
  simp only [csApplyK] at h
  split at h
  · cases hr : csRep c.voters v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  split at h
  · cases hr : csRep c.learners v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  split at h
  · cases hr : csRep c.votersOutgoing v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  split at h
  · cases hr : csRep c.learnersNext v with
    | none => simp [hr] at h
    | some ys =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have := csRep_size hr
      refine ⟨?_, rfl⟩
      simp only [csSize]
      omega
  · simp only [Option.some.injEq] at h
    subst h
    have h1 := optBoolSize_le (((Wire.lastVarint [(num, v)] 5).map (· != 0)).or c.autoLeave)
    have h2 := optBoolSize_le c.autoLeave
    refine ⟨?_, rfl⟩
    simp only [csSize]
    omega

theorem foldlM_csApplyK_size : ∀ (ks : List (Nat × Wire.FVal)) (c c' : CSC),
    ks.foldlM csApplyK c = some c' →
    csSize c' ≤ csSize c + 2 * (Wire.encFields ks).length ∧ c'.uf = c.uf := by
  intro ks
  induction ks with
  | nil =>
    intro c c' h
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons p ks ih =>
    intro c c' h
    rw [List.foldlM_cons] at h
    cases hc : csApplyK c p with
    | none => simp [hc] at h
    | some c1 =>
      simp only [hc] at h
      obtain ⟨h1, h1u⟩ := ih c1 c' h
      obtain ⟨h2, h2u⟩ := csApplyK_size hc
      refine ⟨?_, by rw [h1u, h2u]⟩
      simp only [Wire.encFields, List.length_append]
      omega

/-- **Decoding into a conf state**: its size grows by at most twice the input's length. -/
theorem csDecodeInto_size {c c' : CSC} {bs : List w8} (h : csDecodeInto c bs = some c') :
    csSize c' ≤ csSize c + 2 * bs.length := by
  unfold csDecodeInto at h
  cases hd : Wire.decode csSchema bs with
  | none => simp [hd] at h
  | some pr =>
    obtain ⟨ks, uf⟩ := pr
    simp only [hd, Option.bind_some] at h
    cases hf : ks.foldlM csApplyK c with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h1u⟩ := foldlM_csApplyK_size ks c c1 hf
      have h2 := decode_size hd
      simp only [csSize, List.length_append] at h1 ⊢
      rw [h1u] at h1
      omega

/-- A scalar record's re-encoded size, if any. -/
def lvSize : Option Nat → Nat
  | none => 0
  | some n => 1 + varintSize n

theorem optW64Size_or (o : Option Nat) (old : Option w64) :
    optW64Size ((o.map (BitVec.ofNat 64)).or old) ≤ optW64Size old + lvSize o := by
  cases o with
  | none => simp only [Option.map_none, Option.or, lvSize]; omega
  | some n =>
    have := varintSize_ofNat_le n
    cases old <;> simp only [Option.or, optW64Size, optVarintSize, Option.map, lvSize] <;> omega

/-- At most one of `Index`, `Term` is written by a record, a varint record of its number. -/
theorem lenSize_grow (o n L : Nat) (h : n ≤ o + 2 * L) :
    lenSize n ≤ lenSize o + 2 * (1 + varintSize L + L) := by
  have h1 := varintSize_mono (o + (L + L)) n (by omega)
  have h2 := varintSize_add_le o (L + L)
  have h3 := varintSize_add_le L L
  simp only [lenSize]
  omega

theorem lenSize_new (n L : Nat) (h : n ≤ 2 * L) : lenSize n ≤ 2 * (1 + varintSize L + L) := by
  have h1 := varintSize_mono (L + L) n (by omega)
  have h3 := varintSize_add_le L L
  simp only [lenSize]
  omega

end pure

end EtcdGrove
end Perennial
