/-
**Decoding into a `leasepb.Lease`, as the generated `PbModelDecode`/`PbModelUnmarshal` do** (ax-codec,
2026-12-03): the vocabulary of their specs. A lease's schema is a hard state's (`hsSchema`: varints
numbered 1, 2, 3; `lease.proto`: `ID`, `TTL`, `RemainingTTL`), and its generated decoder writes each
field's last varint as a hard state's does, so the pure decoder is `PbHardStateDec.lean`'s
(`hsDecStep`, `hsDecodeInto`, `hsDecodeC`, over `WalHsC`: `term`, `vote`, `commit` for `ID`, `TTL`,
`RemainingTTL`); only the heap state differs (proto3 `int64` fields, no pointer cells: an absent
field reads `0`).

- `leaseDecSt l c`: a `*leasepb.Lease` at `l` holding `c` while it is decoded, owned whole (its
  unknown fields with their capacity).
- `hsDecodeC_leaseEnc`: a lease's record (`lease.leaseEnc`) decodes to its three fields, those that are
  `0` absent (`lease.leaseOpt`), with no unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateDec
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRecord
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-! ## The pure round trip -/

namespace lease

/-- A proto3 scalar's presence after decoding: absent iff `0` (it is not written). -/
def leaseOpt (v : w64) : Option w64 := if v = 0 then none else some v

theorem leaseOpt_getD (v : w64) : (leaseOpt v).getD 0 = v := by
  unfold leaseOpt; split <;> simp_all

/-- A lease's records (`leaseEnc`'s, as `Wire.lean`'s). -/
def leaseRecs (id ttl rem : w64) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun x : w64 => .varint (uint.nat x)) (leaseOpt id) ++
  Wire.optF 2 (fun x : w64 => .varint (uint.nat x)) (leaseOpt ttl) ++
  Wire.optF 3 (fun x : w64 => .varint (uint.nat x)) (leaseOpt rem)

theorem p3Int64Field_wire (num : Nat) (v : w64) :
    p3Int64Field num v =
      Wire.encFields (Wire.optF num (fun x : w64 => .varint (uint.nat x)) (leaseOpt v)) := by
  unfold p3Int64Field leaseOpt
  split
  · rfl
  · simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem leaseEnc_wire (id ttl rem : w64) :
    leaseEnc id ttl rem = Wire.encode (leaseRecs id ttl rem) [] := by
  simp only [leaseEnc, Wire.encode, leaseRecs, Wire.encFields_append, p3Int64Field_wire,
    List.append_nil]

/-- **A lease's record decodes back to its fields** (`proto.Unmarshal` into a `Lease{}`). -/
theorem hsDecodeC_leaseEnc [GooseExts] (id ttl rem : w64) :
    hsDecodeC (leaseEnc id ttl rem) = some ⟨leaseOpt id, leaseOpt ttl, leaseOpt rem, []⟩ := by
  have hok : ∀ p ∈ leaseRecs id ttl rem, Wire.RecOk hsSchema p := by
    intro p hp
    simp only [leaseRecs, List.mem_append] at hp
    have hf : ∀ x : w64, uint.nat x < 2 ^ 64 := fun x => by word
    rcases hp with (hp | hp) | hp
    · unfold leaseOpt at hp; split at hp <;> simp [Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
    · unfold leaseOpt at hp; split at hp <;> simp [Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
    · unfold leaseOpt at hp; split at hp <;> simp [Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
  rw [hsDecodeC, hsDecodeInto, leaseEnc_wire, Wire.decode_encode hok (ufWire_nil _)]
  simp only [leaseRecs, leaseOpt]
  split <;> split <;> split <;>
    simp [Wire.optF, hsMerge, hsApplyK, hsEmpty, uint.nat, Wire.lastVarint, *]

end lease

/-! ## The lease while it is decoded -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*leasepb.Lease` at `l` holding `c` while it is decoded**, owned whole: its fields `c`'s
(`0` where absent), its unknown fields with their capacity. -/
def leaseDecSt (l : Loc) (c : WalHsC) : IProp GF :=
  iprop(∃ v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease,
    l ↦ v ∗
    ⌜v.ID' = c.term.getD 0 ∧ v.TTL' = c.vote.getD 0 ∧ v.RemainingTTL' = c.commit.getD 0⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- The empty lease, from a zero struct. -/
theorem leaseDecSt_zero (l : Loc) :
    (l ↦ (zero_val go_etcd_io.etcd.server.v3.lease.leasepb.Lease) : IProp GF) ⊢ leaseDecSt l hsEmpty := by
  iintro Hl
  unfold leaseDecSt
  iexists _
  iframe Hl
  simp only [hsEmpty]
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

end defs

end EtcdGrove
end Perennial
