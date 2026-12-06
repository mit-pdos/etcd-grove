/-
**The wire format of an `etcdserverpb.RangeRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbRangeRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message RangeRequest { bytes key = 1;  bytes range_end = 2;  int64 limit = 3;  int64 revision = 4;  SortOrder sort_order = 5;  SortTarget sort_target = 6;  bool serializable = 7;  bool keys_only = 8;  bool count_only = 9;  int64 min_mod_revision = 10;  int64 max_mod_revision = 11;  int64 min_create_revision = 12;  int64 max_create_revision = 13; }

As `PutRequest`'s (`PbPutRequestWire.lean`'s header): a field written iff not its zero value, in number
order, then the unknown fields verbatim; `int64` as its 64-bit two's complement varint, an `int32` enum sign-extended to 64 bits
(`W64 (sint.Z t)`, as raft's `Entry.Type`), `bool` as `1`;
the decoder writes each known record, the last one winning (an enum truncated to 32 bits, `int32(v)`),
and keeps every other record in the unknown fields. Every proof here is linear in the field list (per-field
lemmas composed), not a case split over the fields' zero-ness (2^13 paths); an enum's re-encoding can be
twice its record's varint (a 5-byte varint of a value at or above `2^31` re-encodes in 10), so the decoded
size bound is `rangeReqSize c ≤ 2 * bs.length`, what `PbCodecOk` asks.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content and its encoding -/

/-- **A `RangeRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure RangeReqC where
  key : List w8
  rangeEnd : List w8
  limit : w64
  revision : w64
  sortOrder : w32
  sortTarget : w32
  serializable : Bool
  keysOnly : Bool
  countOnly : Bool
  minModRevision : w64
  maxModRevision : w64
  minCreateRevision : w64
  maxCreateRevision : w64
  uf : List w8

/-- A `RangeRequest`'s fields as `Wire.lean`'s records, in number order. -/
def rangeReqRecs (c : RangeReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.key ++ lenF 2 c.rangeEnd ++ varF 3 (uint.nat c.limit) ++ varF 4 (uint.nat c.revision) ++ varF 5 (uint.nat (W64 (sint.Z c.sortOrder))) ++ varF 6 (uint.nat (W64 (sint.Z c.sortTarget))) ++ boolF 7 c.serializable ++ boolF 8 c.keysOnly ++ boolF 9 c.countOnly ++ varF 10 (uint.nat c.minModRevision) ++ varF 11 (uint.nat c.maxModRevision) ++ varF 12 (uint.nat c.minCreateRevision) ++ varF 13 (uint.nat c.maxCreateRevision)

/-- **The bytes protobuf-go writes for a `RangeRequest` holding `c`.** -/
def rangeReqEnc (c : RangeReqC) : List w8 := Wire.encode (rangeReqRecs c) c.uf

/-- A proto3 `bool` field's size: its tag and a one-byte varint, if set. -/
def rangeReqBoolSize (b : Bool) : Nat := if b then 2 else 0

theorem rangeReqBoolSize_le (b : Bool) : rangeReqBoolSize b ≤ 2 := by
  unfold rangeReqBoolSize; split <;> omega

/-- **protobuf's size of a `RangeRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def rangeReqSize (c : RangeReqC) : Nat :=
  lenSize c.key + lenSize c.rangeEnd + varSize c.limit + varSize c.revision + varSize (W64 (sint.Z c.sortOrder)) + varSize (W64 (sint.Z c.sortTarget)) + rangeReqBoolSize c.serializable + rangeReqBoolSize c.keysOnly + rangeReqBoolSize c.countOnly + varSize c.minModRevision + varSize c.maxModRevision + varSize c.minCreateRevision + varSize c.maxCreateRevision + c.uf.length

/-! ## `int32` enums (as raft's `Entry.Type`: `PbWireRaft.lean`, `PbEntryDecSize.lean`) -/

theorem rangeReq_sext_eq_zero (t : w32) : (W64 (sint.Z t) = 0) ↔ t = 0 := by
  have hi := BitVec.toInt_eq_toNat_cond t
  have ht := t.isLt
  have h0 : (0 : w32).toNat = 0 := rfl
  have h0' : (0 : w64).toNat = 0 := rfl
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    apply BitVec.eq_of_toNat_eq
    simp only [sint.Z, W64, BitVec.toNat_ofInt, BitVec.toNat_ofNat] at h1 ⊢
    split at hi <;> omega
  · intro h; subst h; rfl

theorem rangeReq_ofNat_sext (t : w32) : BitVec.ofNat 32 (uint.nat (W64 (sint.Z t))) = t := by
  have hi := BitVec.toInt_eq_toNat_cond t
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat, uint.Z, sint.Z, W64, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split at hi <;> omega

theorem rangeReq_varintSize_two_pow_31 : varintSize (2 ^ 31) = 5 := by
  simp only [varintSize]
  rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_lt128 (by decide)]
  rfl

theorem rangeReq_varintSize_lt_two_pow_64 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 := by
  have hm := varintSize_mono (2 ^ 64 - 1) n (by omega)
  have : varintSize (2 ^ 64 - 1) = 10 := by
    simp only [varintSize]
    rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
      Wire.varintEnc_ge128 (by decide), Wire.varintEnc_lt128 (by decide)]
    rfl
  omega

/-- An enum read from a varint `x` (its low 32 bits) re-encodes in at most twice `x`'s varint (as raft's
`enumSize_le`). -/
theorem rangeReq_enumSize_le (x : Nat) :
    varintSize (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat ≤ 2 * varintSize x := by
  have hx1 := varintSize_pos1 x
  by_cases h : (BitVec.ofNat 32 x : w32).toNat < 2 ^ 31
  · have hv : (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat =
        (BitVec.ofNat 32 x : w32).toNat := by
      have hi : (BitVec.ofNat 32 x : w32).toInt = ((BitVec.ofNat 32 x : w32).toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      simp only [sint.Z, uint.Z, W64, hi]
      simp only [BitVec.toNat_ofInt]
      omega
    rw [hv]
    have : (BitVec.ofNat 32 x : w32).toNat ≤ x := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    have := varintSize_mono x _ this
    omega
  · have hx : 2 ^ 31 ≤ x := by
      simp only [BitVec.toNat_ofNat] at h
      have := Nat.mod_le x (2 ^ 32)
      omega
    have h5 := varintSize_mono x _ hx
    rw [rangeReq_varintSize_two_pow_31] at h5
    have h10 := rangeReq_varintSize_lt_two_pow_64 (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat
      (by simp only [uint.Z]; have := (W64 (sint.Z (BitVec.ofNat 32 x : w32))).isLt; omega)
    omega

theorem rangeReq_sextSize_le (x : Nat) :
    varSize (W64 (sint.Z (BitVec.ofNat 32 x : w32))) ≤ 1 + 2 * varintSize x := by
  have h := rangeReq_enumSize_le x
  unfold varSize
  split
  · omega
  · have : uint.nat (W64 (sint.Z (BitVec.ofNat 32 x : w32))) =
        (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat := rfl
    rw [this]; omega

/-! ## Per-field lemmas (the proofs below compose them, linearly in the field list) -/

theorem rangeReq_encFields_lenF (num : Nat) (bs : List w8) :
    Wire.encFields (lenF num bs) = if bs = [] then [] else Wire.tag num 2 ++ (varintEnc bs.length ++ bs) := by
  unfold lenF
  by_cases h : bs = []
  · simp [h, Wire.encFields]
  · rw [if_neg h, if_neg h]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem rangeReq_encFields_varF (num : Nat) (x : w64) :
    Wire.encFields (varF num (uint.nat x)) = if x = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat x) := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; simp [Wire.encFields]
  · rw [if_neg hx, if_neg (fun h => hx ((uint_nat_eq_zero x).1 h))]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem rangeReq_encFields_boolF (num : Nat) (b : Bool) :
    Wire.encFields (boolF num b) = if b then Wire.tag num 0 ++ varintEnc 1 else [] := by
  unfold boolF
  cases b <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem rangeReq_ite_nil (bs : List w8) : (if bs = [] then ([] : List w8) else bs) = bs := by
  by_cases h : bs = [] <;> simp [h]

theorem rangeReq_ite_z64 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem rangeReq_ite_z32 (x : w32) : (if x = 0 then (0 : w32) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

/-! ## The encoding's length -/

theorem rangeReqSize_key_le (c : RangeReqC) : c.key.length ≤ rangeReqSize c := by
  have := length_le_lenSize c.key; unfold rangeReqSize; omega

theorem rangeReqSize_rangeEnd_le (c : RangeReqC) : c.rangeEnd.length ≤ rangeReqSize c := by
  have := length_le_lenSize c.rangeEnd; unfold rangeReqSize; omega

/-- **The encoding's length is the size** (field by field). -/
theorem rangeReqEnc_length (c : RangeReqC) : (rangeReqEnc c).length = rangeReqSize c := by
  unfold rangeReqEnc rangeReqRecs rangeReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), varF_length' 3 (by decide), varF_length' 4 (by decide), varF_length' 5 (by decide), varF_length' 6 (by decide), boolF_length 7 (by decide), boolF_length 8 (by decide), boolF_length 9 (by decide), varF_length' 10 (by decide), varF_length' 11 (by decide), varF_length' 12 (by decide), varF_length' 13 (by decide)]
  simp only [rangeReqBoolSize]

/-- **`rangeReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem rangeReqEnc_unfold (c : RangeReqC) :
    rangeReqEnc c =
      (if c.key = [] then [] else Wire.tag 1 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.rangeEnd = [] then [] else Wire.tag 2 2 ++ (varintEnc c.rangeEnd.length ++ c.rangeEnd)) ++
      (if c.limit = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.limit)) ++
      (if c.revision = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.revision)) ++
      (if W64 (sint.Z c.sortOrder) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z c.sortOrder)))) ++
      (if W64 (sint.Z c.sortTarget) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z c.sortTarget)))) ++
      (if c.serializable then Wire.tag 7 0 ++ varintEnc 1 else []) ++
      (if c.keysOnly then Wire.tag 8 0 ++ varintEnc 1 else []) ++
      (if c.countOnly then Wire.tag 9 0 ++ varintEnc 1 else []) ++
      (if c.minModRevision = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat c.minModRevision)) ++
      (if c.maxModRevision = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat c.maxModRevision)) ++
      (if c.minCreateRevision = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.minCreateRevision)) ++
      (if c.maxCreateRevision = 0 then [] else Wire.tag 13 0 ++ varintEnc (uint.nat c.maxCreateRevision)) ++ c.uf := by
  unfold rangeReqEnc rangeReqRecs Wire.encode
  simp only [Wire.encFields_append, rangeReq_encFields_lenF, rangeReq_encFields_varF, rangeReq_encFields_boolF]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def rangeReqApplyK (c : RangeReqC) (p : Nat × Wire.FVal) : RangeReqC :=
  match p with
  | (1, .len bs) => { c with key := bs }
  | (2, .len bs) => { c with rangeEnd := bs }
  | (3, .varint n) => { c with limit := BitVec.ofNat 64 n }
  | (4, .varint n) => { c with revision := BitVec.ofNat 64 n }
  | (5, .varint n) => { c with sortOrder := BitVec.ofNat 32 n }
  | (6, .varint n) => { c with sortTarget := BitVec.ofNat 32 n }
  | (7, .varint n) => { c with serializable := decide (n ≠ 0) }
  | (8, .varint n) => { c with keysOnly := decide (n ≠ 0) }
  | (9, .varint n) => { c with countOnly := decide (n ≠ 0) }
  | (10, .varint n) => { c with minModRevision := BitVec.ofNat 64 n }
  | (11, .varint n) => { c with maxModRevision := BitVec.ofNat 64 n }
  | (12, .varint n) => { c with minCreateRevision := BitVec.ofNat 64 n }
  | (13, .varint n) => { c with maxCreateRevision := BitVec.ofNat 64 n }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def rangeReqMerge (c : RangeReqC) (p : List (Nat × Wire.FVal) × List w8) : RangeReqC :=
  { p.1.foldl rangeReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `RangeRequest` holding `c`** (merging), or `none` where it errs. -/
def rangeReqDecodeInto (c : RangeReqC) (bs : List w8) : Option RangeReqC :=
  (Wire.decode rangeReqSchema bs).map (rangeReqMerge c)

/-- The empty `RangeRequest` (`RangeRequest{}`). -/
def rangeReqEmpty : RangeReqC := ⟨[], [], 0, 0, 0, 0, false, false, false, 0, 0, 0, 0, []⟩

/-- **`proto.Unmarshal` into a `RangeRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def rangeReqDecodeC (bs : List w8) : Option RangeReqC := rangeReqDecodeInto rangeReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def rangeReqStep (c : RangeReqC) (num wt : Nat) (bs : List w8) : Option (RangeReqC × List w8) :=
  if Wire.known rangeReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (rangeReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem rangeReqApplyK_uf (c : RangeReqC) (p : Nat × Wire.FVal) : (rangeReqApplyK c p).uf = c.uf := by
  unfold rangeReqApplyK; split <;> rfl

theorem foldl_rangeReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : RangeReqC) (u : List w8),
    ks.foldl rangeReqApplyK { c with uf := u } = { ks.foldl rangeReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : rangeReqApplyK { c with uf := u } p = { rangeReqApplyK c p with uf := u } := by
      unfold rangeReqApplyK; split <;> rfl
    rw [this, ih]

theorem rangeReqDecodeInto_nil (c : RangeReqC) : rangeReqDecodeInto c [] = some c := by
  simp [rangeReqDecodeInto, Wire.decode_nil, rangeReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem rangeReqDecodeInto_step (c : RangeReqC) (bs : List w8) (hne : bs ≠ []) :
    rangeReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match rangeReqStep c num wt r with
          | none => none
          | some (c', r') => rangeReqDecodeInto c' r' := by
  unfold rangeReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold rangeReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, rangeReqMerge, List.foldl_cons, rangeReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, rangeReqMerge, foldl_rangeReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem rangeReqDecodeC_uf {bs : List w8} {c : RangeReqC} (h : rangeReqDecodeC bs = some c) :
    ufWire rangeReqSchema c.uf := by
  unfold rangeReqDecodeC rangeReqDecodeInto at h
  cases hd : Wire.decode rangeReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [rangeReqMerge, rangeReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem rangeReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known rangeReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk rangeReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem rangeReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known rangeReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk rangeReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem rangeReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known rangeReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk rangeReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem rangeReqRecs_ok (c : RangeReqC) (h1 : c.key.length < 2 ^ 64) (h2 : c.rangeEnd.length < 2 ^ 64) :
    ∀ p ∈ rangeReqRecs c, Wire.RecOk rangeReqSchema p := by
  intro p hp
  simp only [rangeReqRecs, List.mem_append] at hp
  rcases hp with (((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp
  · exact rangeReqLenF_ok 1 (by decide) (by decide) (by decide) _ h1 p hp
  · exact rangeReqLenF_ok 2 (by decide) (by decide) (by decide) _ h2 p hp
  · exact rangeReqVarF_ok 3 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqVarF_ok 4 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqVarF_ok 5 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqVarF_ok 6 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqBoolF_ok 7 (by decide) (by decide) (by decide) _ p hp
  · exact rangeReqBoolF_ok 8 (by decide) (by decide) (by decide) _ p hp
  · exact rangeReqBoolF_ok 9 (by decide) (by decide) (by decide) _ p hp
  · exact rangeReqVarF_ok 10 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqVarF_ok 11 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqVarF_ok 12 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact rangeReqVarF_ok 13 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp

theorem foldl_rangeReq_key (c : RangeReqC) (bs : List w8) :
    (lenF 1 bs).foldl rangeReqApplyK c = { c with key := if bs = [] then c.key else bs } := by
  unfold lenF
  by_cases h : bs = []
  · subst h; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem foldl_rangeReq_rangeEnd (c : RangeReqC) (bs : List w8) :
    (lenF 2 bs).foldl rangeReqApplyK c = { c with rangeEnd := if bs = [] then c.rangeEnd else bs } := by
  unfold lenF
  by_cases h : bs = []
  · subst h; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem foldl_rangeReq_limit (c : RangeReqC) (x : w64) :
    (varF 3 (uint.nat x)).foldl rangeReqApplyK c = { c with limit := if x = 0 then c.limit else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, ofNat_uint]

theorem foldl_rangeReq_revision (c : RangeReqC) (x : w64) :
    (varF 4 (uint.nat x)).foldl rangeReqApplyK c = { c with revision := if x = 0 then c.revision else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, ofNat_uint]

theorem foldl_rangeReq_sortOrder (c : RangeReqC) (t : w32) :
    (varF 5 (uint.nat (W64 (sint.Z t)))).foldl rangeReqApplyK c = { c with sortOrder := if t = 0 then c.sortOrder else t } := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · have h1 : ¬ uint.nat (W64 (sint.Z t)) = 0 := fun h =>
      ht ((rangeReq_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h))
    rw [if_neg h1, if_neg ht]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, rangeReq_ofNat_sext]

theorem foldl_rangeReq_sortTarget (c : RangeReqC) (t : w32) :
    (varF 6 (uint.nat (W64 (sint.Z t)))).foldl rangeReqApplyK c = { c with sortTarget := if t = 0 then c.sortTarget else t } := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · have h1 : ¬ uint.nat (W64 (sint.Z t)) = 0 := fun h =>
      ht ((rangeReq_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h))
    rw [if_neg h1, if_neg ht]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, rangeReq_ofNat_sext]

theorem foldl_rangeReq_serializable (c : RangeReqC) (b : Bool) :
    (boolF 7 b).foldl rangeReqApplyK c = { c with serializable := b || c.serializable } := by
  unfold boolF; cases b <;> rfl

theorem foldl_rangeReq_keysOnly (c : RangeReqC) (b : Bool) :
    (boolF 8 b).foldl rangeReqApplyK c = { c with keysOnly := b || c.keysOnly } := by
  unfold boolF; cases b <;> rfl

theorem foldl_rangeReq_countOnly (c : RangeReqC) (b : Bool) :
    (boolF 9 b).foldl rangeReqApplyK c = { c with countOnly := b || c.countOnly } := by
  unfold boolF; cases b <;> rfl

theorem foldl_rangeReq_minModRevision (c : RangeReqC) (x : w64) :
    (varF 10 (uint.nat x)).foldl rangeReqApplyK c = { c with minModRevision := if x = 0 then c.minModRevision else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, ofNat_uint]

theorem foldl_rangeReq_maxModRevision (c : RangeReqC) (x : w64) :
    (varF 11 (uint.nat x)).foldl rangeReqApplyK c = { c with maxModRevision := if x = 0 then c.maxModRevision else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, ofNat_uint]

theorem foldl_rangeReq_minCreateRevision (c : RangeReqC) (x : w64) :
    (varF 12 (uint.nat x)).foldl rangeReqApplyK c = { c with minCreateRevision := if x = 0 then c.minCreateRevision else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, ofNat_uint]

theorem foldl_rangeReq_maxCreateRevision (c : RangeReqC) (x : w64) :
    (varF 13 (uint.nat x)).foldl rangeReqApplyK c = { c with maxCreateRevision := if x = 0 then c.maxCreateRevision else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, rangeReqApplyK, ofNat_uint]

/-- **`proto.Unmarshal` decodes a `RangeRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem rangeReqDecodeC_enc (c : RangeReqC) (hu : ufWire rangeReqSchema c.uf) (h1 : c.key.length < 2 ^ 64) (h2 : c.rangeEnd.length < 2 ^ 64) :
    rangeReqDecodeC (rangeReqEnc c) = some c := by
  rw [rangeReqDecodeC, rangeReqDecodeInto, rangeReqEnc, Wire.decode_encode (rangeReqRecs_ok c h1 h2) hu]
  simp only [Option.map_some, Option.some.injEq, rangeReqMerge, rangeReqRecs, List.foldl_append,
    foldl_rangeReq_key, foldl_rangeReq_rangeEnd, foldl_rangeReq_limit, foldl_rangeReq_revision, foldl_rangeReq_sortOrder, foldl_rangeReq_sortTarget, foldl_rangeReq_serializable, foldl_rangeReq_keysOnly, foldl_rangeReq_countOnly, foldl_rangeReq_minModRevision, foldl_rangeReq_maxModRevision, foldl_rangeReq_minCreateRevision, foldl_rangeReq_maxCreateRevision]
  rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩
  simp only [rangeReqEmpty, List.nil_append, Bool.or_false]
  congr 1 <;> first | rfl | exact rangeReq_ite_nil _ | exact rangeReq_ite_z64 _ | exact rangeReq_ite_z32 _

/-- What `rangeReqStep` leaves is a suffix of its input. -/
theorem rangeReqStep_drop {c c' : RangeReqC} {num wt : Nat} {bs r : List w8}
    (h : rangeReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold rangeReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop (v := p.1) (by rw [hk]),
        Nat.le_of_lt (Wire.readKnown_suffix (v := p.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_rangeReq (num wt : Nat) :
    Wire.known rangeReqSchema num wt = true ↔ ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 8 ∨ num = 9 ∨ num = 10 ∨ num = 11 ∨ num = 12 ∨ num = 13) ∧ wt = 0) := by
  simp only [Wire.known, rangeReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  -- each side split into its cases and the variables substituted (one `omega` over all 13 fields'
  -- disjunctions took minutes)
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩) <;> decide

/-! ## `rangeReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem rangeReqStep_len (c : RangeReqC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    rangeReqStep c num 2 bs =
      (Wire.readLen bs).map fun p => (rangeReqApplyK c (num, .len p.1), p.2) := by
  unfold rangeReqStep
  have : Wire.known rangeReqSchema num 2 = true := (known_rangeReq num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem rangeReqStep_var (c : RangeReqC) (num : Nat) (hn : num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 8 ∨ num = 9 ∨ num = 10 ∨ num = 11 ∨ num = 12 ∨ num = 13)
    (bs : List w8) :
    rangeReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (rangeReqApplyK c (num, .varint p.1), p.2) := by
  unfold rangeReqStep
  have : Wire.known rangeReqSchema num 0 = true := (known_rangeReq num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem rangeReqStep_unknown (c : RangeReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 8 ∨ num = 9 ∨ num = 10 ∨ num = 11 ∨ num = 12 ∨ num = 13) ∧ wt = 0))) :
    rangeReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold rangeReqStep
  have : Wire.known rangeReqSchema num wt = false := by
    cases hk : Wire.known rangeReqSchema num wt
    · rfl
    · exact absurd ((known_rangeReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (an enum's
re-encoding can be twice its varint: `rangeReq_sextSize_le`). -/
theorem rangeReqStep_size {c c1 : RangeReqC} {num wt : Nat} {r r1 : List w8}
    (h : rangeReqStep c num wt r = some (c1, r1)) :
    rangeReqSize c1 + 2 * r1.length ≤ rangeReqSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 7 ∨ num = 8 ∨ num = 9 ∨ num = 10 ∨ num = 11 ∨ num = 12 ∨ num = 13) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [rangeReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hb := lenSize_le (r0.take m)
        simp only [List.length_take, List.length_drop] at hb ⊢
        have : min m r0.length = m := by omega
        rw [this] at hb
        rcases hn with rfl | rfl <;> simp only [rangeReqApplyK, rangeReqSize] <;> omega
    · rw [rangeReqStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hpx := varintSize_pos1 x
        have h64 := varSize_ofNat_le x hx
        have h32 := rangeReq_sextSize_le x
        have hbo := rangeReqBoolSize_le (decide (x ≠ 0))
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rangeReqApplyK, rangeReqSize] <;> omega
  · rw [rangeReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [rangeReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `RangeRequest`**: its size grows by at most twice the input's length. -/
theorem rangeReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : RangeReqC), bs.length ≤ n →
    rangeReqDecodeInto c bs = some c' → rangeReqSize c' ≤ rangeReqSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [rangeReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [rangeReqDecodeInto_nil] at h
      cases h; simp
    rw [rangeReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : rangeReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := rangeReqStep_size hst
        have hsuf := (rangeReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem rangeReqSize_empty : rangeReqSize rangeReqEmpty = 0 := by decide

/-- **`proto.Unmarshal`'s `RangeRequest` is no bigger than twice its bytes.** -/
theorem rangeReqDecodeC_size {bs : List w8} {c : RangeReqC} (h : rangeReqDecodeC bs = some c) :
    rangeReqSize c ≤ 2 * bs.length := by
  have := rangeReqDecodeInto_size bs.length bs rangeReqEmpty c (Nat.le_refl _) h
  rw [rangeReqSize_empty] at this
  omega

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def rangeReqMergeC (c src : RangeReqC) : RangeReqC :=
  ⟨if src.key = [] then c.key else src.key, if src.rangeEnd = [] then c.rangeEnd else src.rangeEnd, if src.limit = 0 then c.limit else src.limit, if src.revision = 0 then c.revision else src.revision, if src.sortOrder = 0 then c.sortOrder else src.sortOrder, if src.sortTarget = 0 then c.sortTarget else src.sortTarget, src.serializable || c.serializable, src.keysOnly || c.keysOnly, src.countOnly || c.countOnly, if src.minModRevision = 0 then c.minModRevision else src.minModRevision, if src.maxModRevision = 0 then c.maxModRevision else src.maxModRevision, if src.minCreateRevision = 0 then c.minCreateRevision else src.minCreateRevision, if src.maxCreateRevision = 0 then c.maxCreateRevision else src.maxCreateRevision, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `RangeRequest{}`) holds exactly `src`. -/
theorem rangeReqMergeC_empty (src : RangeReqC) : rangeReqMergeC rangeReqEmpty src = src := by
  rcases src with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩
  simp only [rangeReqMergeC, rangeReqEmpty, Bool.or_false, List.nil_append]
  congr 1 <;> first | rfl | exact rangeReq_ite_nil _ | exact rangeReq_ite_z64 _ | exact rangeReq_ite_z32 _

end EtcdPb
end EtcdGrove
end Perennial
