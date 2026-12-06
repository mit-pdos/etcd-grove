/-
**The wire format of an `etcdserverpb.Compare`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbCompare.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message Compare {
      CompareResult result = 1;  CompareTarget target = 2;  bytes key = 3;
      oneof target_union { int64 version = 4;  int64 create_revision = 5;  int64 mod_revision = 6;
                           bytes value = 7;  int64 lease = 8; }
      bytes range_end = 64;
    }

As `PutRequest`'s (`PbPutRequestWire.lean`'s header): a field written iff not its zero value, in number
order, then the unknown fields verbatim; `int64` as its 64-bit two's complement varint, an `int32` enum sign-extended to 64 bits
(`W64 (sint.Z t)`, as raft's `Entry.Type`), `bool` as `1`;
the decoder writes each known record, the last one winning (an enum truncated to 32 bits, `int32(v)`),
and keeps every other record in the unknown fields. Every proof here is linear in the field list (per-field
lemmas composed), not a case split over the fields' zero-ness; an enum's re-encoding can be
twice its record's varint (a 5-byte varint of a value at or above `2^31` re-encodes in 10), so the decoded
size bound is `cmpSize c ≤ 2 * bs.length`, what `PbCodecOk` asks.

**The oneof** (`target_union`; the batch's oneof shape, `notes/decisions.md`, "stage S4.3 batch C"): the
content holds which member is set, with its value (`targetUnion : Option CmpTU`, `none` for an unset
oneof). A set member is written whatever its value (a zero `version`, an empty `value`: presence is the
member, not the value), after every field outside the oneof (protobuf-go's `marshal oneofs last`,
`internal/impl/codec_message.go` 177-184: `range_end = 64` before `version = 4`); the decoder sets the
oneof to the record's member, the last record of any member winning (`cmpApplyK`), and a merge copies
`src`'s member if set (`Option.or`). `range_end`'s tag (field 64) is two bytes (`cmpLenSize64`).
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

/-- **The member of `Compare`'s oneof `target_union` that is set**, with its value. -/
inductive CmpTU where
  | version (v : w64)
  | createRevision (v : w64)
  | modRevision (v : w64)
  | value (bs : List w8)
  | lease (v : w64)

/-- **A `Compare`'s wire content**: its fields' values, its oneof's member, and the unknown fields' bytes. -/
structure CmpC where
  result : w32
  target : w32
  key : List w8
  rangeEnd : List w8
  targetUnion : Option CmpTU
  uf : List w8

/-- The oneof's record, if a member is set (whatever its value). -/
def cmpTURecs : Option CmpTU → List (Nat × Wire.FVal)
  | none => []
  | some (.version v) => [(4, .varint (uint.nat v))]
  | some (.createRevision v) => [(5, .varint (uint.nat v))]
  | some (.modRevision v) => [(6, .varint (uint.nat v))]
  | some (.value bs) => [(7, .len bs)]
  | some (.lease v) => [(8, .varint (uint.nat v))]

/-- The oneof's bytes, as the generated `PbModelAppend` writes them. -/
def cmpTUEnc : Option CmpTU → List w8
  | none => []
  | some (.version v) => Wire.tag 4 0 ++ varintEnc (uint.nat v)
  | some (.createRevision v) => Wire.tag 5 0 ++ varintEnc (uint.nat v)
  | some (.modRevision v) => Wire.tag 6 0 ++ varintEnc (uint.nat v)
  | some (.value bs) => Wire.tag 7 2 ++ (varintEnc bs.length ++ bs)
  | some (.lease v) => Wire.tag 8 0 ++ varintEnc (uint.nat v)

/-- The oneof's size (the generated `PbModelSize`'s `switch`). -/
def cmpTUSize : Option CmpTU → Nat
  | none => 0
  | some (.version v) => 1 + varintSize (uint.nat v)
  | some (.createRevision v) => 1 + varintSize (uint.nat v)
  | some (.modRevision v) => 1 + varintSize (uint.nat v)
  | some (.value bs) => 1 + varintSize bs.length + bs.length
  | some (.lease v) => 1 + varintSize (uint.nat v)

/-- The oneof's bytes fit (a `value`'s length is below `2^64`). -/
def cmpTUOk : Option CmpTU → Prop
  | some (.value bs) => bs.length < 2 ^ 64
  | _ => True

/-- A `bytes` field numbered 16 or more: its tag is two bytes. -/
def cmpLenSize64 (bs : List w8) : Nat := if bs = [] then 0 else 2 + varintSize bs.length + bs.length

/-- A `Compare`'s fields as `Wire.lean`'s records, in number order. -/
def cmpRecs (c : CmpC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat (W64 (sint.Z c.result))) ++ varF 2 (uint.nat (W64 (sint.Z c.target))) ++ lenF 3 c.key ++ lenF 64 c.rangeEnd ++ cmpTURecs c.targetUnion

/-- **The bytes protobuf-go writes for a `Compare` holding `c`.** -/
def cmpEnc (c : CmpC) : List w8 := Wire.encode (cmpRecs c) c.uf

/-- **protobuf's size of a `Compare`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def cmpSize (c : CmpC) : Nat :=
  varSize (W64 (sint.Z c.result)) + varSize (W64 (sint.Z c.target)) + lenSize c.key + cmpLenSize64 c.rangeEnd + cmpTUSize c.targetUnion + c.uf.length

/-! ## `int32` enums (as raft's `Entry.Type`: `PbWireRaft.lean`, `PbEntryDecSize.lean`) -/

theorem cmp_sext_eq_zero (t : w32) : (W64 (sint.Z t) = 0) ↔ t = 0 := by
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

theorem cmp_ofNat_sext (t : w32) : BitVec.ofNat 32 (uint.nat (W64 (sint.Z t))) = t := by
  have hi := BitVec.toInt_eq_toNat_cond t
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat, uint.Z, sint.Z, W64, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split at hi <;> omega

theorem cmp_varintSize_two_pow_31 : varintSize (2 ^ 31) = 5 := by
  simp only [varintSize]
  rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_lt128 (by decide)]
  rfl

theorem cmp_varintSize_lt_two_pow_64 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 := by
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
theorem cmp_enumSize_le (x : Nat) :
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
    rw [cmp_varintSize_two_pow_31] at h5
    have h10 := cmp_varintSize_lt_two_pow_64 (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat
      (by simp only [uint.Z]; have := (W64 (sint.Z (BitVec.ofNat 32 x : w32))).isLt; omega)
    omega

theorem cmp_sextSize_le (x : Nat) :
    varSize (W64 (sint.Z (BitVec.ofNat 32 x : w32))) ≤ 1 + 2 * varintSize x := by
  have h := cmp_enumSize_le x
  unfold varSize
  split
  · omega
  · have : uint.nat (W64 (sint.Z (BitVec.ofNat 32 x : w32))) =
        (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat := rfl
    rw [this]; omega

/-! ## Per-field lemmas (the proofs below compose them, linearly in the field list) -/

theorem cmp_encFields_lenF (num : Nat) (bs : List w8) :
    Wire.encFields (lenF num bs) = if bs = [] then [] else Wire.tag num 2 ++ (varintEnc bs.length ++ bs) := by
  unfold lenF
  by_cases h : bs = []
  · simp [h, Wire.encFields]
  · rw [if_neg h, if_neg h]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem cmp_encFields_varF (num : Nat) (x : w64) :
    Wire.encFields (varF num (uint.nat x)) = if x = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat x) := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; simp [Wire.encFields]
  · rw [if_neg hx, if_neg (fun h => hx ((uint_nat_eq_zero x).1 h))]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem cmp_encFields_boolF (num : Nat) (b : Bool) :
    Wire.encFields (boolF num b) = if b then Wire.tag num 0 ++ varintEnc 1 else [] := by
  unfold boolF
  cases b <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem cmp_ite_nil (bs : List w8) : (if bs = [] then ([] : List w8) else bs) = bs := by
  by_cases h : bs = [] <;> simp [h]

theorem cmp_ite_z64 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem cmp_ite_z32 (x : w32) : (if x = 0 then (0 : w32) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem cmp_tag64_length : (Wire.tag 64 2).length = 2 := by
  simp only [Wire.tag]
  rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_lt128 (by decide)]
  rfl

theorem cmp_varintSize_514 : varintSize (64 * 8 + 2) = 2 := cmp_tag64_length

theorem cmp_lenF_length64 (bs : List w8) : (Wire.encFields (lenF 64 bs)).length = cmpLenSize64 bs := by
  unfold lenF cmpLenSize64
  split
  · rfl
  · simp only [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, List.length_append,
      cmp_tag64_length, List.append_nil]
    simp only [varintSize]
    omega

theorem length_le_cmpLenSize64 (bs : List w8) : bs.length ≤ cmpLenSize64 bs := by
  unfold cmpLenSize64; split
  · rename_i h; subst h; simp
  · omega

theorem cmp_encFields_tu (t : Option CmpTU) : Wire.encFields (cmpTURecs t) = cmpTUEnc t := by
  rcases t with _ | (v | v | v | bs | v) <;>
    simp [cmpTURecs, cmpTUEnc, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem cmpTUEnc_length (t : Option CmpTU) : (cmpTUEnc t).length = cmpTUSize t := by
  rcases t with _ | (v | v | v | bs | v) <;>
    simp [cmpTUEnc, cmpTUSize, Wire.tag_length_small _ _ (by decide : 4 * 8 + 0 < 128),
      Wire.tag_length_small _ _ (by decide : 5 * 8 + 0 < 128), Wire.tag_length_small _ _ (by decide : 6 * 8 + 0 < 128),
      Wire.tag_length_small _ _ (by decide : 7 * 8 + 2 < 128), Wire.tag_length_small _ _ (by decide : 8 * 8 + 0 < 128),
      varintSize] <;> omega

theorem length_le_cmpTUSize (bs : List w8) : bs.length ≤ cmpTUSize (some (.value bs)) := by
  simp only [cmpTUSize]; omega

/-! ## The encoding's length -/

theorem cmpSize_key_le (c : CmpC) : c.key.length ≤ cmpSize c := by
  have := length_le_lenSize c.key; unfold cmpSize; omega

theorem cmpSize_rangeEnd_le (c : CmpC) : c.rangeEnd.length ≤ cmpSize c := by
  have := length_le_cmpLenSize64 c.rangeEnd; unfold cmpSize; omega

theorem cmpSize_tu_ok (c : CmpC) (h : cmpSize c < 2 ^ 64) : cmpTUOk c.targetUnion := by
  unfold cmpSize at h
  rcases ht : c.targetUnion with _ | (v | v | v | bs | v) <;> simp only [cmpTUOk]
  rw [ht] at h
  have := length_le_cmpTUSize bs
  omega

/-- **The encoding's length is the size** (field by field). -/
theorem cmpEnc_length (c : CmpC) : (cmpEnc c).length = cmpSize c := by
  unfold cmpEnc cmpRecs cmpSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), varF_length' 2 (by decide), lenF_length 3 (by decide), cmp_lenF_length64,
    cmp_encFields_tu, cmpTUEnc_length]

/-- **`cmpEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem cmpEnc_unfold (c : CmpC) :
    cmpEnc c =
      (if W64 (sint.Z c.result) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z c.result)))) ++
      (if W64 (sint.Z c.target) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z c.target)))) ++
      (if c.key = [] then [] else Wire.tag 3 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.rangeEnd = [] then [] else Wire.tag 64 2 ++ (varintEnc c.rangeEnd.length ++ c.rangeEnd)) ++
      cmpTUEnc c.targetUnion ++ c.uf := by
  unfold cmpEnc cmpRecs Wire.encode
  simp only [Wire.encFields_append, cmp_encFields_lenF, cmp_encFields_varF, cmp_encFields_boolF, cmp_encFields_tu]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def cmpApplyK (c : CmpC) (p : Nat × Wire.FVal) : CmpC :=
  match p with
  | (1, .varint n) => { c with result := BitVec.ofNat 32 n }
  | (2, .varint n) => { c with target := BitVec.ofNat 32 n }
  | (3, .len bs) => { c with key := bs }
  | (4, .varint n) => { c with targetUnion := some (.version (BitVec.ofNat 64 n)) }
  | (5, .varint n) => { c with targetUnion := some (.createRevision (BitVec.ofNat 64 n)) }
  | (6, .varint n) => { c with targetUnion := some (.modRevision (BitVec.ofNat 64 n)) }
  | (7, .len bs) => { c with targetUnion := some (.value bs) }
  | (8, .varint n) => { c with targetUnion := some (.lease (BitVec.ofNat 64 n)) }
  | (64, .len bs) => { c with rangeEnd := bs }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def cmpMerge (c : CmpC) (p : List (Nat × Wire.FVal) × List w8) : CmpC :=
  { p.1.foldl cmpApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `Compare` holding `c`** (merging), or `none` where it errs. -/
def cmpDecodeInto (c : CmpC) (bs : List w8) : Option CmpC :=
  (Wire.decode cmpSchema bs).map (cmpMerge c)

/-- The empty `Compare` (`Compare{}`). -/
def cmpEmpty : CmpC := ⟨0, 0, [], [], none, []⟩

/-- **`proto.Unmarshal` into a `Compare`**: what it then holds exactly, or `none` where it returns an
error. -/
def cmpDecodeC (bs : List w8) : Option CmpC := cmpDecodeInto cmpEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def cmpStep (c : CmpC) (num wt : Nat) (bs : List w8) : Option (CmpC × List w8) :=
  if Wire.known cmpSchema num wt then
    (Wire.readKnown wt bs).map fun p => (cmpApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem cmpApplyK_uf (c : CmpC) (p : Nat × Wire.FVal) : (cmpApplyK c p).uf = c.uf := by
  unfold cmpApplyK; split <;> rfl

theorem foldl_cmpApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : CmpC) (u : List w8),
    ks.foldl cmpApplyK { c with uf := u } = { ks.foldl cmpApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : cmpApplyK { c with uf := u } p = { cmpApplyK c p with uf := u } := by
      unfold cmpApplyK; split <;> rfl
    rw [this, ih]

theorem cmpDecodeInto_nil (c : CmpC) : cmpDecodeInto c [] = some c := by
  simp [cmpDecodeInto, Wire.decode_nil, cmpMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem cmpDecodeInto_step (c : CmpC) (bs : List w8) (hne : bs ≠ []) :
    cmpDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match cmpStep c num wt r with
          | none => none
          | some (c', r') => cmpDecodeInto c' r' := by
  unfold cmpDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold cmpStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, cmpMerge, List.foldl_cons, cmpApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, cmpMerge, foldl_cmpApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem cmpDecodeC_uf {bs : List w8} {c : CmpC} (h : cmpDecodeC bs = some c) :
    ufWire cmpSchema c.uf := by
  unfold cmpDecodeC cmpDecodeInto at h
  cases hd : Wire.decode cmpSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [cmpMerge, cmpEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem cmpLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known cmpSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk cmpSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem cmpVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known cmpSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk cmpSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem cmpBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known cmpSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk cmpSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem cmpTURecs_ok (t : Option CmpTU) (h5 : cmpTUOk t) : ∀ p ∈ cmpTURecs t, Wire.RecOk cmpSchema p := by
  intro p hp
  rcases t with _ | (v | v | v | bs | v) <;> simp only [cmpTURecs, List.mem_singleton, List.not_mem_nil] at hp
  all_goals subst hp
  all_goals refine ⟨by simp only [Wire.FVal.wt]; decide, by simp only [Wire.FVal.wt]; decide,
    by simp only [Wire.FVal.wt]; decide, ?_⟩
  all_goals simp only [Wire.FVal.Fits, uint.nat] at h5 ⊢
  all_goals first | exact h5 | omega

theorem cmpRecs_ok (c : CmpC) (h3 : c.key.length < 2 ^ 64) (h4 : c.rangeEnd.length < 2 ^ 64)
    (h5 : cmpTUOk c.targetUnion) :
    ∀ p ∈ cmpRecs c, Wire.RecOk cmpSchema p := by
  intro p hp
  simp only [cmpRecs, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · exact cmpVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact cmpVarF_ok 2 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact cmpLenF_ok 3 (by decide) (by decide) (by decide) _ h3 p hp
  · exact cmpLenF_ok 64 (by decide) (by decide) (by decide) _ h4 p hp
  · exact cmpTURecs_ok _ h5 p hp

theorem foldl_cmp_result (c : CmpC) (t : w32) :
    (varF 1 (uint.nat (W64 (sint.Z t)))).foldl cmpApplyK c = { c with result := if t = 0 then c.result else t } := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · have h1 : ¬ uint.nat (W64 (sint.Z t)) = 0 := fun h =>
      ht ((cmp_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h))
    rw [if_neg h1, if_neg ht]
    simp only [List.foldl_cons, List.foldl_nil, cmpApplyK, cmp_ofNat_sext]

theorem foldl_cmp_target (c : CmpC) (t : w32) :
    (varF 2 (uint.nat (W64 (sint.Z t)))).foldl cmpApplyK c = { c with target := if t = 0 then c.target else t } := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · have h1 : ¬ uint.nat (W64 (sint.Z t)) = 0 := fun h =>
      ht ((cmp_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h))
    rw [if_neg h1, if_neg ht]
    simp only [List.foldl_cons, List.foldl_nil, cmpApplyK, cmp_ofNat_sext]

theorem foldl_cmp_key (c : CmpC) (bs : List w8) :
    (lenF 3 bs).foldl cmpApplyK c = { c with key := if bs = [] then c.key else bs } := by
  unfold lenF
  by_cases h : bs = []
  · subst h; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem foldl_cmp_rangeEnd (c : CmpC) (bs : List w8) :
    (lenF 64 bs).foldl cmpApplyK c = { c with rangeEnd := if bs = [] then c.rangeEnd else bs } := by
  unfold lenF
  by_cases h : bs = []
  · subst h; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem foldl_cmp_tu (c : CmpC) (t : Option CmpTU) :
    (cmpTURecs t).foldl cmpApplyK c = { c with targetUnion := t.or c.targetUnion } := by
  rcases t with _ | (v | v | v | bs | v) <;> simp [cmpTURecs, cmpApplyK, ofNat_uint]

theorem cmp_or_none (t : Option CmpTU) : t.or none = t := by cases t <;> rfl

/-- **`proto.Unmarshal` decodes a `Compare`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem cmpDecodeC_enc (c : CmpC) (hu : ufWire cmpSchema c.uf) (h3 : c.key.length < 2 ^ 64) (h4 : c.rangeEnd.length < 2 ^ 64)
    (h5 : cmpTUOk c.targetUnion) :
    cmpDecodeC (cmpEnc c) = some c := by
  rw [cmpDecodeC, cmpDecodeInto, cmpEnc, Wire.decode_encode (cmpRecs_ok c h3 h4 h5) hu]
  simp only [Option.map_some, Option.some.injEq, cmpMerge, cmpRecs, List.foldl_append,
    foldl_cmp_result, foldl_cmp_target, foldl_cmp_key, foldl_cmp_rangeEnd, foldl_cmp_tu]
  rcases c with ⟨f1, f2, f3, f4, f5, u⟩
  simp only [cmpEmpty, List.nil_append, Bool.or_false, cmp_or_none]
  congr 1 <;> first | rfl | exact cmp_ite_nil _ | exact cmp_ite_z64 _ | exact cmp_ite_z32 _

/-- What `cmpStep` leaves is a suffix of its input. -/
theorem cmpStep_drop {c c' : CmpC} {num wt : Nat} {bs r : List w8}
    (h : cmpStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold cmpStep at h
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

theorem known_cmp (num wt : Nat) :
    Wire.known cmpSchema num wt = true ↔ ((num = 3 ∨ num = 7 ∨ num = 64) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 8) ∧ wt = 0) := by
  simp only [Wire.known, cmpSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro (⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩) <;> decide

/-! ## `cmpStep` field by field (`PbModelDecodeField`'s cases) -/

theorem cmpStep_len (c : CmpC) (num : Nat) (hn : num = 3 ∨ num = 7 ∨ num = 64) (bs : List w8) :
    cmpStep c num 2 bs =
      (Wire.readLen bs).map fun p => (cmpApplyK c (num, .len p.1), p.2) := by
  unfold cmpStep
  have : Wire.known cmpSchema num 2 = true := (known_cmp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem cmpStep_var (c : CmpC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 8)
    (bs : List w8) :
    cmpStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (cmpApplyK c (num, .varint p.1), p.2) := by
  unfold cmpStep
  have : Wire.known cmpSchema num 0 = true := (known_cmp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem cmpStep_unknown (c : CmpC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 3 ∨ num = 7 ∨ num = 64) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 8) ∧ wt = 0))) :
    cmpStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold cmpStep
  have : Wire.known cmpSchema num wt = false := by
    cases hk : Wire.known cmpSchema num wt
    · rfl
    · exact absurd ((known_cmp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (an enum's
re-encoding can be twice its varint: `cmp_sextSize_le`). -/
theorem cmpStep_size {c c1 : CmpC} {num wt : Nat} {r r1 : List w8}
    (h : cmpStep c num wt r = some (c1, r1)) :
    cmpSize c1 + 2 * r1.length ≤ cmpSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 3 ∨ num = 7 ∨ num = 64) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 4 ∨ num = 5 ∨ num = 6 ∨ num = 8) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [cmpStep_len c num hn] at h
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
        have h514 := cmp_varintSize_514
        have hle64 : cmpLenSize64 (r0.take m) ≤ 2 + varintSize m + m := by
          unfold cmpLenSize64; split <;> (try simp only [List.length_take, this]) <;> omega
        have hle0 : cmpTUSize c.targetUnion ≥ 0 := Nat.zero_le _
        rcases hn with rfl | rfl | rfl <;> simp only [cmpApplyK, cmpSize, cmpTUSize, List.length_take, this] at hle64 h514 ⊢ <;> omega
    · rw [cmpStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hpx := varintSize_pos1 x
        have h64 := varSize_ofNat_le x hx
        have h32 := cmp_sextSize_le x
        have hu : uint.nat (BitVec.ofNat 64 x) = x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cmpApplyK, cmpSize, cmpTUSize, hu] <;> omega
  · rw [cmpStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [cmpSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `Compare`**: its size grows by at most twice the input's length. -/
theorem cmpDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : CmpC), bs.length ≤ n →
    cmpDecodeInto c bs = some c' → cmpSize c' ≤ cmpSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [cmpDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [cmpDecodeInto_nil] at h
      cases h; simp
    rw [cmpDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : cmpStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := cmpStep_size hst
        have hsuf := (cmpStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem cmpSize_empty : cmpSize cmpEmpty = 0 := by decide

/-- **`proto.Unmarshal`'s `Compare` is no bigger than twice its bytes.** -/
theorem cmpDecodeC_size {bs : List w8} {c : CmpC} (h : cmpDecodeC bs = some c) :
    cmpSize c ≤ 2 * bs.length := by
  have := cmpDecodeInto_size bs.length bs cmpEmpty c (Nat.le_refl _) h
  rw [cmpSize_empty] at this
  omega

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s oneof member (if set) replaces `c`'s, `src`'s unknown fields
appended. -/
def cmpMergeC (c src : CmpC) : CmpC :=
  ⟨if src.result = 0 then c.result else src.result, if src.target = 0 then c.target else src.target, if src.key = [] then c.key else src.key, if src.rangeEnd = [] then c.rangeEnd else src.rangeEnd, src.targetUnion.or c.targetUnion, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Compare{}`) holds exactly `src`. -/
theorem cmpMergeC_empty (src : CmpC) : cmpMergeC cmpEmpty src = src := by
  rcases src with ⟨f1, f2, f3, f4, f5, u⟩
  simp only [cmpMergeC, cmpEmpty, Bool.or_false, List.nil_append, cmp_or_none]
  congr 1 <;> first | rfl | exact cmp_ite_nil _ | exact cmp_ite_z64 _ | exact cmp_ite_z32 _

end EtcdPb
end EtcdGrove
end Perennial
