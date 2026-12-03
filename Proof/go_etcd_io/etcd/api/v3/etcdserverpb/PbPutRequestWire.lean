/-
**The wire format of an `etcdserverpb.PutRequest`** (#37 S4.1, 2026-12-03): its wire content, the bytes
protobuf-go writes for it, protobuf's size formula and what `proto.Unmarshal` makes of bytes, as
transparent Lean functions over `Wire.lean`, with the round trip. Pure (no Go type); the message type
over them is `PbPutRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message PutRequest {
      bytes key = 1;  bytes value = 2;  int64 lease = 3;
      bool prev_kv = 4;  bool ignore_value = 5;  bool ignore_lease = 6;
    }

proto3 fields have no presence: protobuf-go writes a field iff it is not its zero value (`bytes` iff
non-empty: a nil and an empty slice are written alike, nothing), in number order, then the unknown
fields verbatim (`internal/impl/codec_gen.go`'s `appendBytesNoZero`, `appendInt64NoZero`,
`appendBoolNoZero`; `encode.go:220-224`); `int64` as its 64-bit two's complement varint, `bool` as `1`.
The decoder writes each known record into the message, the last one winning (`consumeBytesNoZero`:
a copy, nil if empty; `consumeInt64NoZero`: the varint's low 64 bits; `consumeBoolNoZero`: `v ≠ 0`),
and keeps every other record in the unknown fields. So the wire content is the six values and the
unknown fields' bytes: two contents with the same values marshal alike, whatever their slices' nil-ness.
-/
module

public import Proof.google_golang_org.protobuf.proto.WireRead
public import Proof.google_golang_org.protobuf.proto.WireSize
public import Proof.google_golang_org.protobuf.proto.PbSchemaEtcd

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content and its encoding -/

/-- **A `PutRequest`'s wire content**: the six fields' values and the unknown fields' bytes. -/
structure PutReqC where
  key : List w8
  value : List w8
  lease : w64
  prevKv : Bool
  ignoreValue : Bool
  ignoreLease : Bool
  uf : List w8

/-- **What a `PutRequest`'s getters read** (its model: the content without the unknown fields). -/
structure PutReqM where
  key : List w8
  value : List w8
  lease : w64
  prevKv : Bool
  ignoreValue : Bool
  ignoreLease : Bool

/-- The model of a content. -/
def PutReqC.model (c : PutReqC) : PutReqM :=
  ⟨c.key, c.value, c.lease, c.prevKv, c.ignoreValue, c.ignoreLease⟩

/-- A proto3 `bytes` field numbered `num`: its record iff non-empty. -/
def lenF (num : Nat) (bs : List w8) : List (Nat × Wire.FVal) :=
  if bs = [] then [] else [(num, .len bs)]

/-- A proto3 varint field numbered `num` of value `v`: its record iff non-zero. -/
def varF (num : Nat) (v : Nat) : List (Nat × Wire.FVal) :=
  if v = 0 then [] else [(num, .varint v)]

/-- A proto3 `bool` field numbered `num`: its record (`1`) iff true. -/
def boolF (num : Nat) (b : Bool) : List (Nat × Wire.FVal) :=
  if b then [(num, .varint 1)] else []

/-- A `PutRequest`'s fields as `Wire.lean`'s records, in number order. -/
def putReqRecs (c : PutReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.key ++ lenF 2 c.value ++ varF 3 (uint.nat c.lease) ++ boolF 4 c.prevKv ++
    boolF 5 c.ignoreValue ++ boolF 6 c.ignoreLease

/-- **The bytes protobuf-go writes for a `PutRequest` holding `c`** (see the file header). -/
def putReqEnc (c : PutReqC) : List w8 := Wire.encode (putReqRecs c) c.uf

/-- A proto3 `bytes` field's size. -/
def lenSize (bs : List w8) : Nat := if bs = [] then 0 else 1 + varintSize bs.length + bs.length

/-- **protobuf's size of a `PutRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def putReqSize (c : PutReqC) : Nat :=
  lenSize c.key + lenSize c.value +
  (if c.lease = 0 then 0 else 1 + varintSize (uint.nat c.lease)) +
  (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) + (if c.ignoreLease then 2 else 0) +
  c.uf.length

/-! ## The encoding's length -/

theorem length_le_lenSize (bs : List w8) : bs.length ≤ lenSize bs := by
  unfold lenSize; split
  · simp_all
  · omega

theorem putReqSize_key_le (c : PutReqC) : c.key.length ≤ putReqSize c := by
  have := length_le_lenSize c.key; unfold putReqSize; omega

theorem putReqSize_value_le (c : PutReqC) : c.value.length ≤ putReqSize c := by
  have := length_le_lenSize c.value; unfold putReqSize; omega

theorem lenF_length (num : Nat) (h : num * 8 + 2 < 128) (bs : List w8) :
    (Wire.encFields (lenF num bs)).length = lenSize bs := by
  unfold lenF lenSize
  split
  · rfl
  · simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, Wire.tag_length_small _ _ h,
      varintSize]
    omega

theorem varF_length (num : Nat) (h : num * 8 < 128) (v : Nat) :
    (Wire.encFields (varF num v)).length = if v = 0 then 0 else 1 + varintSize v := by
  unfold varF
  split
  · rfl
  · simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small _ _ (show num * 8 + 0 < 128 by omega), varintSize]

theorem boolF_length (num : Nat) (h : num * 8 < 128) (b : Bool) :
    (Wire.encFields (boolF num b)).length = if b then 2 else 0 := by
  unfold boolF
  cases b
  · rfl
  · simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small _ _ (show num * 8 + 0 < 128 by omega), Wire.varintEnc_lt128]

theorem uint_nat_eq_zero (x : w64) : (uint.nat x = 0) ↔ x = 0 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simpa [uint.nat] using h
  · intro h; subst h; rfl

/-- **The encoding's length is the size.** -/
theorem putReqEnc_length (c : PutReqC) : (putReqEnc c).length = putReqSize c := by
  unfold putReqEnc putReqRecs putReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), varF_length 3 (by decide),
    boolF_length 4 (by decide), boolF_length 5 (by decide), boolF_length 6 (by decide)]
  have : (uint.nat c.lease = 0) ↔ c.lease = 0 := uint_nat_eq_zero c.lease
  by_cases hl : c.lease = 0
  · simp [hl]
  · simp only [hl, show ¬ uint.nat c.lease = 0 from fun h => hl (this.1 h), ite_false]

/-- **`putReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem putReqEnc_unfold (c : PutReqC) :
    putReqEnc c =
      (if c.key = [] then [] else Wire.tag 1 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.value = [] then [] else Wire.tag 2 2 ++ (varintEnc c.value.length ++ c.value)) ++
      (if c.lease = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.lease)) ++
      (if c.prevKv then Wire.tag 4 0 ++ varintEnc 1 else []) ++
      (if c.ignoreValue then Wire.tag 5 0 ++ varintEnc 1 else []) ++
      (if c.ignoreLease then Wire.tag 6 0 ++ varintEnc 1 else []) ++ c.uf := by
  have hx : (uint.nat c.lease = 0) ↔ c.lease = 0 := uint_nat_eq_zero c.lease
  unfold putReqEnc putReqRecs Wire.encode
  simp only [Wire.encFields_append, List.append_assoc]
  unfold lenF varF boolF
  by_cases h1 : c.key = [] <;> by_cases h2 : c.value = [] <;>
    cases c.prevKv <;> cases c.ignoreValue <;> cases c.ignoreLease <;>
    simp [h1, h2, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s six known cases; the
decoder yields only records the schema declares, so every other record is left unchanged). -/
def putReqApplyK (c : PutReqC) (p : Nat × Wire.FVal) : PutReqC :=
  match p with
  | (1, .len bs) => { c with key := bs }
  | (2, .len bs) => { c with value := bs }
  | (3, .varint n) => { c with lease := BitVec.ofNat 64 n }
  | (4, .varint n) => { c with prevKv := decide (n ≠ 0) }
  | (5, .varint n) => { c with ignoreValue := decide (n ≠ 0) }
  | (6, .varint n) => { c with ignoreLease := decide (n ≠ 0) }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def putReqMerge (c : PutReqC) (p : List (Nat × Wire.FVal) × List w8) : PutReqC :=
  { p.1.foldl putReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `PutRequest` holding `c`** (protobuf-go's `unmarshalPointer`, merging), or
`none` where it errs. -/
def putReqDecodeInto (c : PutReqC) (bs : List w8) : Option PutReqC :=
  (Wire.decode putReqSchema bs).map (putReqMerge c)

/-- The empty `PutRequest` (`PutRequest{}`). -/
def putReqEmpty : PutReqC := ⟨[], [], 0, false, false, false, []⟩

/-- **`proto.Unmarshal` into a `PutRequest`**: what it then holds exactly, or `none` where it returns
an error. -/
def putReqDecodeC (bs : List w8) : Option PutReqC := putReqDecodeInto putReqEmpty bs

/-- **What `proto.Unmarshal` of `bs` reads through the getters** (the model's `wire`). -/
def putReqDecode (bs : List w8) : Option PutReqM := (putReqDecodeC bs).map PutReqC.model

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`): a
known one written into the content, any other one skipped and kept in the unknown fields (its tag
re-encoded); the content after it and the input after the value. -/
def putReqStep (c : PutReqC) (num wt : Nat) (bs : List w8) : Option (PutReqC × List w8) :=
  if Wire.known putReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (putReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem putReqApplyK_uf (c : PutReqC) (p : Nat × Wire.FVal) : (putReqApplyK c p).uf = c.uf := by
  unfold putReqApplyK; split <;> rfl

theorem foldl_putReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : PutReqC) (u : List w8),
    ks.foldl putReqApplyK { c with uf := u } = { ks.foldl putReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : putReqApplyK { c with uf := u } p = { putReqApplyK c p with uf := u } := by
      unfold putReqApplyK; split <;> rfl
    rw [this, ih]

theorem putReqDecodeInto_nil (c : PutReqC) : putReqDecodeInto c [] = some c := by
  simp [putReqDecodeInto, Wire.decode_nil, putReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem putReqDecodeInto_step (c : PutReqC) (bs : List w8) (hne : bs ≠ []) :
    putReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match putReqStep c num wt r with
          | none => none
          | some (c', r') => putReqDecodeInto c' r' := by
  unfold putReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold putReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, putReqMerge, List.foldl_cons, putReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, putReqMerge, foldl_putReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem putReqDecodeC_uf {bs : List w8} {c : PutReqC} (h : putReqDecodeC bs = some c) :
    ufWire putReqSchema c.uf := by
  unfold putReqDecodeC putReqDecodeInto at h
  cases hd : Wire.decode putReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [putReqMerge, putReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/

theorem lenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known putReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk putReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem varF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known putReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk putReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem boolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known putReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk putReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem putReqRecs_ok (c : PutReqC) (hk : c.key.length < 2 ^ 64) (hv : c.value.length < 2 ^ 64) :
    ∀ p ∈ putReqRecs c, Wire.RecOk putReqSchema p := by
  intro p hp
  simp only [putReqRecs, List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · exact lenF_ok 1 (by decide) (by decide) (by decide) _ hk p hp
  · exact lenF_ok 2 (by decide) (by decide) (by decide) _ hv p hp
  · exact varF_ok 3 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact boolF_ok 4 (by decide) (by decide) (by decide) _ p hp
  · exact boolF_ok 5 (by decide) (by decide) (by decide) _ p hp
  · exact boolF_ok 6 (by decide) (by decide) (by decide) _ p hp

theorem foldl_lenF1 (c : PutReqC) (bs : List w8) :
    (lenF 1 bs).foldl putReqApplyK c = if bs = [] then c else { c with key := bs } := by
  unfold lenF; split <;> rfl

theorem foldl_lenF2 (c : PutReqC) (bs : List w8) :
    (lenF 2 bs).foldl putReqApplyK c = if bs = [] then c else { c with value := bs } := by
  unfold lenF; split <;> rfl

theorem foldl_varF3 (c : PutReqC) (x : w64) :
    (varF 3 (uint.nat x)).foldl putReqApplyK c = if x = 0 then c else { c with lease := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, putReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

theorem foldl_boolF4 (c : PutReqC) (b : Bool) :
    (boolF 4 b).foldl putReqApplyK c = if b then { c with prevKv := true } else c := by
  unfold boolF; cases b <;> rfl

theorem foldl_boolF5 (c : PutReqC) (b : Bool) :
    (boolF 5 b).foldl putReqApplyK c = if b then { c with ignoreValue := true } else c := by
  unfold boolF; cases b <;> rfl

theorem foldl_boolF6 (c : PutReqC) (b : Bool) :
    (boolF 6 b).foldl putReqApplyK c = if b then { c with ignoreLease := true } else c := by
  unfold boolF; cases b <;> rfl

/-- **`proto.Unmarshal` decodes a `PutRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem putReqDecodeC_enc (c : PutReqC) (hu : ufWire putReqSchema c.uf)
    (hk : c.key.length < 2 ^ 64) (hv : c.value.length < 2 ^ 64) :
    putReqDecodeC (putReqEnc c) = some c := by
  rw [putReqDecodeC, putReqDecodeInto, putReqEnc, Wire.decode_encode (putReqRecs_ok c hk hv) hu]
  simp only [Option.map_some, Option.some.injEq, putReqMerge, putReqRecs, List.foldl_append,
    foldl_lenF1, foldl_lenF2, foldl_varF3, foldl_boolF4, foldl_boolF5, foldl_boolF6]
  rcases c with ⟨k, v, x, b1, b2, b3, u⟩
  simp only [putReqEmpty, List.nil_append]
  by_cases h1 : k = [] <;> by_cases h2 : v = [] <;> by_cases h3 : x = 0 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> simp_all

/-- What `putReqStep` leaves is a suffix of its input. -/
theorem putReqStep_drop {c c' : PutReqC} {num wt : Nat} {bs r : List w8}
    (h : putReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold putReqStep at h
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

theorem known_putReq (num wt : Nat) :
    Wire.known putReqSchema num wt = true ↔
      ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6) ∧ wt = 0) := by
  simp only [Wire.known, putReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `putReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem putReqStep_len (c : PutReqC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    putReqStep c num 2 bs =
      (Wire.readLen bs).map fun p => (putReqApplyK c (num, .len p.1), p.2) := by
  unfold putReqStep
  have : Wire.known putReqSchema num 2 = true := (known_putReq num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem putReqStep_var (c : PutReqC) (num : Nat) (hn : num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6)
    (bs : List w8) :
    putReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (putReqApplyK c (num, .varint p.1), p.2) := by
  unfold putReqStep
  have : Wire.known putReqSchema num 0 = true := (known_putReq num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem putReqStep_unknown (c : PutReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6) ∧ wt = 0))) :
    putReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold putReqStep
  have : Wire.known putReqSchema num wt = false := by
    cases hk : Wire.known putReqSchema num wt
    · rfl
    · exact absurd ((known_putReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

theorem lenSize_le (bs : List w8) : lenSize bs ≤ 1 + varintSize bs.length + bs.length := by
  unfold lenSize; split <;> omega

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem putReqStep_size {c c1 : PutReqC} {num wt : Nat} {r r1 : List w8}
    (h : putReqStep c num wt r = some (c1, r1)) :
    putReqSize c1 + r1.length ≤ putReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 6) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [putReqStep_len c num hn] at h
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
        rcases hn with rfl | rfl <;> simp only [putReqApplyK, putReqSize] <;> omega
    · rw [putReqStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hpx := varintSize_pos1 x
        have hu : uint.nat (BitVec.ofNat 64 x) = x := by
          simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
        rcases hn with rfl | rfl | rfl | rfl <;> simp only [putReqApplyK, putReqSize, hu] <;>
          (repeat' split) <;> omega
  · rw [putReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [putReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `PutRequest`**: its size grows by at most the input's length. -/
theorem putReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : PutReqC), bs.length ≤ n →
    putReqDecodeInto c bs = some c' → putReqSize c' ≤ putReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [putReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [putReqDecodeInto_nil] at h
      cases h; simp
    rw [putReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : putReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := putReqStep_size hst
        have hsuf := (putReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `PutRequest` is no bigger than its bytes.** -/
theorem putReqDecodeC_size {bs : List w8} {c : PutReqC} (h : putReqDecodeC bs = some c) :
    putReqSize c ≤ bs.length := by
  have := putReqDecodeInto_size bs.length bs putReqEmpty c (Nat.le_refl _) h
  simpa [putReqSize, putReqEmpty, lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def putReqMergeC (c src : PutReqC) : PutReqC :=
  ⟨if src.key = [] then c.key else src.key, if src.value = [] then c.value else src.value,
    if src.lease = 0 then c.lease else src.lease, src.prevKv || c.prevKv,
    src.ignoreValue || c.ignoreValue, src.ignoreLease || c.ignoreLease, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `PutRequest{}`) holds exactly `src`. -/
theorem putReqMergeC_empty (src : PutReqC) : putReqMergeC putReqEmpty src = src := by
  rcases src with ⟨k, v, x, b1, b2, b3, u⟩
  simp only [putReqMergeC, putReqEmpty, Bool.or_false, List.nil_append]
  congr 1
  · split <;> simp_all
  · split <;> simp_all
  · split <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
