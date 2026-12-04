/-
**The wire format of an `authpb.Permission`** (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbPermission.lean`.

`api/authpb/auth.proto` (proto3):

    message Permission { Type permType = 1;  bytes key = 2;  bytes range_end = 3; }

As `PutRequest`'s (`PbPutRequestWire.lean`'s header): a field written iff not its zero value, in number
order, then the unknown fields verbatim; `int64` as its 64-bit two's complement varint, an `int32` enum sign-extended to 64 bits
(`W64 (sint.Z t)`, as raft's `Entry.Type`), `bool` as `1`;
the decoder writes each known record, the last one winning (an enum truncated to 32 bits, `int32(v)`),
and keeps every other record in the unknown fields. Every proof here is linear in the field list (per-field
lemmas composed), not a case split over the fields' zero-ness (2^13 paths); an enum's re-encoding can be
twice its record's varint (a 5-byte varint of a value at or above `2^31` re-encodes in 10), so the decoded
size bound is `permSize c ≤ 2 * bs.length`, what `PbCodecOk` asks.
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

/-- **A `Permission`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure PermC where
  permType : w32
  key : List w8
  rangeEnd : List w8
  uf : List w8

/-- A `Permission`'s fields as `Wire.lean`'s records, in number order. -/
def permRecs (c : PermC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat (W64 (sint.Z c.permType))) ++ lenF 2 c.key ++ lenF 3 c.rangeEnd

/-- **The bytes protobuf-go writes for a `Permission` holding `c`.** -/
def permEnc (c : PermC) : List w8 := Wire.encode (permRecs c) c.uf

/-- A proto3 `bool` field's size: its tag and a one-byte varint, if set. -/
def permBoolSize (b : Bool) : Nat := if b then 2 else 0

theorem permBoolSize_le (b : Bool) : permBoolSize b ≤ 2 := by
  unfold permBoolSize; split <;> omega

/-- **protobuf's size of a `Permission`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def permSize (c : PermC) : Nat :=
  varSize (W64 (sint.Z c.permType)) + lenSize c.key + lenSize c.rangeEnd + c.uf.length

/-! ## `int32` enums (as raft's `Entry.Type`: `PbWireRaft.lean`, `PbEntryDecSize.lean`) -/

theorem perm_sext_eq_zero (t : w32) : (W64 (sint.Z t) = 0) ↔ t = 0 := by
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

theorem perm_ofNat_sext (t : w32) : BitVec.ofNat 32 (uint.nat (W64 (sint.Z t))) = t := by
  have hi := BitVec.toInt_eq_toNat_cond t
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat, uint.Z, sint.Z, W64, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split at hi <;> omega

theorem perm_varintSize_two_pow_31 : varintSize (2 ^ 31) = 5 := by
  simp only [varintSize]
  rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_lt128 (by decide)]
  rfl

theorem perm_varintSize_lt_two_pow_64 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 := by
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
theorem perm_enumSize_le (x : Nat) :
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
    rw [perm_varintSize_two_pow_31] at h5
    have h10 := perm_varintSize_lt_two_pow_64 (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat
      (by simp only [uint.Z]; have := (W64 (sint.Z (BitVec.ofNat 32 x : w32))).isLt; omega)
    omega

theorem perm_sextSize_le (x : Nat) :
    varSize (W64 (sint.Z (BitVec.ofNat 32 x : w32))) ≤ 1 + 2 * varintSize x := by
  have h := perm_enumSize_le x
  unfold varSize
  split
  · omega
  · have : uint.nat (W64 (sint.Z (BitVec.ofNat 32 x : w32))) =
        (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat := rfl
    rw [this]; omega

/-! ## Per-field lemmas (the proofs below compose them, linearly in the field list) -/

theorem perm_encFields_lenF (num : Nat) (bs : List w8) :
    Wire.encFields (lenF num bs) = if bs = [] then [] else Wire.tag num 2 ++ (varintEnc bs.length ++ bs) := by
  unfold lenF
  by_cases h : bs = []
  · simp [h, Wire.encFields]
  · rw [if_neg h, if_neg h]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem perm_encFields_varF (num : Nat) (x : w64) :
    Wire.encFields (varF num (uint.nat x)) = if x = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat x) := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; simp [Wire.encFields]
  · rw [if_neg hx, if_neg (fun h => hx ((uint_nat_eq_zero x).1 h))]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem perm_encFields_boolF (num : Nat) (b : Bool) :
    Wire.encFields (boolF num b) = if b then Wire.tag num 0 ++ varintEnc 1 else [] := by
  unfold boolF
  cases b <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem perm_ite_nil (bs : List w8) : (if bs = [] then ([] : List w8) else bs) = bs := by
  by_cases h : bs = [] <;> simp [h]

theorem perm_ite_z64 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem perm_ite_z32 (x : w32) : (if x = 0 then (0 : w32) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

/-! ## The encoding's length -/

theorem permSize_key_le (c : PermC) : c.key.length ≤ permSize c := by
  have := length_le_lenSize c.key; unfold permSize; omega

theorem permSize_rangeEnd_le (c : PermC) : c.rangeEnd.length ≤ permSize c := by
  have := length_le_lenSize c.rangeEnd; unfold permSize; omega

/-- **The encoding's length is the size** (field by field). -/
theorem permEnc_length (c : PermC) : (permEnc c).length = permSize c := by
  unfold permEnc permRecs permSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), lenF_length 2 (by decide), lenF_length 3 (by decide)]
  try simp only [permBoolSize]

/-- **`permEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem permEnc_unfold (c : PermC) :
    permEnc c =
      (if W64 (sint.Z c.permType) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z c.permType)))) ++
      (if c.key = [] then [] else Wire.tag 2 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.rangeEnd = [] then [] else Wire.tag 3 2 ++ (varintEnc c.rangeEnd.length ++ c.rangeEnd)) ++ c.uf := by
  unfold permEnc permRecs Wire.encode
  simp only [Wire.encFields_append, perm_encFields_lenF, perm_encFields_varF, perm_encFields_boolF]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def permApplyK (c : PermC) (p : Nat × Wire.FVal) : PermC :=
  match p with
  | (1, .varint n) => { c with permType := BitVec.ofNat 32 n }
  | (2, .len bs) => { c with key := bs }
  | (3, .len bs) => { c with rangeEnd := bs }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def permMerge (c : PermC) (p : List (Nat × Wire.FVal) × List w8) : PermC :=
  { p.1.foldl permApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `Permission` holding `c`** (merging), or `none` where it errs. -/
def permDecodeInto (c : PermC) (bs : List w8) : Option PermC :=
  (Wire.decode permSchema bs).map (permMerge c)

/-- The empty `Permission` (`Permission{}`). -/
def permEmpty : PermC := ⟨0, [], [], []⟩

/-- **`proto.Unmarshal` into a `Permission`**: what it then holds exactly, or `none` where it returns an
error. -/
def permDecodeC (bs : List w8) : Option PermC := permDecodeInto permEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def permStep (c : PermC) (num wt : Nat) (bs : List w8) : Option (PermC × List w8) :=
  if Wire.known permSchema num wt then
    (Wire.readKnown wt bs).map fun p => (permApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem permApplyK_uf (c : PermC) (p : Nat × Wire.FVal) : (permApplyK c p).uf = c.uf := by
  unfold permApplyK; split <;> rfl

theorem foldl_permApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : PermC) (u : List w8),
    ks.foldl permApplyK { c with uf := u } = { ks.foldl permApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : permApplyK { c with uf := u } p = { permApplyK c p with uf := u } := by
      unfold permApplyK; split <;> rfl
    rw [this, ih]

theorem permDecodeInto_nil (c : PermC) : permDecodeInto c [] = some c := by
  simp [permDecodeInto, Wire.decode_nil, permMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem permDecodeInto_step (c : PermC) (bs : List w8) (hne : bs ≠ []) :
    permDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match permStep c num wt r with
          | none => none
          | some (c', r') => permDecodeInto c' r' := by
  unfold permDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold permStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, permMerge, List.foldl_cons, permApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, permMerge, foldl_permApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem permDecodeC_uf {bs : List w8} {c : PermC} (h : permDecodeC bs = some c) :
    ufWire permSchema c.uf := by
  unfold permDecodeC permDecodeInto at h
  cases hd : Wire.decode permSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [permMerge, permEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem permLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known permSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk permSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem permVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known permSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk permSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem permBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known permSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk permSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem permRecs_ok (c : PermC) (h2 : c.key.length < 2 ^ 64) (h3 : c.rangeEnd.length < 2 ^ 64) :
    ∀ p ∈ permRecs c, Wire.RecOk permSchema p := by
  intro p hp
  simp only [permRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact permVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact permLenF_ok 2 (by decide) (by decide) (by decide) _ h2 p hp
  · exact permLenF_ok 3 (by decide) (by decide) (by decide) _ h3 p hp

theorem foldl_perm_permType (c : PermC) (t : w32) :
    (varF 1 (uint.nat (W64 (sint.Z t)))).foldl permApplyK c = { c with permType := if t = 0 then c.permType else t } := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · have h1 : ¬ uint.nat (W64 (sint.Z t)) = 0 := fun h =>
      ht ((perm_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h))
    rw [if_neg h1, if_neg ht]
    simp only [List.foldl_cons, List.foldl_nil, permApplyK, perm_ofNat_sext]

theorem foldl_perm_key (c : PermC) (bs : List w8) :
    (lenF 2 bs).foldl permApplyK c = { c with key := if bs = [] then c.key else bs } := by
  unfold lenF
  by_cases h : bs = []
  · subst h; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem foldl_perm_rangeEnd (c : PermC) (bs : List w8) :
    (lenF 3 bs).foldl permApplyK c = { c with rangeEnd := if bs = [] then c.rangeEnd else bs } := by
  unfold lenF
  by_cases h : bs = []
  · subst h; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- **`proto.Unmarshal` decodes a `Permission`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem permDecodeC_enc (c : PermC) (hu : ufWire permSchema c.uf) (h2 : c.key.length < 2 ^ 64) (h3 : c.rangeEnd.length < 2 ^ 64) :
    permDecodeC (permEnc c) = some c := by
  rw [permDecodeC, permDecodeInto, permEnc, Wire.decode_encode (permRecs_ok c h2 h3) hu]
  simp only [Option.map_some, Option.some.injEq, permMerge, permRecs, List.foldl_append,
    foldl_perm_permType, foldl_perm_key, foldl_perm_rangeEnd]
  rcases c with ⟨f1, f2, f3, u⟩
  simp only [permEmpty, List.nil_append, Bool.or_false]
  all_goals (congr 1 <;> first | rfl | exact perm_ite_nil _ | exact perm_ite_z64 _ | exact perm_ite_z32 _)

/-- What `permStep` leaves is a suffix of its input. -/
theorem permStep_drop {c c' : PermC} {num wt : Nat} {bs r : List w8}
    (h : permStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold permStep at h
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

set_option maxHeartbeats 4000000 in
theorem known_perm (num wt : Nat) :
    Wire.known permSchema num wt = true ↔ ((num = 2 ∨ num = 3) ∧ wt = 2) ∨ (num = 1 ∧ wt = 0) := by
  simp only [Wire.known, permSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `permStep` field by field (`PbModelDecodeField`'s cases) -/

theorem permStep_len (c : PermC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    permStep c num 2 bs =
      (Wire.readLen bs).map fun p => (permApplyK c (num, .len p.1), p.2) := by
  unfold permStep
  have : Wire.known permSchema num 2 = true := (known_perm num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem permStep_var (c : PermC) (num : Nat) (hn : num = 1)
    (bs : List w8) :
    permStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (permApplyK c (num, .varint p.1), p.2) := by
  unfold permStep
  have : Wire.known permSchema num 0 = true := (known_perm num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem permStep_unknown (c : PermC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 2 ∨ num = 3) ∧ wt = 2) ∨ (num = 1 ∧ wt = 0))) :
    permStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold permStep
  have : Wire.known permSchema num wt = false := by
    cases hk : Wire.known permSchema num wt
    · rfl
    · exact absurd ((known_perm num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (an enum's
re-encoding can be twice its varint: `perm_sextSize_le`). -/
theorem permStep_size {c c1 : PermC} {num wt : Nat} {r r1 : List w8}
    (h : permStep c num wt r = some (c1, r1)) :
    permSize c1 + 2 * r1.length ≤ permSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 2 ∨ num = 3) ∧ wt = 2) ∨ (num = 1 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [permStep_len c num hn] at h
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
        rcases hn with rfl | rfl <;> simp only [permApplyK, permSize] <;> omega
    · rw [permStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hpx := varintSize_pos1 x
        have h64 := varSize_ofNat_le x hx
        have h32 := perm_sextSize_le x
        have hbo := permBoolSize_le (decide (x ≠ 0))
        rcases hn with rfl <;> simp only [permApplyK, permSize] <;> omega
  · rw [permStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [permSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `Permission`**: its size grows by at most twice the input's length. -/
theorem permDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : PermC), bs.length ≤ n →
    permDecodeInto c bs = some c' → permSize c' ≤ permSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [permDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [permDecodeInto_nil] at h
      cases h; simp
    rw [permDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : permStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := permStep_size hst
        have hsuf := (permStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem permSize_empty : permSize permEmpty = 0 := by decide

/-- **`proto.Unmarshal`'s `Permission` is no bigger than twice its bytes.** -/
theorem permDecodeC_size {bs : List w8} {c : PermC} (h : permDecodeC bs = some c) :
    permSize c ≤ 2 * bs.length := by
  have := permDecodeInto_size bs.length bs permEmpty c (Nat.le_refl _) h
  rw [permSize_empty] at this
  omega

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def permMergeC (c src : PermC) : PermC :=
  ⟨if src.permType = 0 then c.permType else src.permType, if src.key = [] then c.key else src.key, if src.rangeEnd = [] then c.rangeEnd else src.rangeEnd, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Permission{}`) holds exactly `src`. -/
theorem permMergeC_empty (src : PermC) : permMergeC permEmpty src = src := by
  rcases src with ⟨f1, f2, f3, u⟩
  simp only [permMergeC, permEmpty, Bool.or_false, List.nil_append]
  all_goals (congr 1 <;> first | rfl | exact perm_ite_nil _ | exact perm_ite_z64 _ | exact perm_ite_z32 _)

end EtcdPb
end EtcdGrove
end Perennial
