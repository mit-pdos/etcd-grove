/-
**The wire format of an `etcdserverpb.AlarmMember`** (#37 S4.3 batch I, 2026-12-04; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbAlarmMember.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message AlarmMember { uint64 memberID = 1;  AlarmType alarm = 2; }

As `PutRequest`'s (`PbPutRequestWire.lean`'s header): a field written iff not its zero value, in number
order, then the unknown fields verbatim; `int64` as its 64-bit two's complement varint, an `int32` enum sign-extended to 64 bits
(`W64 (sint.Z t)`, as raft's `Entry.Type`), `bool` as `1`;
the decoder writes each known record, the last one winning (an enum truncated to 32 bits, `int32(v)`),
and keeps every other record in the unknown fields. Every proof here is linear in the field list (per-field
lemmas composed), not a case split over the fields' zero-ness (2^13 paths); an enum's re-encoding can be
twice its record's varint (a 5-byte varint of a value at or above `2^31` re-encodes in 10), so the decoded
size bound is `alarmMemSize c ≤ 2 * bs.length`, what `PbCodecOk` asks.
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

/-- **A `AlarmMember`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure AlarmMemC where
  memberID : w64
  alarm : w32
  uf : List w8

/-- A `AlarmMember`'s fields as `Wire.lean`'s records, in number order. -/
def alarmMemRecs (c : AlarmMemC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.memberID) ++ varF 2 (uint.nat (W64 (sint.Z c.alarm)))

/-- **The bytes protobuf-go writes for a `AlarmMember` holding `c`.** -/
def alarmMemEnc (c : AlarmMemC) : List w8 := Wire.encode (alarmMemRecs c) c.uf

/-- A proto3 `bool` field's size: its tag and a one-byte varint, if set. -/
def alarmMemBoolSize (b : Bool) : Nat := if b then 2 else 0

theorem alarmMemBoolSize_le (b : Bool) : alarmMemBoolSize b ≤ 2 := by
  unfold alarmMemBoolSize; split <;> omega

/-- **protobuf's size of a `AlarmMember`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def alarmMemSize (c : AlarmMemC) : Nat :=
  varSize c.memberID + varSize (W64 (sint.Z c.alarm)) + c.uf.length

/-! ## `int32` enums (as raft's `Entry.Type`: `PbWireRaft.lean`, `PbEntryDecSize.lean`) -/

theorem alarmMem_sext_eq_zero (t : w32) : (W64 (sint.Z t) = 0) ↔ t = 0 := by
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

theorem alarmMem_ofNat_sext (t : w32) : BitVec.ofNat 32 (uint.nat (W64 (sint.Z t))) = t := by
  have hi := BitVec.toInt_eq_toNat_cond t
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat, uint.Z, sint.Z, W64, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split at hi <;> omega

theorem alarmMem_varintSize_two_pow_31 : varintSize (2 ^ 31) = 5 := by
  simp only [varintSize]
  rw [Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_ge128 (by decide), Wire.varintEnc_ge128 (by decide),
    Wire.varintEnc_lt128 (by decide)]
  rfl

theorem alarmMem_varintSize_lt_two_pow_64 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 := by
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
theorem alarmMem_enumSize_le (x : Nat) :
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
    rw [alarmMem_varintSize_two_pow_31] at h5
    have h10 := alarmMem_varintSize_lt_two_pow_64 (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat
      (by simp only [uint.Z]; have := (W64 (sint.Z (BitVec.ofNat 32 x : w32))).isLt; omega)
    omega

theorem alarmMem_sextSize_le (x : Nat) :
    varSize (W64 (sint.Z (BitVec.ofNat 32 x : w32))) ≤ 1 + 2 * varintSize x := by
  have h := alarmMem_enumSize_le x
  unfold varSize
  split
  · omega
  · have : uint.nat (W64 (sint.Z (BitVec.ofNat 32 x : w32))) =
        (uint.Z (W64 (sint.Z (BitVec.ofNat 32 x : w32)))).toNat := rfl
    rw [this]; omega

/-! ## Per-field lemmas (the proofs below compose them, linearly in the field list) -/

theorem alarmMem_encFields_lenF (num : Nat) (bs : List w8) :
    Wire.encFields (lenF num bs) = if bs = [] then [] else Wire.tag num 2 ++ (varintEnc bs.length ++ bs) := by
  unfold lenF
  by_cases h : bs = []
  · simp [h, Wire.encFields]
  · rw [if_neg h, if_neg h]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem alarmMem_encFields_varF (num : Nat) (x : w64) :
    Wire.encFields (varF num (uint.nat x)) = if x = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat x) := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; simp [Wire.encFields]
  · rw [if_neg hx, if_neg (fun h => hx ((uint_nat_eq_zero x).1 h))]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem alarmMem_encFields_boolF (num : Nat) (b : Bool) :
    Wire.encFields (boolF num b) = if b then Wire.tag num 0 ++ varintEnc 1 else [] := by
  unfold boolF
  cases b <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem alarmMem_ite_nil (bs : List w8) : (if bs = [] then ([] : List w8) else bs) = bs := by
  by_cases h : bs = [] <;> simp [h]

theorem alarmMem_ite_z64 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem alarmMem_ite_z32 (x : w32) : (if x = 0 then (0 : w32) else x) = x := by
  by_cases h : x = 0
  · rw [if_pos h, h]
  · rw [if_neg h]

/-! ## The encoding's length -/

/-- **The encoding's length is the size** (field by field). -/
theorem alarmMemEnc_length (c : AlarmMemC) : (alarmMemEnc c).length = alarmMemSize c := by
  unfold alarmMemEnc alarmMemRecs alarmMemSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), varF_length' 2 (by decide)]
  try simp only [alarmMemBoolSize]

/-- **`alarmMemEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem alarmMemEnc_unfold (c : AlarmMemC) :
    alarmMemEnc c =
      (if c.memberID = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.memberID)) ++
      (if W64 (sint.Z c.alarm) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z c.alarm)))) ++ c.uf := by
  unfold alarmMemEnc alarmMemRecs Wire.encode
  simp only [Wire.encFields_append, alarmMem_encFields_lenF, alarmMem_encFields_varF, alarmMem_encFields_boolF]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def alarmMemApplyK (c : AlarmMemC) (p : Nat × Wire.FVal) : AlarmMemC :=
  match p with
  | (1, .varint n) => { c with memberID := BitVec.ofNat 64 n }
  | (2, .varint n) => { c with alarm := BitVec.ofNat 32 n }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def alarmMemMerge (c : AlarmMemC) (p : List (Nat × Wire.FVal) × List w8) : AlarmMemC :=
  { p.1.foldl alarmMemApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `AlarmMember` holding `c`** (merging), or `none` where it errs. -/
def alarmMemDecodeInto (c : AlarmMemC) (bs : List w8) : Option AlarmMemC :=
  (Wire.decode alarmMemSchema bs).map (alarmMemMerge c)

/-- The empty `AlarmMember` (`AlarmMember{}`). -/
def alarmMemEmpty : AlarmMemC := ⟨0, 0, []⟩

/-- **`proto.Unmarshal` into a `AlarmMember`**: what it then holds exactly, or `none` where it returns an
error. -/
def alarmMemDecodeC (bs : List w8) : Option AlarmMemC := alarmMemDecodeInto alarmMemEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def alarmMemStep (c : AlarmMemC) (num wt : Nat) (bs : List w8) : Option (AlarmMemC × List w8) :=
  if Wire.known alarmMemSchema num wt then
    (Wire.readKnown wt bs).map fun p => (alarmMemApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem alarmMemApplyK_uf (c : AlarmMemC) (p : Nat × Wire.FVal) : (alarmMemApplyK c p).uf = c.uf := by
  unfold alarmMemApplyK; split <;> rfl

theorem foldl_alarmMemApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : AlarmMemC) (u : List w8),
    ks.foldl alarmMemApplyK { c with uf := u } = { ks.foldl alarmMemApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : alarmMemApplyK { c with uf := u } p = { alarmMemApplyK c p with uf := u } := by
      unfold alarmMemApplyK; split <;> rfl
    rw [this, ih]

theorem alarmMemDecodeInto_nil (c : AlarmMemC) : alarmMemDecodeInto c [] = some c := by
  simp [alarmMemDecodeInto, Wire.decode_nil, alarmMemMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem alarmMemDecodeInto_step (c : AlarmMemC) (bs : List w8) (hne : bs ≠ []) :
    alarmMemDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match alarmMemStep c num wt r with
          | none => none
          | some (c', r') => alarmMemDecodeInto c' r' := by
  unfold alarmMemDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold alarmMemStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, alarmMemMerge, List.foldl_cons, alarmMemApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, alarmMemMerge, foldl_alarmMemApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem alarmMemDecodeC_uf {bs : List w8} {c : AlarmMemC} (h : alarmMemDecodeC bs = some c) :
    ufWire alarmMemSchema c.uf := by
  unfold alarmMemDecodeC alarmMemDecodeInto at h
  cases hd : Wire.decode alarmMemSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [alarmMemMerge, alarmMemEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem alarmMemLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known alarmMemSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk alarmMemSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem alarmMemVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known alarmMemSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk alarmMemSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem alarmMemBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known alarmMemSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk alarmMemSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem alarmMemRecs_ok (c : AlarmMemC)  :
    ∀ p ∈ alarmMemRecs c, Wire.RecOk alarmMemSchema p := by
  intro p hp
  simp only [alarmMemRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · exact alarmMemVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact alarmMemVarF_ok 2 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp

theorem foldl_alarmMem_memberID (c : AlarmMemC) (x : w64) :
    (varF 1 (uint.nat x)).foldl alarmMemApplyK c = { c with memberID := if x = 0 then c.memberID else x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    rw [if_neg this, if_neg hx]
    simp only [List.foldl_cons, List.foldl_nil, alarmMemApplyK, ofNat_uint]

theorem foldl_alarmMem_alarm (c : AlarmMemC) (t : w32) :
    (varF 2 (uint.nat (W64 (sint.Z t)))).foldl alarmMemApplyK c = { c with alarm := if t = 0 then c.alarm else t } := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · have h1 : ¬ uint.nat (W64 (sint.Z t)) = 0 := fun h =>
      ht ((alarmMem_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h))
    rw [if_neg h1, if_neg ht]
    simp only [List.foldl_cons, List.foldl_nil, alarmMemApplyK, alarmMem_ofNat_sext]

/-- **`proto.Unmarshal` decodes a `AlarmMember`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem alarmMemDecodeC_enc (c : AlarmMemC) (hu : ufWire alarmMemSchema c.uf)  :
    alarmMemDecodeC (alarmMemEnc c) = some c := by
  rw [alarmMemDecodeC, alarmMemDecodeInto, alarmMemEnc, Wire.decode_encode (alarmMemRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, alarmMemMerge, alarmMemRecs, List.foldl_append,
    foldl_alarmMem_memberID, foldl_alarmMem_alarm]
  rcases c with ⟨f1, f2, u⟩
  simp only [alarmMemEmpty, List.nil_append, Bool.or_false]
  all_goals (congr 1 <;> first | rfl | exact alarmMem_ite_nil _ | exact alarmMem_ite_z64 _ | exact alarmMem_ite_z32 _)

/-- What `alarmMemStep` leaves is a suffix of its input. -/
theorem alarmMemStep_drop {c c' : AlarmMemC} {num wt : Nat} {bs r : List w8}
    (h : alarmMemStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold alarmMemStep at h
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
theorem known_alarmMem (num wt : Nat) :
    Wire.known alarmMemSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 0 := by
  simp only [Wire.known, alarmMemSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `alarmMemStep` field by field (`PbModelDecodeField`'s cases) -/

theorem alarmMemStep_var (c : AlarmMemC) (num : Nat) (hn : num = 1 ∨ num = 2)
    (bs : List w8) :
    alarmMemStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (alarmMemApplyK c (num, .varint p.1), p.2) := by
  unfold alarmMemStep
  have : Wire.known alarmMemSchema num 0 = true := (known_alarmMem num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem alarmMemStep_unknown (c : AlarmMemC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 0)) :
    alarmMemStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold alarmMemStep
  have : Wire.known alarmMemSchema num wt = false := by
    cases hk : Wire.known alarmMemSchema num wt
    · rfl
    · exact absurd ((known_alarmMem num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (an enum's
re-encoding can be twice its varint: `alarmMem_sextSize_le`). -/
theorem alarmMemStep_size {c c1 : AlarmMemC} {num wt : Nat} {r r1 : List w8}
    (h : alarmMemStep c num wt r = some (c1, r1)) :
    alarmMemSize c1 + 2 * r1.length ≤ alarmMemSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [alarmMemStep_var c num hn] at h
    cases hv : Wire.readVarint r with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨x, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hs, hx⟩ := readVarint_size hv
      have hpx := varintSize_pos1 x
      have h64 := varSize_ofNat_le x hx
      have h32 := alarmMem_sextSize_le x
      have hbo := alarmMemBoolSize_le (decide (x ≠ 0))
      rcases hn with rfl | rfl <;> simp only [alarmMemApplyK, alarmMemSize] <;> omega
  · rw [alarmMemStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [alarmMemSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `AlarmMember`**: its size grows by at most twice the input's length. -/
theorem alarmMemDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AlarmMemC), bs.length ≤ n →
    alarmMemDecodeInto c bs = some c' → alarmMemSize c' ≤ alarmMemSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [alarmMemDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [alarmMemDecodeInto_nil] at h
      cases h; simp
    rw [alarmMemDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : alarmMemStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := alarmMemStep_size hst
        have hsuf := (alarmMemStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem alarmMemSize_empty : alarmMemSize alarmMemEmpty = 0 := by decide

/-- **`proto.Unmarshal`'s `AlarmMember` is no bigger than twice its bytes.** -/
theorem alarmMemDecodeC_size {bs : List w8} {c : AlarmMemC} (h : alarmMemDecodeC bs = some c) :
    alarmMemSize c ≤ 2 * bs.length := by
  have := alarmMemDecodeInto_size bs.length bs alarmMemEmpty c (Nat.le_refl _) h
  rw [alarmMemSize_empty] at this
  omega

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def alarmMemMergeC (c src : AlarmMemC) : AlarmMemC :=
  ⟨if src.memberID = 0 then c.memberID else src.memberID, if src.alarm = 0 then c.alarm else src.alarm, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AlarmMember{}`) holds exactly `src`. -/
theorem alarmMemMergeC_empty (src : AlarmMemC) : alarmMemMergeC alarmMemEmpty src = src := by
  rcases src with ⟨f1, f2, u⟩
  simp only [alarmMemMergeC, alarmMemEmpty, Bool.or_false, List.nil_append]
  all_goals (congr 1 <;> first | rfl | exact alarmMem_ite_nil _ | exact alarmMem_ite_z64 _ | exact alarmMem_ite_z32 _)

end EtcdPb
end EtcdGrove
end Perennial
