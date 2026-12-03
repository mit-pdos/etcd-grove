/-
**The wire format of an `etcdserverpb.DeleteRangeRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbDeleteRangeRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message DeleteRangeRequest { bytes key = 1;  bytes range_end = 2;  bool prev_kv = 3; }

As `PutRequest`'s (`PbPutRequestWire.lean`'s header): a field written iff not its zero value, in number
order, then the unknown fields verbatim; `int64` as its 64-bit two's complement varint, `bool` as `1`;
the decoder writes each known record, the last one winning, and keeps every other record in the
unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content and its encoding -/

/-- **A `DeleteRangeRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure DelRangeReqC where
  key : List w8
  rangeEnd : List w8
  prevKv : Bool
  uf : List w8

/-- A `DeleteRangeRequest`'s fields as `Wire.lean`'s records, in number order. -/
def delRangeReqRecs (c : DelRangeReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.key ++ lenF 2 c.rangeEnd ++ boolF 3 c.prevKv

/-- **The bytes protobuf-go writes for a `DeleteRangeRequest` holding `c`.** -/
def delRangeReqEnc (c : DelRangeReqC) : List w8 := Wire.encode (delRangeReqRecs c) c.uf

/-- **protobuf's size of a `DeleteRangeRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def delRangeReqSize (c : DelRangeReqC) : Nat :=
  EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd + (if c.prevKv then 2 else 0) + c.uf.length

/-! ## The encoding's length -/

theorem delRangeReqSize_key_le (c : DelRangeReqC) : c.key.length ≤ delRangeReqSize c := by
  have := length_le_lenSize c.key; unfold delRangeReqSize; omega

theorem delRangeReqSize_rangeEnd_le (c : DelRangeReqC) : c.rangeEnd.length ≤ delRangeReqSize c := by
  have := length_le_lenSize c.rangeEnd; unfold delRangeReqSize; omega

/-- **The encoding's length is the size.** -/
theorem delRangeReqEnc_length (c : DelRangeReqC) : (delRangeReqEnc c).length = delRangeReqSize c := by
  unfold delRangeReqEnc delRangeReqRecs delRangeReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), boolF_length 3 (by decide)]

/-- **`delRangeReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem delRangeReqEnc_unfold (c : DelRangeReqC) :
    delRangeReqEnc c =
      (if c.key = [] then [] else Wire.tag 1 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.rangeEnd = [] then [] else Wire.tag 2 2 ++ (varintEnc c.rangeEnd.length ++ c.rangeEnd)) ++
      (if c.prevKv then Wire.tag 3 0 ++ varintEnc 1 else []) ++ c.uf := by
  unfold delRangeReqEnc delRangeReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold boolF lenF
  by_cases h1 : c.key = [] <;> by_cases h2 : c.rangeEnd = [] <;> cases c.prevKv <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def delRangeReqApplyK (c : DelRangeReqC) (p : Nat × Wire.FVal) : DelRangeReqC :=
  match p with
  | (1, .len bs) => { c with key := bs }
  | (2, .len bs) => { c with rangeEnd := bs }
  | (3, .varint n) => { c with prevKv := decide (n ≠ 0) }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def delRangeReqMerge (c : DelRangeReqC) (p : List (Nat × Wire.FVal) × List w8) : DelRangeReqC :=
  { p.1.foldl delRangeReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `DeleteRangeRequest` holding `c`** (merging), or `none` where it errs. -/
def delRangeReqDecodeInto (c : DelRangeReqC) (bs : List w8) : Option DelRangeReqC :=
  (Wire.decode delRangeReqSchema bs).map (delRangeReqMerge c)

/-- The empty `DeleteRangeRequest` (`DeleteRangeRequest{}`). -/
def delRangeReqEmpty : DelRangeReqC := ⟨[], [], false, []⟩

/-- **`proto.Unmarshal` into a `DeleteRangeRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def delRangeReqDecodeC (bs : List w8) : Option DelRangeReqC := delRangeReqDecodeInto delRangeReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def delRangeReqStep (c : DelRangeReqC) (num wt : Nat) (bs : List w8) : Option (DelRangeReqC × List w8) :=
  if Wire.known delRangeReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (delRangeReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem delRangeReqApplyK_uf (c : DelRangeReqC) (p : Nat × Wire.FVal) : (delRangeReqApplyK c p).uf = c.uf := by
  unfold delRangeReqApplyK; split <;> rfl

theorem foldl_delRangeReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : DelRangeReqC) (u : List w8),
    ks.foldl delRangeReqApplyK { c with uf := u } = { ks.foldl delRangeReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : delRangeReqApplyK { c with uf := u } p = { delRangeReqApplyK c p with uf := u } := by
      unfold delRangeReqApplyK; split <;> rfl
    rw [this, ih]

theorem delRangeReqDecodeInto_nil (c : DelRangeReqC) : delRangeReqDecodeInto c [] = some c := by
  simp [delRangeReqDecodeInto, Wire.decode_nil, delRangeReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem delRangeReqDecodeInto_step (c : DelRangeReqC) (bs : List w8) (hne : bs ≠ []) :
    delRangeReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match delRangeReqStep c num wt r with
          | none => none
          | some (c', r') => delRangeReqDecodeInto c' r' := by
  unfold delRangeReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold delRangeReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, delRangeReqMerge, List.foldl_cons, delRangeReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, delRangeReqMerge, foldl_delRangeReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem delRangeReqDecodeC_uf {bs : List w8} {c : DelRangeReqC} (h : delRangeReqDecodeC bs = some c) :
    ufWire delRangeReqSchema c.uf := by
  unfold delRangeReqDecodeC delRangeReqDecodeInto at h
  cases hd : Wire.decode delRangeReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [delRangeReqMerge, delRangeReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem delRangeReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known delRangeReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk delRangeReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem delRangeReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known delRangeReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk delRangeReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem delRangeReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known delRangeReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk delRangeReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem delRangeReqRecs_ok (c : DelRangeReqC) (h1 : c.key.length < 2 ^ 64) (h2 : c.rangeEnd.length < 2 ^ 64) :
    ∀ p ∈ delRangeReqRecs c, Wire.RecOk delRangeReqSchema p := by
  intro p hp
  simp only [delRangeReqRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact delRangeReqLenF_ok 1 (by decide) (by decide) (by decide) _ h1 p hp
  · exact delRangeReqLenF_ok 2 (by decide) (by decide) (by decide) _ h2 p hp
  · exact delRangeReqBoolF_ok 3 (by decide) (by decide) (by decide) _ p hp

theorem foldl_delRangeReq_key (c : DelRangeReqC) (bs : List w8) :
    (lenF 1 bs).foldl delRangeReqApplyK c = if bs = [] then c else { c with key := bs } := by
  unfold lenF; split <;> rfl

theorem foldl_delRangeReq_rangeEnd (c : DelRangeReqC) (bs : List w8) :
    (lenF 2 bs).foldl delRangeReqApplyK c = if bs = [] then c else { c with rangeEnd := bs } := by
  unfold lenF; split <;> rfl

theorem foldl_delRangeReq_prevKv (c : DelRangeReqC) (b : Bool) :
    (boolF 3 b).foldl delRangeReqApplyK c = if b then { c with prevKv := true } else c := by
  unfold boolF; cases b <;> rfl

/-- **`proto.Unmarshal` decodes a `DeleteRangeRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem delRangeReqDecodeC_enc (c : DelRangeReqC) (hu : ufWire delRangeReqSchema c.uf) (h1 : c.key.length < 2 ^ 64) (h2 : c.rangeEnd.length < 2 ^ 64) :
    delRangeReqDecodeC (delRangeReqEnc c) = some c := by
  rw [delRangeReqDecodeC, delRangeReqDecodeInto, delRangeReqEnc, Wire.decode_encode (delRangeReqRecs_ok c h1 h2) hu]
  simp only [Option.map_some, Option.some.injEq, delRangeReqMerge, delRangeReqRecs, List.foldl_append,
    foldl_delRangeReq_key, foldl_delRangeReq_rangeEnd, foldl_delRangeReq_prevKv]
  rcases c with ⟨f1, f2, f3, u⟩
  simp only [delRangeReqEmpty, List.nil_append]
  by_cases h1 : f1 = [] <;> by_cases h2 : f2 = [] <;> cases f3 <;> simp_all

/-- What `delRangeReqStep` leaves is a suffix of its input. -/
theorem delRangeReqStep_drop {c c' : DelRangeReqC} {num wt : Nat} {bs r : List w8}
    (h : delRangeReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold delRangeReqStep at h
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

theorem known_delRangeReq (num wt : Nat) :
    Wire.known delRangeReqSchema num wt = true ↔ ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ (num = 3 ∧ wt = 0) := by
  simp only [Wire.known, delRangeReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `delRangeReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem delRangeReqStep_len (c : DelRangeReqC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    delRangeReqStep c num 2 bs =
      (Wire.readLen bs).map fun p => (delRangeReqApplyK c (num, .len p.1), p.2) := by
  unfold delRangeReqStep
  have : Wire.known delRangeReqSchema num 2 = true := (known_delRangeReq num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem delRangeReqStep_var (c : DelRangeReqC) (num : Nat) (hn : num = 3)
    (bs : List w8) :
    delRangeReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (delRangeReqApplyK c (num, .varint p.1), p.2) := by
  unfold delRangeReqStep
  have : Wire.known delRangeReqSchema num 0 = true := (known_delRangeReq num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem delRangeReqStep_unknown (c : DelRangeReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 2) ∧ wt = 2) ∨ (num = 3 ∧ wt = 0))) :
    delRangeReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold delRangeReqStep
  have : Wire.known delRangeReqSchema num wt = false := by
    cases hk : Wire.known delRangeReqSchema num wt
    · rfl
    · exact absurd ((known_delRangeReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem delRangeReqStep_size {c c1 : DelRangeReqC} {num wt : Nat} {r r1 : List w8}
    (h : delRangeReqStep c num wt r = some (c1, r1)) :
    delRangeReqSize c1 + r1.length ≤ delRangeReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ (num = 3 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [delRangeReqStep_len c num hn] at h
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
        rcases hn with rfl | rfl <;> simp only [delRangeReqApplyK, delRangeReqSize] <;> omega
    · rw [delRangeReqStep_var c num hn] at h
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
        rcases hn with rfl <;> simp only [delRangeReqApplyK, delRangeReqSize, hu] <;>
          (repeat' split) <;> omega
  · rw [delRangeReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [delRangeReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `DeleteRangeRequest`**: its size grows by at most the input's length. -/
theorem delRangeReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DelRangeReqC), bs.length ≤ n →
    delRangeReqDecodeInto c bs = some c' → delRangeReqSize c' ≤ delRangeReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [delRangeReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [delRangeReqDecodeInto_nil] at h
      cases h; simp
    rw [delRangeReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : delRangeReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := delRangeReqStep_size hst
        have hsuf := (delRangeReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DeleteRangeRequest` is no bigger than its bytes.** -/
theorem delRangeReqDecodeC_size {bs : List w8} {c : DelRangeReqC} (h : delRangeReqDecodeC bs = some c) :
    delRangeReqSize c ≤ bs.length := by
  have := delRangeReqDecodeInto_size bs.length bs delRangeReqEmpty c (Nat.le_refl _) h
  simpa [delRangeReqSize, delRangeReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def delRangeReqMergeC (c src : DelRangeReqC) : DelRangeReqC :=
  ⟨if src.key = [] then c.key else src.key, if src.rangeEnd = [] then c.rangeEnd else src.rangeEnd, src.prevKv || c.prevKv, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DeleteRangeRequest{}`) holds exactly `src`. -/
theorem delRangeReqMergeC_empty (src : DelRangeReqC) : delRangeReqMergeC delRangeReqEmpty src = src := by
  rcases src with ⟨f1, f2, f3, u⟩
  simp only [delRangeReqMergeC, delRangeReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = [] <;> by_cases h2 : f2 = [] <;> cases f3 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
