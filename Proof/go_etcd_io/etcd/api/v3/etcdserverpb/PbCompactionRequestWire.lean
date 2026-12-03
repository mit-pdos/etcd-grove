/-
**The wire format of an `etcdserverpb.CompactionRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbCompactionRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message CompactionRequest { int64 revision = 1;  bool physical = 2; }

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

/-- **A `CompactionRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure CompactReqC where
  revision : w64
  physical : Bool
  uf : List w8

/-- A `CompactionRequest`'s fields as `Wire.lean`'s records, in number order. -/
def compactReqRecs (c : CompactReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.revision) ++ boolF 2 c.physical

/-- **The bytes protobuf-go writes for a `CompactionRequest` holding `c`.** -/
def compactReqEnc (c : CompactReqC) : List w8 := Wire.encode (compactReqRecs c) c.uf

/-- **protobuf's size of a `CompactionRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def compactReqSize (c : CompactReqC) : Nat :=
  (if c.revision = 0 then 0 else 1 + varintSize (uint.nat c.revision)) + (if c.physical then 2 else 0) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem compactReqEnc_length (c : CompactReqC) : (compactReqEnc c).length = compactReqSize c := by
  unfold compactReqEnc compactReqRecs compactReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 1 (by decide), boolF_length 2 (by decide)]
  have hx1 : (uint.nat c.revision = 0) ↔ c.revision = 0 := uint_nat_eq_zero c.revision
  all_goals by_cases hl1 : c.revision = 0
  all_goals first
    | simp only [hl1, show ¬ uint.nat c.revision = 0 from fun h => hl1 (hx1.1 h), ite_false]
    | simp only [hl1, show uint.nat (0 : w64) = 0 from rfl, ite_true]

/-- **`compactReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem compactReqEnc_unfold (c : CompactReqC) :
    compactReqEnc c =
      (if c.revision = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.revision)) ++
      (if c.physical then Wire.tag 2 0 ++ varintEnc 1 else []) ++ c.uf := by
  have hx1 : (uint.nat c.revision = 0) ↔ c.revision = 0 := uint_nat_eq_zero c.revision
  unfold compactReqEnc compactReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold boolF varF
  cases c.physical <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def compactReqApplyK (c : CompactReqC) (p : Nat × Wire.FVal) : CompactReqC :=
  match p with
  | (1, .varint n) => { c with revision := BitVec.ofNat 64 n }
  | (2, .varint n) => { c with physical := decide (n ≠ 0) }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def compactReqMerge (c : CompactReqC) (p : List (Nat × Wire.FVal) × List w8) : CompactReqC :=
  { p.1.foldl compactReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `CompactionRequest` holding `c`** (merging), or `none` where it errs. -/
def compactReqDecodeInto (c : CompactReqC) (bs : List w8) : Option CompactReqC :=
  (Wire.decode compactReqSchema bs).map (compactReqMerge c)

/-- The empty `CompactionRequest` (`CompactionRequest{}`). -/
def compactReqEmpty : CompactReqC := ⟨0, false, []⟩

/-- **`proto.Unmarshal` into a `CompactionRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def compactReqDecodeC (bs : List w8) : Option CompactReqC := compactReqDecodeInto compactReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def compactReqStep (c : CompactReqC) (num wt : Nat) (bs : List w8) : Option (CompactReqC × List w8) :=
  if Wire.known compactReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (compactReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem compactReqApplyK_uf (c : CompactReqC) (p : Nat × Wire.FVal) : (compactReqApplyK c p).uf = c.uf := by
  unfold compactReqApplyK; split <;> rfl

theorem foldl_compactReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : CompactReqC) (u : List w8),
    ks.foldl compactReqApplyK { c with uf := u } = { ks.foldl compactReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : compactReqApplyK { c with uf := u } p = { compactReqApplyK c p with uf := u } := by
      unfold compactReqApplyK; split <;> rfl
    rw [this, ih]

theorem compactReqDecodeInto_nil (c : CompactReqC) : compactReqDecodeInto c [] = some c := by
  simp [compactReqDecodeInto, Wire.decode_nil, compactReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem compactReqDecodeInto_step (c : CompactReqC) (bs : List w8) (hne : bs ≠ []) :
    compactReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match compactReqStep c num wt r with
          | none => none
          | some (c', r') => compactReqDecodeInto c' r' := by
  unfold compactReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold compactReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, compactReqMerge, List.foldl_cons, compactReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, compactReqMerge, foldl_compactReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem compactReqDecodeC_uf {bs : List w8} {c : CompactReqC} (h : compactReqDecodeC bs = some c) :
    ufWire compactReqSchema c.uf := by
  unfold compactReqDecodeC compactReqDecodeInto at h
  cases hd : Wire.decode compactReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [compactReqMerge, compactReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem compactReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known compactReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk compactReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem compactReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known compactReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk compactReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem compactReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known compactReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk compactReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem compactReqRecs_ok (c : CompactReqC)  :
    ∀ p ∈ compactReqRecs c, Wire.RecOk compactReqSchema p := by
  intro p hp
  simp only [compactReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · exact compactReqVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact compactReqBoolF_ok 2 (by decide) (by decide) (by decide) _ p hp

theorem foldl_compactReq_revision (c : CompactReqC) (x : w64) :
    (varF 1 (uint.nat x)).foldl compactReqApplyK c = if x = 0 then c else { c with revision := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, compactReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

theorem foldl_compactReq_physical (c : CompactReqC) (b : Bool) :
    (boolF 2 b).foldl compactReqApplyK c = if b then { c with physical := true } else c := by
  unfold boolF; cases b <;> rfl

/-- **`proto.Unmarshal` decodes a `CompactionRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem compactReqDecodeC_enc (c : CompactReqC) (hu : ufWire compactReqSchema c.uf)  :
    compactReqDecodeC (compactReqEnc c) = some c := by
  rw [compactReqDecodeC, compactReqDecodeInto, compactReqEnc, Wire.decode_encode (compactReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, compactReqMerge, compactReqRecs, List.foldl_append,
    foldl_compactReq_revision, foldl_compactReq_physical]
  rcases c with ⟨f1, f2, u⟩
  simp only [compactReqEmpty, List.nil_append]
  by_cases h1 : f1 = 0 <;> cases f2 <;> simp_all

/-- What `compactReqStep` leaves is a suffix of its input. -/
theorem compactReqStep_drop {c c' : CompactReqC} {num wt : Nat} {bs r : List w8}
    (h : compactReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold compactReqStep at h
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

theorem known_compactReq (num wt : Nat) :
    Wire.known compactReqSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 0 := by
  simp only [Wire.known, compactReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `compactReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem compactReqStep_var (c : CompactReqC) (num : Nat) (hn : num = 1 ∨ num = 2)
    (bs : List w8) :
    compactReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (compactReqApplyK c (num, .varint p.1), p.2) := by
  unfold compactReqStep
  have : Wire.known compactReqSchema num 0 = true := (known_compactReq num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem compactReqStep_unknown (c : CompactReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 0)) :
    compactReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold compactReqStep
  have : Wire.known compactReqSchema num wt = false := by
    cases hk : Wire.known compactReqSchema num wt
    · rfl
    · exact absurd ((known_compactReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem compactReqStep_size {c c1 : CompactReqC} {num wt : Nat} {r r1 : List w8}
    (h : compactReqStep c num wt r = some (c1, r1)) :
    compactReqSize c1 + r1.length ≤ compactReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [compactReqStep_var c num hn] at h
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
      rcases hn with rfl | rfl <;> simp only [compactReqApplyK, compactReqSize, hu] <;>
        (repeat' split) <;> omega
  · rw [compactReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [compactReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `CompactionRequest`**: its size grows by at most the input's length. -/
theorem compactReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : CompactReqC), bs.length ≤ n →
    compactReqDecodeInto c bs = some c' → compactReqSize c' ≤ compactReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [compactReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [compactReqDecodeInto_nil] at h
      cases h; simp
    rw [compactReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : compactReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := compactReqStep_size hst
        have hsuf := (compactReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `CompactionRequest` is no bigger than its bytes.** -/
theorem compactReqDecodeC_size {bs : List w8} {c : CompactReqC} (h : compactReqDecodeC bs = some c) :
    compactReqSize c ≤ bs.length := by
  have := compactReqDecodeInto_size bs.length bs compactReqEmpty c (Nat.le_refl _) h
  simpa [compactReqSize, compactReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def compactReqMergeC (c src : CompactReqC) : CompactReqC :=
  ⟨if src.revision = 0 then c.revision else src.revision, src.physical || c.physical, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `CompactionRequest{}`) holds exactly `src`. -/
theorem compactReqMergeC_empty (src : CompactReqC) : compactReqMergeC compactReqEmpty src = src := by
  rcases src with ⟨f1, f2, u⟩
  simp only [compactReqMergeC, compactReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = 0 <;> cases f2 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
