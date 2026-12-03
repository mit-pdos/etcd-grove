/-
**The wire format of an `etcdserverpb.LeaseGrantRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbLeaseGrantRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message LeaseGrantRequest { int64 TTL = 1;  int64 ID = 2; }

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

/-- **A `LeaseGrantRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure LeaseGrantReqC where
  ttl : w64
  id : w64
  uf : List w8

/-- A `LeaseGrantRequest`'s fields as `Wire.lean`'s records, in number order. -/
def leaseGrantReqRecs (c : LeaseGrantReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.ttl) ++ varF 2 (uint.nat c.id)

/-- **The bytes protobuf-go writes for a `LeaseGrantRequest` holding `c`.** -/
def leaseGrantReqEnc (c : LeaseGrantReqC) : List w8 := Wire.encode (leaseGrantReqRecs c) c.uf

/-- **protobuf's size of a `LeaseGrantRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def leaseGrantReqSize (c : LeaseGrantReqC) : Nat :=
  (if c.ttl = 0 then 0 else 1 + varintSize (uint.nat c.ttl)) + (if c.id = 0 then 0 else 1 + varintSize (uint.nat c.id)) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem leaseGrantReqEnc_length (c : LeaseGrantReqC) : (leaseGrantReqEnc c).length = leaseGrantReqSize c := by
  unfold leaseGrantReqEnc leaseGrantReqRecs leaseGrantReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 1 (by decide), varF_length 2 (by decide)]
  have hx1 : (uint.nat c.ttl = 0) ↔ c.ttl = 0 := uint_nat_eq_zero c.ttl
  have hx2 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  all_goals by_cases hl1 : c.ttl = 0
  all_goals first
    | simp only [hl1, show ¬ uint.nat c.ttl = 0 from fun h => hl1 (hx1.1 h), ite_false]
    | simp only [hl1, show uint.nat (0 : w64) = 0 from rfl, ite_true]
  all_goals by_cases hl2 : c.id = 0
  all_goals first
    | simp only [hl2, show ¬ uint.nat c.id = 0 from fun h => hl2 (hx2.1 h), ite_false]
    | simp only [hl2, show uint.nat (0 : w64) = 0 from rfl, ite_true]

/-- **`leaseGrantReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseGrantReqEnc_unfold (c : LeaseGrantReqC) :
    leaseGrantReqEnc c =
      (if c.ttl = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.ttl)) ++
      (if c.id = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.id)) ++ c.uf := by
  have hx1 : (uint.nat c.ttl = 0) ↔ c.ttl = 0 := uint_nat_eq_zero c.ttl
  have hx2 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  unfold leaseGrantReqEnc leaseGrantReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold varF
  simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def leaseGrantReqApplyK (c : LeaseGrantReqC) (p : Nat × Wire.FVal) : LeaseGrantReqC :=
  match p with
  | (1, .varint n) => { c with ttl := BitVec.ofNat 64 n }
  | (2, .varint n) => { c with id := BitVec.ofNat 64 n }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def leaseGrantReqMerge (c : LeaseGrantReqC) (p : List (Nat × Wire.FVal) × List w8) : LeaseGrantReqC :=
  { p.1.foldl leaseGrantReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `LeaseGrantRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseGrantReqDecodeInto (c : LeaseGrantReqC) (bs : List w8) : Option LeaseGrantReqC :=
  (Wire.decode leaseGrantReqSchema bs).map (leaseGrantReqMerge c)

/-- The empty `LeaseGrantRequest` (`LeaseGrantRequest{}`). -/
def leaseGrantReqEmpty : LeaseGrantReqC := ⟨0, 0, []⟩

/-- **`proto.Unmarshal` into a `LeaseGrantRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def leaseGrantReqDecodeC (bs : List w8) : Option LeaseGrantReqC := leaseGrantReqDecodeInto leaseGrantReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def leaseGrantReqStep (c : LeaseGrantReqC) (num wt : Nat) (bs : List w8) : Option (LeaseGrantReqC × List w8) :=
  if Wire.known leaseGrantReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (leaseGrantReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseGrantReqApplyK_uf (c : LeaseGrantReqC) (p : Nat × Wire.FVal) : (leaseGrantReqApplyK c p).uf = c.uf := by
  unfold leaseGrantReqApplyK; split <;> rfl

theorem foldl_leaseGrantReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseGrantReqC) (u : List w8),
    ks.foldl leaseGrantReqApplyK { c with uf := u } = { ks.foldl leaseGrantReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : leaseGrantReqApplyK { c with uf := u } p = { leaseGrantReqApplyK c p with uf := u } := by
      unfold leaseGrantReqApplyK; split <;> rfl
    rw [this, ih]

theorem leaseGrantReqDecodeInto_nil (c : LeaseGrantReqC) : leaseGrantReqDecodeInto c [] = some c := by
  simp [leaseGrantReqDecodeInto, Wire.decode_nil, leaseGrantReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseGrantReqDecodeInto_step (c : LeaseGrantReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseGrantReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseGrantReqStep c num wt r with
          | none => none
          | some (c', r') => leaseGrantReqDecodeInto c' r' := by
  unfold leaseGrantReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseGrantReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseGrantReqMerge, List.foldl_cons, leaseGrantReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseGrantReqMerge, foldl_leaseGrantReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem leaseGrantReqDecodeC_uf {bs : List w8} {c : LeaseGrantReqC} (h : leaseGrantReqDecodeC bs = some c) :
    ufWire leaseGrantReqSchema c.uf := by
  unfold leaseGrantReqDecodeC leaseGrantReqDecodeInto at h
  cases hd : Wire.decode leaseGrantReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [leaseGrantReqMerge, leaseGrantReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem leaseGrantReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseGrantReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk leaseGrantReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem leaseGrantReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseGrantReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk leaseGrantReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem leaseGrantReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseGrantReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk leaseGrantReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem leaseGrantReqRecs_ok (c : LeaseGrantReqC)  :
    ∀ p ∈ leaseGrantReqRecs c, Wire.RecOk leaseGrantReqSchema p := by
  intro p hp
  simp only [leaseGrantReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · exact leaseGrantReqVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact leaseGrantReqVarF_ok 2 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp

theorem foldl_leaseGrantReq_ttl (c : LeaseGrantReqC) (x : w64) :
    (varF 1 (uint.nat x)).foldl leaseGrantReqApplyK c = if x = 0 then c else { c with ttl := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, leaseGrantReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

theorem foldl_leaseGrantReq_id (c : LeaseGrantReqC) (x : w64) :
    (varF 2 (uint.nat x)).foldl leaseGrantReqApplyK c = if x = 0 then c else { c with id := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, leaseGrantReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

/-- **`proto.Unmarshal` decodes a `LeaseGrantRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem leaseGrantReqDecodeC_enc (c : LeaseGrantReqC) (hu : ufWire leaseGrantReqSchema c.uf)  :
    leaseGrantReqDecodeC (leaseGrantReqEnc c) = some c := by
  rw [leaseGrantReqDecodeC, leaseGrantReqDecodeInto, leaseGrantReqEnc, Wire.decode_encode (leaseGrantReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, leaseGrantReqMerge, leaseGrantReqRecs, List.foldl_append,
    foldl_leaseGrantReq_ttl, foldl_leaseGrantReq_id]
  rcases c with ⟨f1, f2, u⟩
  simp only [leaseGrantReqEmpty, List.nil_append]
  by_cases h1 : f1 = 0 <;> by_cases h2 : f2 = 0 <;> simp_all

/-- What `leaseGrantReqStep` leaves is a suffix of its input. -/
theorem leaseGrantReqStep_drop {c c' : LeaseGrantReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseGrantReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseGrantReqStep at h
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

theorem known_leaseGrantReq (num wt : Nat) :
    Wire.known leaseGrantReqSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 0 := by
  simp only [Wire.known, leaseGrantReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `leaseGrantReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem leaseGrantReqStep_var (c : LeaseGrantReqC) (num : Nat) (hn : num = 1 ∨ num = 2)
    (bs : List w8) :
    leaseGrantReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (leaseGrantReqApplyK c (num, .varint p.1), p.2) := by
  unfold leaseGrantReqStep
  have : Wire.known leaseGrantReqSchema num 0 = true := (known_leaseGrantReq num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseGrantReqStep_unknown (c : LeaseGrantReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 0)) :
    leaseGrantReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseGrantReqStep
  have : Wire.known leaseGrantReqSchema num wt = false := by
    cases hk : Wire.known leaseGrantReqSchema num wt
    · rfl
    · exact absurd ((known_leaseGrantReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem leaseGrantReqStep_size {c c1 : LeaseGrantReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseGrantReqStep c num wt r = some (c1, r1)) :
    leaseGrantReqSize c1 + r1.length ≤ leaseGrantReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [leaseGrantReqStep_var c num hn] at h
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
      rcases hn with rfl | rfl <;> simp only [leaseGrantReqApplyK, leaseGrantReqSize, hu] <;>
        (repeat' split) <;> omega
  · rw [leaseGrantReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseGrantReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `LeaseGrantRequest`**: its size grows by at most the input's length. -/
theorem leaseGrantReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseGrantReqC), bs.length ≤ n →
    leaseGrantReqDecodeInto c bs = some c' → leaseGrantReqSize c' ≤ leaseGrantReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseGrantReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseGrantReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseGrantReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseGrantReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseGrantReqStep_size hst
        have hsuf := (leaseGrantReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseGrantRequest` is no bigger than its bytes.** -/
theorem leaseGrantReqDecodeC_size {bs : List w8} {c : LeaseGrantReqC} (h : leaseGrantReqDecodeC bs = some c) :
    leaseGrantReqSize c ≤ bs.length := by
  have := leaseGrantReqDecodeInto_size bs.length bs leaseGrantReqEmpty c (Nat.le_refl _) h
  simpa [leaseGrantReqSize, leaseGrantReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def leaseGrantReqMergeC (c src : LeaseGrantReqC) : LeaseGrantReqC :=
  ⟨if src.ttl = 0 then c.ttl else src.ttl, if src.id = 0 then c.id else src.id, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `LeaseGrantRequest{}`) holds exactly `src`. -/
theorem leaseGrantReqMergeC_empty (src : LeaseGrantReqC) : leaseGrantReqMergeC leaseGrantReqEmpty src = src := by
  rcases src with ⟨f1, f2, u⟩
  simp only [leaseGrantReqMergeC, leaseGrantReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = 0 <;> by_cases h2 : f2 = 0 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
