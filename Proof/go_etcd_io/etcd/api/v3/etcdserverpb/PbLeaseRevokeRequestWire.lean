/-
**The wire format of an `etcdserverpb.LeaseRevokeRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbLeaseRevokeRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message LeaseRevokeRequest { int64 ID = 1; }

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

/-- **A `LeaseRevokeRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure LeaseRevokeReqC where
  id : w64
  uf : List w8

/-- A `LeaseRevokeRequest`'s fields as `Wire.lean`'s records, in number order. -/
def leaseRevokeReqRecs (c : LeaseRevokeReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.id)

/-- **The bytes protobuf-go writes for a `LeaseRevokeRequest` holding `c`.** -/
def leaseRevokeReqEnc (c : LeaseRevokeReqC) : List w8 := Wire.encode (leaseRevokeReqRecs c) c.uf

/-- **protobuf's size of a `LeaseRevokeRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def leaseRevokeReqSize (c : LeaseRevokeReqC) : Nat :=
  (if c.id = 0 then 0 else 1 + varintSize (uint.nat c.id)) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem leaseRevokeReqEnc_length (c : LeaseRevokeReqC) : (leaseRevokeReqEnc c).length = leaseRevokeReqSize c := by
  unfold leaseRevokeReqEnc leaseRevokeReqRecs leaseRevokeReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 1 (by decide)]
  have hx1 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  all_goals by_cases hl1 : c.id = 0
  all_goals first
    | simp only [hl1, show ¬ uint.nat c.id = 0 from fun h => hl1 (hx1.1 h), ite_false]
    | simp only [hl1, show uint.nat (0 : w64) = 0 from rfl, ite_true]

/-- **`leaseRevokeReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseRevokeReqEnc_unfold (c : LeaseRevokeReqC) :
    leaseRevokeReqEnc c =
      (if c.id = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.id)) ++ c.uf := by
  have hx1 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  unfold leaseRevokeReqEnc leaseRevokeReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold varF
  simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def leaseRevokeReqApplyK (c : LeaseRevokeReqC) (p : Nat × Wire.FVal) : LeaseRevokeReqC :=
  match p with
  | (1, .varint n) => { c with id := BitVec.ofNat 64 n }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def leaseRevokeReqMerge (c : LeaseRevokeReqC) (p : List (Nat × Wire.FVal) × List w8) : LeaseRevokeReqC :=
  { p.1.foldl leaseRevokeReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `LeaseRevokeRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseRevokeReqDecodeInto (c : LeaseRevokeReqC) (bs : List w8) : Option LeaseRevokeReqC :=
  (Wire.decode leaseRevokeReqSchema bs).map (leaseRevokeReqMerge c)

/-- The empty `LeaseRevokeRequest` (`LeaseRevokeRequest{}`). -/
def leaseRevokeReqEmpty : LeaseRevokeReqC := ⟨0, []⟩

/-- **`proto.Unmarshal` into a `LeaseRevokeRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def leaseRevokeReqDecodeC (bs : List w8) : Option LeaseRevokeReqC := leaseRevokeReqDecodeInto leaseRevokeReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def leaseRevokeReqStep (c : LeaseRevokeReqC) (num wt : Nat) (bs : List w8) : Option (LeaseRevokeReqC × List w8) :=
  if Wire.known leaseRevokeReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (leaseRevokeReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseRevokeReqApplyK_uf (c : LeaseRevokeReqC) (p : Nat × Wire.FVal) : (leaseRevokeReqApplyK c p).uf = c.uf := by
  unfold leaseRevokeReqApplyK; split <;> rfl

theorem foldl_leaseRevokeReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseRevokeReqC) (u : List w8),
    ks.foldl leaseRevokeReqApplyK { c with uf := u } = { ks.foldl leaseRevokeReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : leaseRevokeReqApplyK { c with uf := u } p = { leaseRevokeReqApplyK c p with uf := u } := by
      unfold leaseRevokeReqApplyK; split <;> rfl
    rw [this, ih]

theorem leaseRevokeReqDecodeInto_nil (c : LeaseRevokeReqC) : leaseRevokeReqDecodeInto c [] = some c := by
  simp [leaseRevokeReqDecodeInto, Wire.decode_nil, leaseRevokeReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseRevokeReqDecodeInto_step (c : LeaseRevokeReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseRevokeReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseRevokeReqStep c num wt r with
          | none => none
          | some (c', r') => leaseRevokeReqDecodeInto c' r' := by
  unfold leaseRevokeReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseRevokeReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseRevokeReqMerge, List.foldl_cons, leaseRevokeReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseRevokeReqMerge, foldl_leaseRevokeReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem leaseRevokeReqDecodeC_uf {bs : List w8} {c : LeaseRevokeReqC} (h : leaseRevokeReqDecodeC bs = some c) :
    ufWire leaseRevokeReqSchema c.uf := by
  unfold leaseRevokeReqDecodeC leaseRevokeReqDecodeInto at h
  cases hd : Wire.decode leaseRevokeReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [leaseRevokeReqMerge, leaseRevokeReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem leaseRevokeReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseRevokeReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk leaseRevokeReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem leaseRevokeReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseRevokeReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk leaseRevokeReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem leaseRevokeReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseRevokeReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk leaseRevokeReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem leaseRevokeReqRecs_ok (c : LeaseRevokeReqC)  :
    ∀ p ∈ leaseRevokeReqRecs c, Wire.RecOk leaseRevokeReqSchema p := by
  intro p hp
  simp only [leaseRevokeReqRecs, List.mem_append] at hp
  exact leaseRevokeReqVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp

theorem foldl_leaseRevokeReq_id (c : LeaseRevokeReqC) (x : w64) :
    (varF 1 (uint.nat x)).foldl leaseRevokeReqApplyK c = if x = 0 then c else { c with id := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, leaseRevokeReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

/-- **`proto.Unmarshal` decodes a `LeaseRevokeRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem leaseRevokeReqDecodeC_enc (c : LeaseRevokeReqC) (hu : ufWire leaseRevokeReqSchema c.uf)  :
    leaseRevokeReqDecodeC (leaseRevokeReqEnc c) = some c := by
  rw [leaseRevokeReqDecodeC, leaseRevokeReqDecodeInto, leaseRevokeReqEnc, Wire.decode_encode (leaseRevokeReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, leaseRevokeReqMerge, leaseRevokeReqRecs, List.foldl_append,
    foldl_leaseRevokeReq_id]
  rcases c with ⟨f1, u⟩
  simp only [leaseRevokeReqEmpty, List.nil_append]
  by_cases h1 : f1 = 0 <;> simp_all

/-- What `leaseRevokeReqStep` leaves is a suffix of its input. -/
theorem leaseRevokeReqStep_drop {c c' : LeaseRevokeReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseRevokeReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseRevokeReqStep at h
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

theorem known_leaseRevokeReq (num wt : Nat) :
    Wire.known leaseRevokeReqSchema num wt = true ↔ num = 1 ∧ wt = 0 := by
  simp only [Wire.known, leaseRevokeReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `leaseRevokeReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem leaseRevokeReqStep_var (c : LeaseRevokeReqC) (num : Nat) (hn : num = 1)
    (bs : List w8) :
    leaseRevokeReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (leaseRevokeReqApplyK c (num, .varint p.1), p.2) := by
  unfold leaseRevokeReqStep
  have : Wire.known leaseRevokeReqSchema num 0 = true := (known_leaseRevokeReq num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseRevokeReqStep_unknown (c : LeaseRevokeReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 0)) :
    leaseRevokeReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseRevokeReqStep
  have : Wire.known leaseRevokeReqSchema num wt = false := by
    cases hk : Wire.known leaseRevokeReqSchema num wt
    · rfl
    · exact absurd ((known_leaseRevokeReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem leaseRevokeReqStep_size {c c1 : LeaseRevokeReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseRevokeReqStep c num wt r = some (c1, r1)) :
    leaseRevokeReqSize c1 + r1.length ≤ leaseRevokeReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [leaseRevokeReqStep_var c num hn] at h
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
      rcases hn with rfl <;> simp only [leaseRevokeReqApplyK, leaseRevokeReqSize, hu] <;>
        (repeat' split) <;> omega
  · rw [leaseRevokeReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseRevokeReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `LeaseRevokeRequest`**: its size grows by at most the input's length. -/
theorem leaseRevokeReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseRevokeReqC), bs.length ≤ n →
    leaseRevokeReqDecodeInto c bs = some c' → leaseRevokeReqSize c' ≤ leaseRevokeReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseRevokeReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseRevokeReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseRevokeReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseRevokeReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseRevokeReqStep_size hst
        have hsuf := (leaseRevokeReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseRevokeRequest` is no bigger than its bytes.** -/
theorem leaseRevokeReqDecodeC_size {bs : List w8} {c : LeaseRevokeReqC} (h : leaseRevokeReqDecodeC bs = some c) :
    leaseRevokeReqSize c ≤ bs.length := by
  have := leaseRevokeReqDecodeInto_size bs.length bs leaseRevokeReqEmpty c (Nat.le_refl _) h
  simpa [leaseRevokeReqSize, leaseRevokeReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def leaseRevokeReqMergeC (c src : LeaseRevokeReqC) : LeaseRevokeReqC :=
  ⟨if src.id = 0 then c.id else src.id, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `LeaseRevokeRequest{}`) holds exactly `src`. -/
theorem leaseRevokeReqMergeC_empty (src : LeaseRevokeReqC) : leaseRevokeReqMergeC leaseRevokeReqEmpty src = src := by
  rcases src with ⟨f1, u⟩
  simp only [leaseRevokeReqMergeC, leaseRevokeReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = 0 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
