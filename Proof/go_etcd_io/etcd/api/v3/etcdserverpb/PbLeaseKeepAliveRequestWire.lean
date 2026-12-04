/-
**The wire format of an `etcdserverpb.LeaseKeepAliveRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbLeaseKeepAliveRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message LeaseKeepAliveRequest { int64 ID = 1; }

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

/-- **A `LeaseKeepAliveRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure LeaseKeepAliveReqC where
  id : w64
  uf : List w8

/-- A `LeaseKeepAliveRequest`'s fields as `Wire.lean`'s records, in number order. -/
def leaseKeepAliveReqRecs (c : LeaseKeepAliveReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.id)

/-- **The bytes protobuf-go writes for a `LeaseKeepAliveRequest` holding `c`.** -/
def leaseKeepAliveReqEnc (c : LeaseKeepAliveReqC) : List w8 := Wire.encode (leaseKeepAliveReqRecs c) c.uf

/-- **protobuf's size of a `LeaseKeepAliveRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def leaseKeepAliveReqSize (c : LeaseKeepAliveReqC) : Nat :=
  (if c.id = 0 then 0 else 1 + varintSize (uint.nat c.id)) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem leaseKeepAliveReqEnc_length (c : LeaseKeepAliveReqC) : (leaseKeepAliveReqEnc c).length = leaseKeepAliveReqSize c := by
  unfold leaseKeepAliveReqEnc leaseKeepAliveReqRecs leaseKeepAliveReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 1 (by decide)]
  have hx1 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  all_goals by_cases hl1 : c.id = 0
  all_goals first
    | simp only [hl1, show ¬ uint.nat c.id = 0 from fun h => hl1 (hx1.1 h), ite_false]
    | simp only [hl1, show uint.nat (0 : w64) = 0 from rfl, ite_true]

/-- **`leaseKeepAliveReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseKeepAliveReqEnc_unfold (c : LeaseKeepAliveReqC) :
    leaseKeepAliveReqEnc c =
      (if c.id = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.id)) ++ c.uf := by
  have hx1 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  unfold leaseKeepAliveReqEnc leaseKeepAliveReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold varF
  simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def leaseKeepAliveReqApplyK (c : LeaseKeepAliveReqC) (p : Nat × Wire.FVal) : LeaseKeepAliveReqC :=
  match p with
  | (1, .varint n) => { c with id := BitVec.ofNat 64 n }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def leaseKeepAliveReqMerge (c : LeaseKeepAliveReqC) (p : List (Nat × Wire.FVal) × List w8) : LeaseKeepAliveReqC :=
  { p.1.foldl leaseKeepAliveReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `LeaseKeepAliveRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseKeepAliveReqDecodeInto (c : LeaseKeepAliveReqC) (bs : List w8) : Option LeaseKeepAliveReqC :=
  (Wire.decode leaseKeepAliveReqSchema bs).map (leaseKeepAliveReqMerge c)

/-- The empty `LeaseKeepAliveRequest` (`LeaseKeepAliveRequest{}`). -/
def leaseKeepAliveReqEmpty : LeaseKeepAliveReqC := ⟨0, []⟩

/-- **`proto.Unmarshal` into a `LeaseKeepAliveRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def leaseKeepAliveReqDecodeC (bs : List w8) : Option LeaseKeepAliveReqC := leaseKeepAliveReqDecodeInto leaseKeepAliveReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def leaseKeepAliveReqStep (c : LeaseKeepAliveReqC) (num wt : Nat) (bs : List w8) : Option (LeaseKeepAliveReqC × List w8) :=
  if Wire.known leaseKeepAliveReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (leaseKeepAliveReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseKeepAliveReqApplyK_uf (c : LeaseKeepAliveReqC) (p : Nat × Wire.FVal) : (leaseKeepAliveReqApplyK c p).uf = c.uf := by
  unfold leaseKeepAliveReqApplyK; split <;> rfl

theorem foldl_leaseKeepAliveReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseKeepAliveReqC) (u : List w8),
    ks.foldl leaseKeepAliveReqApplyK { c with uf := u } = { ks.foldl leaseKeepAliveReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : leaseKeepAliveReqApplyK { c with uf := u } p = { leaseKeepAliveReqApplyK c p with uf := u } := by
      unfold leaseKeepAliveReqApplyK; split <;> rfl
    rw [this, ih]

theorem leaseKeepAliveReqDecodeInto_nil (c : LeaseKeepAliveReqC) : leaseKeepAliveReqDecodeInto c [] = some c := by
  simp [leaseKeepAliveReqDecodeInto, Wire.decode_nil, leaseKeepAliveReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseKeepAliveReqDecodeInto_step (c : LeaseKeepAliveReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseKeepAliveReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseKeepAliveReqStep c num wt r with
          | none => none
          | some (c', r') => leaseKeepAliveReqDecodeInto c' r' := by
  unfold leaseKeepAliveReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseKeepAliveReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseKeepAliveReqMerge, List.foldl_cons, leaseKeepAliveReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseKeepAliveReqMerge, foldl_leaseKeepAliveReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem leaseKeepAliveReqDecodeC_uf {bs : List w8} {c : LeaseKeepAliveReqC} (h : leaseKeepAliveReqDecodeC bs = some c) :
    ufWire leaseKeepAliveReqSchema c.uf := by
  unfold leaseKeepAliveReqDecodeC leaseKeepAliveReqDecodeInto at h
  cases hd : Wire.decode leaseKeepAliveReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [leaseKeepAliveReqMerge, leaseKeepAliveReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem leaseKeepAliveReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseKeepAliveReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk leaseKeepAliveReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem leaseKeepAliveReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseKeepAliveReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk leaseKeepAliveReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem leaseKeepAliveReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseKeepAliveReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk leaseKeepAliveReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem leaseKeepAliveReqRecs_ok (c : LeaseKeepAliveReqC)  :
    ∀ p ∈ leaseKeepAliveReqRecs c, Wire.RecOk leaseKeepAliveReqSchema p := by
  intro p hp
  simp only [leaseKeepAliveReqRecs, List.mem_append] at hp
  exact leaseKeepAliveReqVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp

theorem foldl_leaseKeepAliveReq_id (c : LeaseKeepAliveReqC) (x : w64) :
    (varF 1 (uint.nat x)).foldl leaseKeepAliveReqApplyK c = if x = 0 then c else { c with id := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, leaseKeepAliveReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

/-- **`proto.Unmarshal` decodes a `LeaseKeepAliveRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem leaseKeepAliveReqDecodeC_enc (c : LeaseKeepAliveReqC) (hu : ufWire leaseKeepAliveReqSchema c.uf)  :
    leaseKeepAliveReqDecodeC (leaseKeepAliveReqEnc c) = some c := by
  rw [leaseKeepAliveReqDecodeC, leaseKeepAliveReqDecodeInto, leaseKeepAliveReqEnc, Wire.decode_encode (leaseKeepAliveReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, leaseKeepAliveReqMerge, leaseKeepAliveReqRecs, List.foldl_append,
    foldl_leaseKeepAliveReq_id]
  rcases c with ⟨f1, u⟩
  simp only [leaseKeepAliveReqEmpty, List.nil_append]
  by_cases h1 : f1 = 0 <;> simp_all

/-- What `leaseKeepAliveReqStep` leaves is a suffix of its input. -/
theorem leaseKeepAliveReqStep_drop {c c' : LeaseKeepAliveReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseKeepAliveReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseKeepAliveReqStep at h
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

theorem known_leaseKeepAliveReq (num wt : Nat) :
    Wire.known leaseKeepAliveReqSchema num wt = true ↔ num = 1 ∧ wt = 0 := by
  simp only [Wire.known, leaseKeepAliveReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `leaseKeepAliveReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem leaseKeepAliveReqStep_var (c : LeaseKeepAliveReqC) (num : Nat) (hn : num = 1)
    (bs : List w8) :
    leaseKeepAliveReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (leaseKeepAliveReqApplyK c (num, .varint p.1), p.2) := by
  unfold leaseKeepAliveReqStep
  have : Wire.known leaseKeepAliveReqSchema num 0 = true := (known_leaseKeepAliveReq num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseKeepAliveReqStep_unknown (c : LeaseKeepAliveReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 0)) :
    leaseKeepAliveReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseKeepAliveReqStep
  have : Wire.known leaseKeepAliveReqSchema num wt = false := by
    cases hk : Wire.known leaseKeepAliveReqSchema num wt
    · rfl
    · exact absurd ((known_leaseKeepAliveReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem leaseKeepAliveReqStep_size {c c1 : LeaseKeepAliveReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseKeepAliveReqStep c num wt r = some (c1, r1)) :
    leaseKeepAliveReqSize c1 + r1.length ≤ leaseKeepAliveReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [leaseKeepAliveReqStep_var c num hn] at h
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
      rcases hn with rfl <;> simp only [leaseKeepAliveReqApplyK, leaseKeepAliveReqSize, hu] <;>
        (repeat' split) <;> omega
  · rw [leaseKeepAliveReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseKeepAliveReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `LeaseKeepAliveRequest`**: its size grows by at most the input's length. -/
theorem leaseKeepAliveReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseKeepAliveReqC), bs.length ≤ n →
    leaseKeepAliveReqDecodeInto c bs = some c' → leaseKeepAliveReqSize c' ≤ leaseKeepAliveReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseKeepAliveReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseKeepAliveReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseKeepAliveReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseKeepAliveReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseKeepAliveReqStep_size hst
        have hsuf := (leaseKeepAliveReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseKeepAliveRequest` is no bigger than its bytes.** -/
theorem leaseKeepAliveReqDecodeC_size {bs : List w8} {c : LeaseKeepAliveReqC} (h : leaseKeepAliveReqDecodeC bs = some c) :
    leaseKeepAliveReqSize c ≤ bs.length := by
  have := leaseKeepAliveReqDecodeInto_size bs.length bs leaseKeepAliveReqEmpty c (Nat.le_refl _) h
  simpa [leaseKeepAliveReqSize, leaseKeepAliveReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def leaseKeepAliveReqMergeC (c src : LeaseKeepAliveReqC) : LeaseKeepAliveReqC :=
  ⟨if src.id = 0 then c.id else src.id, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `LeaseKeepAliveRequest{}`) holds exactly `src`. -/
theorem leaseKeepAliveReqMergeC_empty (src : LeaseKeepAliveReqC) : leaseKeepAliveReqMergeC leaseKeepAliveReqEmpty src = src := by
  rcases src with ⟨f1, u⟩
  simp only [leaseKeepAliveReqMergeC, leaseKeepAliveReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = 0 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
