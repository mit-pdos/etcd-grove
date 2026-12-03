/-
**The wire format of an `etcdserverpb.LeaseTimeToLiveRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbLeaseTimeToLiveRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message LeaseTimeToLiveRequest { int64 ID = 1;  bool keys = 2; }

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

/-- **A `LeaseTimeToLiveRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure LeaseTTLReqC where
  id : w64
  keys : Bool
  uf : List w8

/-- A `LeaseTimeToLiveRequest`'s fields as `Wire.lean`'s records, in number order. -/
def leaseTTLReqRecs (c : LeaseTTLReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.id) ++ boolF 2 c.keys

/-- **The bytes protobuf-go writes for a `LeaseTimeToLiveRequest` holding `c`.** -/
def leaseTTLReqEnc (c : LeaseTTLReqC) : List w8 := Wire.encode (leaseTTLReqRecs c) c.uf

/-- **protobuf's size of a `LeaseTimeToLiveRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def leaseTTLReqSize (c : LeaseTTLReqC) : Nat :=
  (if c.id = 0 then 0 else 1 + varintSize (uint.nat c.id)) + (if c.keys then 2 else 0) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem leaseTTLReqEnc_length (c : LeaseTTLReqC) : (leaseTTLReqEnc c).length = leaseTTLReqSize c := by
  unfold leaseTTLReqEnc leaseTTLReqRecs leaseTTLReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 1 (by decide), boolF_length 2 (by decide)]
  have hx1 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  all_goals by_cases hl1 : c.id = 0
  all_goals first
    | simp only [hl1, show ¬ uint.nat c.id = 0 from fun h => hl1 (hx1.1 h), ite_false]
    | simp only [hl1, show uint.nat (0 : w64) = 0 from rfl, ite_true]

/-- **`leaseTTLReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseTTLReqEnc_unfold (c : LeaseTTLReqC) :
    leaseTTLReqEnc c =
      (if c.id = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.id)) ++
      (if c.keys then Wire.tag 2 0 ++ varintEnc 1 else []) ++ c.uf := by
  have hx1 : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  unfold leaseTTLReqEnc leaseTTLReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold boolF varF
  cases c.keys <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def leaseTTLReqApplyK (c : LeaseTTLReqC) (p : Nat × Wire.FVal) : LeaseTTLReqC :=
  match p with
  | (1, .varint n) => { c with id := BitVec.ofNat 64 n }
  | (2, .varint n) => { c with keys := decide (n ≠ 0) }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def leaseTTLReqMerge (c : LeaseTTLReqC) (p : List (Nat × Wire.FVal) × List w8) : LeaseTTLReqC :=
  { p.1.foldl leaseTTLReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `LeaseTimeToLiveRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseTTLReqDecodeInto (c : LeaseTTLReqC) (bs : List w8) : Option LeaseTTLReqC :=
  (Wire.decode leaseTTLReqSchema bs).map (leaseTTLReqMerge c)

/-- The empty `LeaseTimeToLiveRequest` (`LeaseTimeToLiveRequest{}`). -/
def leaseTTLReqEmpty : LeaseTTLReqC := ⟨0, false, []⟩

/-- **`proto.Unmarshal` into a `LeaseTimeToLiveRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def leaseTTLReqDecodeC (bs : List w8) : Option LeaseTTLReqC := leaseTTLReqDecodeInto leaseTTLReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def leaseTTLReqStep (c : LeaseTTLReqC) (num wt : Nat) (bs : List w8) : Option (LeaseTTLReqC × List w8) :=
  if Wire.known leaseTTLReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (leaseTTLReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseTTLReqApplyK_uf (c : LeaseTTLReqC) (p : Nat × Wire.FVal) : (leaseTTLReqApplyK c p).uf = c.uf := by
  unfold leaseTTLReqApplyK; split <;> rfl

theorem foldl_leaseTTLReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseTTLReqC) (u : List w8),
    ks.foldl leaseTTLReqApplyK { c with uf := u } = { ks.foldl leaseTTLReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : leaseTTLReqApplyK { c with uf := u } p = { leaseTTLReqApplyK c p with uf := u } := by
      unfold leaseTTLReqApplyK; split <;> rfl
    rw [this, ih]

theorem leaseTTLReqDecodeInto_nil (c : LeaseTTLReqC) : leaseTTLReqDecodeInto c [] = some c := by
  simp [leaseTTLReqDecodeInto, Wire.decode_nil, leaseTTLReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseTTLReqDecodeInto_step (c : LeaseTTLReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseTTLReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseTTLReqStep c num wt r with
          | none => none
          | some (c', r') => leaseTTLReqDecodeInto c' r' := by
  unfold leaseTTLReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseTTLReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseTTLReqMerge, List.foldl_cons, leaseTTLReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseTTLReqMerge, foldl_leaseTTLReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem leaseTTLReqDecodeC_uf {bs : List w8} {c : LeaseTTLReqC} (h : leaseTTLReqDecodeC bs = some c) :
    ufWire leaseTTLReqSchema c.uf := by
  unfold leaseTTLReqDecodeC leaseTTLReqDecodeInto at h
  cases hd : Wire.decode leaseTTLReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [leaseTTLReqMerge, leaseTTLReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem leaseTTLReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseTTLReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk leaseTTLReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem leaseTTLReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseTTLReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk leaseTTLReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem leaseTTLReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known leaseTTLReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk leaseTTLReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem leaseTTLReqRecs_ok (c : LeaseTTLReqC)  :
    ∀ p ∈ leaseTTLReqRecs c, Wire.RecOk leaseTTLReqSchema p := by
  intro p hp
  simp only [leaseTTLReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · exact leaseTTLReqVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp
  · exact leaseTTLReqBoolF_ok 2 (by decide) (by decide) (by decide) _ p hp

theorem foldl_leaseTTLReq_revision (c : LeaseTTLReqC) (x : w64) :
    (varF 1 (uint.nat x)).foldl leaseTTLReqApplyK c = if x = 0 then c else { c with id := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, leaseTTLReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

theorem foldl_leaseTTLReq_physical (c : LeaseTTLReqC) (b : Bool) :
    (boolF 2 b).foldl leaseTTLReqApplyK c = if b then { c with keys := true } else c := by
  unfold boolF; cases b <;> rfl

/-- **`proto.Unmarshal` decodes a `LeaseTimeToLiveRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem leaseTTLReqDecodeC_enc (c : LeaseTTLReqC) (hu : ufWire leaseTTLReqSchema c.uf)  :
    leaseTTLReqDecodeC (leaseTTLReqEnc c) = some c := by
  rw [leaseTTLReqDecodeC, leaseTTLReqDecodeInto, leaseTTLReqEnc, Wire.decode_encode (leaseTTLReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, leaseTTLReqMerge, leaseTTLReqRecs, List.foldl_append,
    foldl_leaseTTLReq_revision, foldl_leaseTTLReq_physical]
  rcases c with ⟨f1, f2, u⟩
  simp only [leaseTTLReqEmpty, List.nil_append]
  by_cases h1 : f1 = 0 <;> cases f2 <;> simp_all

/-- What `leaseTTLReqStep` leaves is a suffix of its input. -/
theorem leaseTTLReqStep_drop {c c' : LeaseTTLReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseTTLReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseTTLReqStep at h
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

theorem known_leaseTTLReq (num wt : Nat) :
    Wire.known leaseTTLReqSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 0 := by
  simp only [Wire.known, leaseTTLReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `leaseTTLReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem leaseTTLReqStep_var (c : LeaseTTLReqC) (num : Nat) (hn : num = 1 ∨ num = 2)
    (bs : List w8) :
    leaseTTLReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (leaseTTLReqApplyK c (num, .varint p.1), p.2) := by
  unfold leaseTTLReqStep
  have : Wire.known leaseTTLReqSchema num 0 = true := (known_leaseTTLReq num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseTTLReqStep_unknown (c : LeaseTTLReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 0)) :
    leaseTTLReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseTTLReqStep
  have : Wire.known leaseTTLReqSchema num wt = false := by
    cases hk : Wire.known leaseTTLReqSchema num wt
    · rfl
    · exact absurd ((known_leaseTTLReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem leaseTTLReqStep_size {c c1 : LeaseTTLReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseTTLReqStep c num wt r = some (c1, r1)) :
    leaseTTLReqSize c1 + r1.length ≤ leaseTTLReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [leaseTTLReqStep_var c num hn] at h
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
      rcases hn with rfl | rfl <;> simp only [leaseTTLReqApplyK, leaseTTLReqSize, hu] <;>
        (repeat' split) <;> omega
  · rw [leaseTTLReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseTTLReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `LeaseTimeToLiveRequest`**: its size grows by at most the input's length. -/
theorem leaseTTLReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseTTLReqC), bs.length ≤ n →
    leaseTTLReqDecodeInto c bs = some c' → leaseTTLReqSize c' ≤ leaseTTLReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseTTLReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseTTLReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseTTLReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseTTLReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseTTLReqStep_size hst
        have hsuf := (leaseTTLReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseTimeToLiveRequest` is no bigger than its bytes.** -/
theorem leaseTTLReqDecodeC_size {bs : List w8} {c : LeaseTTLReqC} (h : leaseTTLReqDecodeC bs = some c) :
    leaseTTLReqSize c ≤ bs.length := by
  have := leaseTTLReqDecodeInto_size bs.length bs leaseTTLReqEmpty c (Nat.le_refl _) h
  simpa [leaseTTLReqSize, leaseTTLReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def leaseTTLReqMergeC (c src : LeaseTTLReqC) : LeaseTTLReqC :=
  ⟨if src.id = 0 then c.id else src.id, src.keys || c.keys, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `LeaseTimeToLiveRequest{}`) holds exactly `src`. -/
theorem leaseTTLReqMergeC_empty (src : LeaseTTLReqC) : leaseTTLReqMergeC leaseTTLReqEmpty src = src := by
  rcases src with ⟨f1, f2, u⟩
  simp only [leaseTTLReqMergeC, leaseTTLReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = 0 <;> cases f2 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
