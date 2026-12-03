/-
**The wire format of an `etcdserverpb.WatchCancelRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbWatchCancelRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message WatchCancelRequest { int64 watch_id = 1; }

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

/-- **A `WatchCancelRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure WatchCancelReqC where
  watchId : w64
  uf : List w8

/-- A `WatchCancelRequest`'s fields as `Wire.lean`'s records, in number order. -/
def watchCancelReqRecs (c : WatchCancelReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.watchId)

/-- **The bytes protobuf-go writes for a `WatchCancelRequest` holding `c`.** -/
def watchCancelReqEnc (c : WatchCancelReqC) : List w8 := Wire.encode (watchCancelReqRecs c) c.uf

/-- **protobuf's size of a `WatchCancelRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def watchCancelReqSize (c : WatchCancelReqC) : Nat :=
  (if c.watchId = 0 then 0 else 1 + varintSize (uint.nat c.watchId)) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem watchCancelReqEnc_length (c : WatchCancelReqC) : (watchCancelReqEnc c).length = watchCancelReqSize c := by
  unfold watchCancelReqEnc watchCancelReqRecs watchCancelReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 1 (by decide)]
  have hx1 : (uint.nat c.watchId = 0) ↔ c.watchId = 0 := uint_nat_eq_zero c.watchId
  all_goals by_cases hl1 : c.watchId = 0
  all_goals first
    | simp only [hl1, show ¬ uint.nat c.watchId = 0 from fun h => hl1 (hx1.1 h), ite_false]
    | simp only [hl1, show uint.nat (0 : w64) = 0 from rfl, ite_true]

/-- **`watchCancelReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem watchCancelReqEnc_unfold (c : WatchCancelReqC) :
    watchCancelReqEnc c =
      (if c.watchId = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.watchId)) ++ c.uf := by
  have hx1 : (uint.nat c.watchId = 0) ↔ c.watchId = 0 := uint_nat_eq_zero c.watchId
  unfold watchCancelReqEnc watchCancelReqRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold varF
  simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def watchCancelReqApplyK (c : WatchCancelReqC) (p : Nat × Wire.FVal) : WatchCancelReqC :=
  match p with
  | (1, .varint n) => { c with watchId := BitVec.ofNat 64 n }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def watchCancelReqMerge (c : WatchCancelReqC) (p : List (Nat × Wire.FVal) × List w8) : WatchCancelReqC :=
  { p.1.foldl watchCancelReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `WatchCancelRequest` holding `c`** (merging), or `none` where it errs. -/
def watchCancelReqDecodeInto (c : WatchCancelReqC) (bs : List w8) : Option WatchCancelReqC :=
  (Wire.decode watchCancelReqSchema bs).map (watchCancelReqMerge c)

/-- The empty `WatchCancelRequest` (`WatchCancelRequest{}`). -/
def watchCancelReqEmpty : WatchCancelReqC := ⟨0, []⟩

/-- **`proto.Unmarshal` into a `WatchCancelRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def watchCancelReqDecodeC (bs : List w8) : Option WatchCancelReqC := watchCancelReqDecodeInto watchCancelReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def watchCancelReqStep (c : WatchCancelReqC) (num wt : Nat) (bs : List w8) : Option (WatchCancelReqC × List w8) :=
  if Wire.known watchCancelReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (watchCancelReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem watchCancelReqApplyK_uf (c : WatchCancelReqC) (p : Nat × Wire.FVal) : (watchCancelReqApplyK c p).uf = c.uf := by
  unfold watchCancelReqApplyK; split <;> rfl

theorem foldl_watchCancelReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : WatchCancelReqC) (u : List w8),
    ks.foldl watchCancelReqApplyK { c with uf := u } = { ks.foldl watchCancelReqApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : watchCancelReqApplyK { c with uf := u } p = { watchCancelReqApplyK c p with uf := u } := by
      unfold watchCancelReqApplyK; split <;> rfl
    rw [this, ih]

theorem watchCancelReqDecodeInto_nil (c : WatchCancelReqC) : watchCancelReqDecodeInto c [] = some c := by
  simp [watchCancelReqDecodeInto, Wire.decode_nil, watchCancelReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem watchCancelReqDecodeInto_step (c : WatchCancelReqC) (bs : List w8) (hne : bs ≠ []) :
    watchCancelReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match watchCancelReqStep c num wt r with
          | none => none
          | some (c', r') => watchCancelReqDecodeInto c' r' := by
  unfold watchCancelReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold watchCancelReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, watchCancelReqMerge, List.foldl_cons, watchCancelReqApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, watchCancelReqMerge, foldl_watchCancelReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem watchCancelReqDecodeC_uf {bs : List w8} {c : WatchCancelReqC} (h : watchCancelReqDecodeC bs = some c) :
    ufWire watchCancelReqSchema c.uf := by
  unfold watchCancelReqDecodeC watchCancelReqDecodeInto at h
  cases hd : Wire.decode watchCancelReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [watchCancelReqMerge, watchCancelReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem watchCancelReqLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known watchCancelReqSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk watchCancelReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem watchCancelReqVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known watchCancelReqSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk watchCancelReqSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem watchCancelReqBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known watchCancelReqSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk watchCancelReqSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem watchCancelReqRecs_ok (c : WatchCancelReqC)  :
    ∀ p ∈ watchCancelReqRecs c, Wire.RecOk watchCancelReqSchema p := by
  intro p hp
  simp only [watchCancelReqRecs, List.mem_append] at hp
  exact watchCancelReqVarF_ok 1 (by decide) (by decide) (by decide) _ (by simp [uint.nat]; omega) p hp

theorem foldl_watchCancelReq_watchId (c : WatchCancelReqC) (x : w64) :
    (varF 1 (uint.nat x)).foldl watchCancelReqApplyK c = if x = 0 then c else { c with watchId := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, watchCancelReqApplyK]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

/-- **`proto.Unmarshal` decodes a `WatchCancelRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem watchCancelReqDecodeC_enc (c : WatchCancelReqC) (hu : ufWire watchCancelReqSchema c.uf)  :
    watchCancelReqDecodeC (watchCancelReqEnc c) = some c := by
  rw [watchCancelReqDecodeC, watchCancelReqDecodeInto, watchCancelReqEnc, Wire.decode_encode (watchCancelReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, watchCancelReqMerge, watchCancelReqRecs, List.foldl_append,
    foldl_watchCancelReq_watchId]
  rcases c with ⟨f1, u⟩
  simp only [watchCancelReqEmpty, List.nil_append]
  by_cases h1 : f1 = 0 <;> simp_all

/-- What `watchCancelReqStep` leaves is a suffix of its input. -/
theorem watchCancelReqStep_drop {c c' : WatchCancelReqC} {num wt : Nat} {bs r : List w8}
    (h : watchCancelReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold watchCancelReqStep at h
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

theorem known_watchCancelReq (num wt : Nat) :
    Wire.known watchCancelReqSchema num wt = true ↔ num = 1 ∧ wt = 0 := by
  simp only [Wire.known, watchCancelReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `watchCancelReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem watchCancelReqStep_var (c : WatchCancelReqC) (num : Nat) (hn : num = 1)
    (bs : List w8) :
    watchCancelReqStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (watchCancelReqApplyK c (num, .varint p.1), p.2) := by
  unfold watchCancelReqStep
  have : Wire.known watchCancelReqSchema num 0 = true := (known_watchCancelReq num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem watchCancelReqStep_unknown (c : WatchCancelReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 0)) :
    watchCancelReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold watchCancelReqStep
  have : Wire.known watchCancelReqSchema num wt = false := by
    cases hk : Wire.known watchCancelReqSchema num wt
    · rfl
    · exact absurd ((known_watchCancelReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem watchCancelReqStep_size {c c1 : WatchCancelReqC} {num wt : Nat} {r r1 : List w8}
    (h : watchCancelReqStep c num wt r = some (c1, r1)) :
    watchCancelReqSize c1 + r1.length ≤ watchCancelReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [watchCancelReqStep_var c num hn] at h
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
      rcases hn with rfl <;> simp only [watchCancelReqApplyK, watchCancelReqSize, hu] <;>
        (repeat' split) <;> omega
  · rw [watchCancelReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [watchCancelReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `WatchCancelRequest`**: its size grows by at most the input's length. -/
theorem watchCancelReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : WatchCancelReqC), bs.length ≤ n →
    watchCancelReqDecodeInto c bs = some c' → watchCancelReqSize c' ≤ watchCancelReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [watchCancelReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [watchCancelReqDecodeInto_nil] at h
      cases h; simp
    rw [watchCancelReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : watchCancelReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := watchCancelReqStep_size hst
        have hsuf := (watchCancelReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `WatchCancelRequest` is no bigger than its bytes.** -/
theorem watchCancelReqDecodeC_size {bs : List w8} {c : WatchCancelReqC} (h : watchCancelReqDecodeC bs = some c) :
    watchCancelReqSize c ≤ bs.length := by
  have := watchCancelReqDecodeInto_size bs.length bs watchCancelReqEmpty c (Nat.le_refl _) h
  simpa [watchCancelReqSize, watchCancelReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def watchCancelReqMergeC (c src : WatchCancelReqC) : WatchCancelReqC :=
  ⟨if src.watchId = 0 then c.watchId else src.watchId, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `WatchCancelRequest{}`) holds exactly `src`. -/
theorem watchCancelReqMergeC_empty (src : WatchCancelReqC) : watchCancelReqMergeC watchCancelReqEmpty src = src := by
  rcases src with ⟨f1, u⟩
  simp only [watchCancelReqMergeC, watchCancelReqEmpty, Bool.or_false, List.nil_append]
  by_cases h1 : f1 = 0 <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
