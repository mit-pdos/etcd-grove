/-
**The wire format of an `etcdserverpb.LeaseLeasesRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbLeaseLeasesRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message LeaseLeasesRequest {}

No fields (#37 S4.3 batch D; `LeaseKeepAliveRequest`'s files without its `ID`): the encoding is the
unknown fields verbatim, and the decoder keeps every record in the unknown fields.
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

/-- **A `LeaseLeasesRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure LeaseLeasesReqC where
  uf : List w8

/-- A `LeaseLeasesRequest`'s fields as `Wire.lean`'s records, in number order. -/
def leaseLeasesReqRecs (_c : LeaseLeasesReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `LeaseLeasesRequest` holding `c`.** -/
def leaseLeasesReqEnc (c : LeaseLeasesReqC) : List w8 := Wire.encode (leaseLeasesReqRecs c) c.uf

/-- **protobuf's size of a `LeaseLeasesRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def leaseLeasesReqSize (c : LeaseLeasesReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem leaseLeasesReqEnc_length (c : LeaseLeasesReqC) : (leaseLeasesReqEnc c).length = leaseLeasesReqSize c := by
  rfl

/-- **`leaseLeasesReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseLeasesReqEnc_unfold (c : LeaseLeasesReqC) :
    leaseLeasesReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def leaseLeasesReqApplyK (c : LeaseLeasesReqC) (_p : Nat × Wire.FVal) : LeaseLeasesReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def leaseLeasesReqMerge (c : LeaseLeasesReqC) (p : List (Nat × Wire.FVal) × List w8) : LeaseLeasesReqC :=
  { p.1.foldl leaseLeasesReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `LeaseLeasesRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseLeasesReqDecodeInto (c : LeaseLeasesReqC) (bs : List w8) : Option LeaseLeasesReqC :=
  (Wire.decode leaseLeasesReqSchema bs).map (leaseLeasesReqMerge c)

/-- The empty `LeaseLeasesRequest` (`LeaseLeasesRequest{}`). -/
def leaseLeasesReqEmpty : LeaseLeasesReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `LeaseLeasesRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def leaseLeasesReqDecodeC (bs : List w8) : Option LeaseLeasesReqC := leaseLeasesReqDecodeInto leaseLeasesReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def leaseLeasesReqStep (c : LeaseLeasesReqC) (num wt : Nat) (bs : List w8) : Option (LeaseLeasesReqC × List w8) :=
  if Wire.known leaseLeasesReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (leaseLeasesReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseLeasesReqApplyK_uf (c : LeaseLeasesReqC) (p : Nat × Wire.FVal) : (leaseLeasesReqApplyK c p).uf = c.uf := rfl

theorem foldl_leaseLeasesReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseLeasesReqC) (u : List w8),
    ks.foldl leaseLeasesReqApplyK { c with uf := u } = { ks.foldl leaseLeasesReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : LeaseLeasesReqC), ks.foldl leaseLeasesReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem leaseLeasesReqDecodeInto_nil (c : LeaseLeasesReqC) : leaseLeasesReqDecodeInto c [] = some c := by
  simp [leaseLeasesReqDecodeInto, Wire.decode_nil, leaseLeasesReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseLeasesReqDecodeInto_step (c : LeaseLeasesReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseLeasesReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseLeasesReqStep c num wt r with
          | none => none
          | some (c', r') => leaseLeasesReqDecodeInto c' r' := by
  unfold leaseLeasesReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseLeasesReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        try congr 1
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, leaseLeasesReqMerge, foldl_leaseLeasesReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem leaseLeasesReqDecodeC_uf {bs : List w8} {c : LeaseLeasesReqC} (h : leaseLeasesReqDecodeC bs = some c) :
    ufWire leaseLeasesReqSchema c.uf := by
  unfold leaseLeasesReqDecodeC leaseLeasesReqDecodeInto at h
  cases hd : Wire.decode leaseLeasesReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [leaseLeasesReqMerge, leaseLeasesReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem leaseLeasesReqRecs_ok (c : LeaseLeasesReqC)  :
    ∀ p ∈ leaseLeasesReqRecs c, Wire.RecOk leaseLeasesReqSchema p := by
  intro p hp
  simp [leaseLeasesReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `LeaseLeasesRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem leaseLeasesReqDecodeC_enc (c : LeaseLeasesReqC) (hu : ufWire leaseLeasesReqSchema c.uf)  :
    leaseLeasesReqDecodeC (leaseLeasesReqEnc c) = some c := by
  rw [leaseLeasesReqDecodeC, leaseLeasesReqDecodeInto, leaseLeasesReqEnc, Wire.decode_encode (leaseLeasesReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, leaseLeasesReqMerge, leaseLeasesReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [leaseLeasesReqEmpty, List.nil_append]

/-- What `leaseLeasesReqStep` leaves is a suffix of its input. -/
theorem leaseLeasesReqStep_drop {c c' : LeaseLeasesReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseLeasesReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseLeasesReqStep at h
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

theorem known_leaseLeasesReq (num wt : Nat) :
    Wire.known leaseLeasesReqSchema num wt = false := by
  simp [Wire.known, leaseLeasesReqSchema]

/-! ## `leaseLeasesReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem leaseLeasesReqStep_unknown (c : LeaseLeasesReqC) (num wt : Nat) (bs : List w8) :
    leaseLeasesReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseLeasesReqStep
  simp only [known_leaseLeasesReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem leaseLeasesReqStep_size {c c1 : LeaseLeasesReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseLeasesReqStep c num wt r = some (c1, r1)) :
    leaseLeasesReqSize c1 + r1.length ≤ leaseLeasesReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [leaseLeasesReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [leaseLeasesReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `LeaseLeasesRequest`**: its size grows by at most the input's length. -/
theorem leaseLeasesReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseLeasesReqC), bs.length ≤ n →
    leaseLeasesReqDecodeInto c bs = some c' → leaseLeasesReqSize c' ≤ leaseLeasesReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseLeasesReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseLeasesReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseLeasesReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseLeasesReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseLeasesReqStep_size hst
        have hsuf := (leaseLeasesReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseLeasesRequest` is no bigger than its bytes.** -/
theorem leaseLeasesReqDecodeC_size {bs : List w8} {c : LeaseLeasesReqC} (h : leaseLeasesReqDecodeC bs = some c) :
    leaseLeasesReqSize c ≤ bs.length := by
  have := leaseLeasesReqDecodeInto_size bs.length bs leaseLeasesReqEmpty c (Nat.le_refl _) h
  simpa [leaseLeasesReqSize, leaseLeasesReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def leaseLeasesReqMergeC (c src : LeaseLeasesReqC) : LeaseLeasesReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `LeaseLeasesRequest{}`) holds exactly `src`. -/
theorem leaseLeasesReqMergeC_empty (src : LeaseLeasesReqC) : leaseLeasesReqMergeC leaseLeasesReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [leaseLeasesReqMergeC, leaseLeasesReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
