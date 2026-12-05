/-
**The wire format of an `etcdserverpb.SnapshotRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbSnapshotRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message SnapshotRequest {}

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

/-- **A `SnapshotRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure SnapshotReqC where
  uf : List w8

/-- A `SnapshotRequest`'s fields as `Wire.lean`'s records, in number order. -/
def snapshotReqRecs (_c : SnapshotReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `SnapshotRequest` holding `c`.** -/
def snapshotReqEnc (c : SnapshotReqC) : List w8 := Wire.encode (snapshotReqRecs c) c.uf

/-- **protobuf's size of a `SnapshotRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def snapshotReqSize (c : SnapshotReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem snapshotReqEnc_length (c : SnapshotReqC) : (snapshotReqEnc c).length = snapshotReqSize c := by
  rfl

/-- **`snapshotReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem snapshotReqEnc_unfold (c : SnapshotReqC) :
    snapshotReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def snapshotReqApplyK (c : SnapshotReqC) (_p : Nat × Wire.FVal) : SnapshotReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def snapshotReqMerge (c : SnapshotReqC) (p : List (Nat × Wire.FVal) × List w8) : SnapshotReqC :=
  { p.1.foldl snapshotReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `SnapshotRequest` holding `c`** (merging), or `none` where it errs. -/
def snapshotReqDecodeInto (c : SnapshotReqC) (bs : List w8) : Option SnapshotReqC :=
  (Wire.decode snapshotReqSchema bs).map (snapshotReqMerge c)

/-- The empty `SnapshotRequest` (`SnapshotRequest{}`). -/
def snapshotReqEmpty : SnapshotReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `SnapshotRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def snapshotReqDecodeC (bs : List w8) : Option SnapshotReqC := snapshotReqDecodeInto snapshotReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def snapshotReqStep (c : SnapshotReqC) (num wt : Nat) (bs : List w8) : Option (SnapshotReqC × List w8) :=
  if Wire.known snapshotReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (snapshotReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem snapshotReqApplyK_uf (c : SnapshotReqC) (p : Nat × Wire.FVal) : (snapshotReqApplyK c p).uf = c.uf := rfl

theorem foldl_snapshotReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : SnapshotReqC) (u : List w8),
    ks.foldl snapshotReqApplyK { c with uf := u } = { ks.foldl snapshotReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : SnapshotReqC), ks.foldl snapshotReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem snapshotReqDecodeInto_nil (c : SnapshotReqC) : snapshotReqDecodeInto c [] = some c := by
  simp [snapshotReqDecodeInto, Wire.decode_nil, snapshotReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem snapshotReqDecodeInto_step (c : SnapshotReqC) (bs : List w8) (hne : bs ≠ []) :
    snapshotReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match snapshotReqStep c num wt r with
          | none => none
          | some (c', r') => snapshotReqDecodeInto c' r' := by
  unfold snapshotReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold snapshotReqStep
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
        simp only [Function.comp, snapshotReqMerge, foldl_snapshotReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem snapshotReqDecodeC_uf {bs : List w8} {c : SnapshotReqC} (h : snapshotReqDecodeC bs = some c) :
    ufWire snapshotReqSchema c.uf := by
  unfold snapshotReqDecodeC snapshotReqDecodeInto at h
  cases hd : Wire.decode snapshotReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [snapshotReqMerge, snapshotReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem snapshotReqRecs_ok (c : SnapshotReqC)  :
    ∀ p ∈ snapshotReqRecs c, Wire.RecOk snapshotReqSchema p := by
  intro p hp
  simp [snapshotReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `SnapshotRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem snapshotReqDecodeC_enc (c : SnapshotReqC) (hu : ufWire snapshotReqSchema c.uf)  :
    snapshotReqDecodeC (snapshotReqEnc c) = some c := by
  rw [snapshotReqDecodeC, snapshotReqDecodeInto, snapshotReqEnc, Wire.decode_encode (snapshotReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, snapshotReqMerge, snapshotReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [snapshotReqEmpty, List.nil_append]

/-- What `snapshotReqStep` leaves is a suffix of its input. -/
theorem snapshotReqStep_drop {c c' : SnapshotReqC} {num wt : Nat} {bs r : List w8}
    (h : snapshotReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold snapshotReqStep at h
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

theorem known_snapshotReq (num wt : Nat) :
    Wire.known snapshotReqSchema num wt = false := by
  simp [Wire.known, snapshotReqSchema]

/-! ## `snapshotReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem snapshotReqStep_unknown (c : SnapshotReqC) (num wt : Nat) (bs : List w8) :
    snapshotReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold snapshotReqStep
  simp only [known_snapshotReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem snapshotReqStep_size {c c1 : SnapshotReqC} {num wt : Nat} {r r1 : List w8}
    (h : snapshotReqStep c num wt r = some (c1, r1)) :
    snapshotReqSize c1 + r1.length ≤ snapshotReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [snapshotReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [snapshotReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `SnapshotRequest`**: its size grows by at most the input's length. -/
theorem snapshotReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : SnapshotReqC), bs.length ≤ n →
    snapshotReqDecodeInto c bs = some c' → snapshotReqSize c' ≤ snapshotReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [snapshotReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [snapshotReqDecodeInto_nil] at h
      cases h; simp
    rw [snapshotReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : snapshotReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := snapshotReqStep_size hst
        have hsuf := (snapshotReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `SnapshotRequest` is no bigger than its bytes.** -/
theorem snapshotReqDecodeC_size {bs : List w8} {c : SnapshotReqC} (h : snapshotReqDecodeC bs = some c) :
    snapshotReqSize c ≤ bs.length := by
  have := snapshotReqDecodeInto_size bs.length bs snapshotReqEmpty c (Nat.le_refl _) h
  simpa [snapshotReqSize, snapshotReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def snapshotReqMergeC (c src : SnapshotReqC) : SnapshotReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `SnapshotRequest{}`) holds exactly `src`. -/
theorem snapshotReqMergeC_empty (src : SnapshotReqC) : snapshotReqMergeC snapshotReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [snapshotReqMergeC, snapshotReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
