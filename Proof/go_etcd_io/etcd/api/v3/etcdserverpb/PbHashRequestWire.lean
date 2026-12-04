/-
**The wire format of an `etcdserverpb.HashRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbHashRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message HashRequest {}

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

/-- **A `HashRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure HashReqC where
  uf : List w8

/-- A `HashRequest`'s fields as `Wire.lean`'s records, in number order. -/
def hashReqRecs (_c : HashReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `HashRequest` holding `c`.** -/
def hashReqEnc (c : HashReqC) : List w8 := Wire.encode (hashReqRecs c) c.uf

/-- **protobuf's size of a `HashRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def hashReqSize (c : HashReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem hashReqEnc_length (c : HashReqC) : (hashReqEnc c).length = hashReqSize c := by
  rfl

/-- **`hashReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem hashReqEnc_unfold (c : HashReqC) :
    hashReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def hashReqApplyK (c : HashReqC) (_p : Nat × Wire.FVal) : HashReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def hashReqMerge (c : HashReqC) (p : List (Nat × Wire.FVal) × List w8) : HashReqC :=
  { p.1.foldl hashReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `HashRequest` holding `c`** (merging), or `none` where it errs. -/
def hashReqDecodeInto (c : HashReqC) (bs : List w8) : Option HashReqC :=
  (Wire.decode hashReqSchema bs).map (hashReqMerge c)

/-- The empty `HashRequest` (`HashRequest{}`). -/
def hashReqEmpty : HashReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `HashRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def hashReqDecodeC (bs : List w8) : Option HashReqC := hashReqDecodeInto hashReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def hashReqStep (c : HashReqC) (num wt : Nat) (bs : List w8) : Option (HashReqC × List w8) :=
  if Wire.known hashReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (hashReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem hashReqApplyK_uf (c : HashReqC) (p : Nat × Wire.FVal) : (hashReqApplyK c p).uf = c.uf := rfl

theorem foldl_hashReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : HashReqC) (u : List w8),
    ks.foldl hashReqApplyK { c with uf := u } = { ks.foldl hashReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : HashReqC), ks.foldl hashReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem hashReqDecodeInto_nil (c : HashReqC) : hashReqDecodeInto c [] = some c := by
  simp [hashReqDecodeInto, Wire.decode_nil, hashReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem hashReqDecodeInto_step (c : HashReqC) (bs : List w8) (hne : bs ≠ []) :
    hashReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match hashReqStep c num wt r with
          | none => none
          | some (c', r') => hashReqDecodeInto c' r' := by
  unfold hashReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold hashReqStep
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
        simp only [Function.comp, hashReqMerge, foldl_hashReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem hashReqDecodeC_uf {bs : List w8} {c : HashReqC} (h : hashReqDecodeC bs = some c) :
    ufWire hashReqSchema c.uf := by
  unfold hashReqDecodeC hashReqDecodeInto at h
  cases hd : Wire.decode hashReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [hashReqMerge, hashReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem hashReqRecs_ok (c : HashReqC)  :
    ∀ p ∈ hashReqRecs c, Wire.RecOk hashReqSchema p := by
  intro p hp
  simp [hashReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `HashRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem hashReqDecodeC_enc (c : HashReqC) (hu : ufWire hashReqSchema c.uf)  :
    hashReqDecodeC (hashReqEnc c) = some c := by
  rw [hashReqDecodeC, hashReqDecodeInto, hashReqEnc, Wire.decode_encode (hashReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, hashReqMerge, hashReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [hashReqEmpty, List.nil_append]

/-- What `hashReqStep` leaves is a suffix of its input. -/
theorem hashReqStep_drop {c c' : HashReqC} {num wt : Nat} {bs r : List w8}
    (h : hashReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold hashReqStep at h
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

theorem known_hashReq (num wt : Nat) :
    Wire.known hashReqSchema num wt = false := by
  simp [Wire.known, hashReqSchema]

/-! ## `hashReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem hashReqStep_unknown (c : HashReqC) (num wt : Nat) (bs : List w8) :
    hashReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold hashReqStep
  simp only [known_hashReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem hashReqStep_size {c c1 : HashReqC} {num wt : Nat} {r r1 : List w8}
    (h : hashReqStep c num wt r = some (c1, r1)) :
    hashReqSize c1 + r1.length ≤ hashReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [hashReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [hashReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `HashRequest`**: its size grows by at most the input's length. -/
theorem hashReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : HashReqC), bs.length ≤ n →
    hashReqDecodeInto c bs = some c' → hashReqSize c' ≤ hashReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [hashReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [hashReqDecodeInto_nil] at h
      cases h; simp
    rw [hashReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : hashReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := hashReqStep_size hst
        have hsuf := (hashReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `HashRequest` is no bigger than its bytes.** -/
theorem hashReqDecodeC_size {bs : List w8} {c : HashReqC} (h : hashReqDecodeC bs = some c) :
    hashReqSize c ≤ bs.length := by
  have := hashReqDecodeInto_size bs.length bs hashReqEmpty c (Nat.le_refl _) h
  simpa [hashReqSize, hashReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def hashReqMergeC (c src : HashReqC) : HashReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `HashRequest{}`) holds exactly `src`. -/
theorem hashReqMergeC_empty (src : HashReqC) : hashReqMergeC hashReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [hashReqMergeC, hashReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
