/-
**The wire format of an `etcdserverpb.StatusRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbStatusRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message StatusRequest {}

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

/-- **A `StatusRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure StatusReqC where
  uf : List w8

/-- A `StatusRequest`'s fields as `Wire.lean`'s records, in number order. -/
def statusReqRecs (_c : StatusReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `StatusRequest` holding `c`.** -/
def statusReqEnc (c : StatusReqC) : List w8 := Wire.encode (statusReqRecs c) c.uf

/-- **protobuf's size of a `StatusRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def statusReqSize (c : StatusReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem statusReqEnc_length (c : StatusReqC) : (statusReqEnc c).length = statusReqSize c := by
  rfl

/-- **`statusReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem statusReqEnc_unfold (c : StatusReqC) :
    statusReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def statusReqApplyK (c : StatusReqC) (_p : Nat × Wire.FVal) : StatusReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def statusReqMerge (c : StatusReqC) (p : List (Nat × Wire.FVal) × List w8) : StatusReqC :=
  { p.1.foldl statusReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `StatusRequest` holding `c`** (merging), or `none` where it errs. -/
def statusReqDecodeInto (c : StatusReqC) (bs : List w8) : Option StatusReqC :=
  (Wire.decode statusReqSchema bs).map (statusReqMerge c)

/-- The empty `StatusRequest` (`StatusRequest{}`). -/
def statusReqEmpty : StatusReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `StatusRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def statusReqDecodeC (bs : List w8) : Option StatusReqC := statusReqDecodeInto statusReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def statusReqStep (c : StatusReqC) (num wt : Nat) (bs : List w8) : Option (StatusReqC × List w8) :=
  if Wire.known statusReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (statusReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem statusReqApplyK_uf (c : StatusReqC) (p : Nat × Wire.FVal) : (statusReqApplyK c p).uf = c.uf := rfl

theorem foldl_statusReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : StatusReqC) (u : List w8),
    ks.foldl statusReqApplyK { c with uf := u } = { ks.foldl statusReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : StatusReqC), ks.foldl statusReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem statusReqDecodeInto_nil (c : StatusReqC) : statusReqDecodeInto c [] = some c := by
  simp [statusReqDecodeInto, Wire.decode_nil, statusReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem statusReqDecodeInto_step (c : StatusReqC) (bs : List w8) (hne : bs ≠ []) :
    statusReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match statusReqStep c num wt r with
          | none => none
          | some (c', r') => statusReqDecodeInto c' r' := by
  unfold statusReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold statusReqStep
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
        simp only [Function.comp, statusReqMerge, foldl_statusReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem statusReqDecodeC_uf {bs : List w8} {c : StatusReqC} (h : statusReqDecodeC bs = some c) :
    ufWire statusReqSchema c.uf := by
  unfold statusReqDecodeC statusReqDecodeInto at h
  cases hd : Wire.decode statusReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [statusReqMerge, statusReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem statusReqRecs_ok (c : StatusReqC)  :
    ∀ p ∈ statusReqRecs c, Wire.RecOk statusReqSchema p := by
  intro p hp
  simp [statusReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `StatusRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem statusReqDecodeC_enc (c : StatusReqC) (hu : ufWire statusReqSchema c.uf)  :
    statusReqDecodeC (statusReqEnc c) = some c := by
  rw [statusReqDecodeC, statusReqDecodeInto, statusReqEnc, Wire.decode_encode (statusReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, statusReqMerge, statusReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [statusReqEmpty, List.nil_append]

/-- What `statusReqStep` leaves is a suffix of its input. -/
theorem statusReqStep_drop {c c' : StatusReqC} {num wt : Nat} {bs r : List w8}
    (h : statusReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold statusReqStep at h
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

theorem known_statusReq (num wt : Nat) :
    Wire.known statusReqSchema num wt = false := by
  simp [Wire.known, statusReqSchema]

/-! ## `statusReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem statusReqStep_unknown (c : StatusReqC) (num wt : Nat) (bs : List w8) :
    statusReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold statusReqStep
  simp only [known_statusReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem statusReqStep_size {c c1 : StatusReqC} {num wt : Nat} {r r1 : List w8}
    (h : statusReqStep c num wt r = some (c1, r1)) :
    statusReqSize c1 + r1.length ≤ statusReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [statusReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [statusReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `StatusRequest`**: its size grows by at most the input's length. -/
theorem statusReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : StatusReqC), bs.length ≤ n →
    statusReqDecodeInto c bs = some c' → statusReqSize c' ≤ statusReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [statusReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [statusReqDecodeInto_nil] at h
      cases h; simp
    rw [statusReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : statusReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := statusReqStep_size hst
        have hsuf := (statusReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `StatusRequest` is no bigger than its bytes.** -/
theorem statusReqDecodeC_size {bs : List w8} {c : StatusReqC} (h : statusReqDecodeC bs = some c) :
    statusReqSize c ≤ bs.length := by
  have := statusReqDecodeInto_size bs.length bs statusReqEmpty c (Nat.le_refl _) h
  simpa [statusReqSize, statusReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def statusReqMergeC (c src : StatusReqC) : StatusReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `StatusRequest{}`) holds exactly `src`. -/
theorem statusReqMergeC_empty (src : StatusReqC) : statusReqMergeC statusReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [statusReqMergeC, statusReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
