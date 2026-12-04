/-
**The wire format of an `raxos.replica.src.Empty`** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbEmpty.lean`.

`replica/src/consensus.proto` (proto3):

    message Empty {}

No fields (#37 S4 QuePaxa; `LeaseKeepAliveRequest`'s files without its `ID`): the encoding is the
unknown fields verbatim, and the decoder keeps every record in the unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import QuePaxa.Proof.raxos.replica.src.PbConsensusSchema

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

/-! ## The content and its encoding -/

/-- **A `Empty`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure QpEmptyC where
  uf : List w8

/-- A `Empty`'s fields as `Wire.lean`'s records, in number order. -/
def qpEmptyRecs (_c : QpEmptyC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `Empty` holding `c`.** -/
def qpEmptyEnc (c : QpEmptyC) : List w8 := Wire.encode (qpEmptyRecs c) c.uf

/-- **protobuf's size of a `Empty`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def qpEmptySize (c : QpEmptyC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem qpEmptyEnc_length (c : QpEmptyC) : (qpEmptyEnc c).length = qpEmptySize c := by
  rfl

/-- **`qpEmptyEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpEmptyEnc_unfold (c : QpEmptyC) :
    qpEmptyEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def qpEmptyApplyK (c : QpEmptyC) (_p : Nat × Wire.FVal) : QpEmptyC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def qpEmptyMerge (c : QpEmptyC) (p : List (Nat × Wire.FVal) × List w8) : QpEmptyC :=
  { p.1.foldl qpEmptyApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `Empty` holding `c`** (merging), or `none` where it errs. -/
def qpEmptyDecodeInto (c : QpEmptyC) (bs : List w8) : Option QpEmptyC :=
  (Wire.decode qpEmptySchema bs).map (qpEmptyMerge c)

/-- The empty `Empty` (`Empty{}`). -/
def qpEmptyEmpty : QpEmptyC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `Empty`**: what it then holds exactly, or `none` where it returns an
error. -/
def qpEmptyDecodeC (bs : List w8) : Option QpEmptyC := qpEmptyDecodeInto qpEmptyEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def qpEmptyStep (c : QpEmptyC) (num wt : Nat) (bs : List w8) : Option (QpEmptyC × List w8) :=
  if Wire.known qpEmptySchema num wt then
    (Wire.readKnown wt bs).map fun p => (qpEmptyApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpEmptyApplyK_uf (c : QpEmptyC) (p : Nat × Wire.FVal) : (qpEmptyApplyK c p).uf = c.uf := rfl

theorem foldl_qpEmptyApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpEmptyC) (u : List w8),
    ks.foldl qpEmptyApplyK { c with uf := u } = { ks.foldl qpEmptyApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : QpEmptyC), ks.foldl qpEmptyApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem qpEmptyDecodeInto_nil (c : QpEmptyC) : qpEmptyDecodeInto c [] = some c := by
  simp [qpEmptyDecodeInto, Wire.decode_nil, qpEmptyMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpEmptyDecodeInto_step (c : QpEmptyC) (bs : List w8) (hne : bs ≠ []) :
    qpEmptyDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpEmptyStep c num wt r with
          | none => none
          | some (c', r') => qpEmptyDecodeInto c' r' := by
  unfold qpEmptyDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpEmptyStep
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
        simp only [Function.comp, qpEmptyMerge, foldl_qpEmptyApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem qpEmptyDecodeC_uf {bs : List w8} {c : QpEmptyC} (h : qpEmptyDecodeC bs = some c) :
    ufWire qpEmptySchema c.uf := by
  unfold qpEmptyDecodeC qpEmptyDecodeInto at h
  cases hd : Wire.decode qpEmptySchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [qpEmptyMerge, qpEmptyEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem qpEmptyRecs_ok (c : QpEmptyC)  :
    ∀ p ∈ qpEmptyRecs c, Wire.RecOk qpEmptySchema p := by
  intro p hp
  simp [qpEmptyRecs] at hp

/-- **`proto.Unmarshal` decodes a `Empty`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem qpEmptyDecodeC_enc (c : QpEmptyC) (hu : ufWire qpEmptySchema c.uf)  :
    qpEmptyDecodeC (qpEmptyEnc c) = some c := by
  rw [qpEmptyDecodeC, qpEmptyDecodeInto, qpEmptyEnc, Wire.decode_encode (qpEmptyRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, qpEmptyMerge, qpEmptyRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [qpEmptyEmpty, List.nil_append]

/-- What `qpEmptyStep` leaves is a suffix of its input. -/
theorem qpEmptyStep_drop {c c' : QpEmptyC} {num wt : Nat} {bs r : List w8}
    (h : qpEmptyStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpEmptyStep at h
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

theorem known_qpEmpty (num wt : Nat) :
    Wire.known qpEmptySchema num wt = false := by
  simp [Wire.known, qpEmptySchema]

/-! ## `qpEmptyStep` field by field (`PbModelDecodeField`'s cases) -/

theorem qpEmptyStep_unknown (c : QpEmptyC) (num wt : Nat) (bs : List w8) :
    qpEmptyStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpEmptyStep
  simp only [known_qpEmpty num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem qpEmptyStep_size {c c1 : QpEmptyC} {num wt : Nat} {r r1 : List w8}
    (h : qpEmptyStep c num wt r = some (c1, r1)) :
    qpEmptySize c1 + r1.length ≤ qpEmptySize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [qpEmptyStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [qpEmptySize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `Empty`**: its size grows by at most the input's length. -/
theorem qpEmptyDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpEmptyC), bs.length ≤ n →
    qpEmptyDecodeInto c bs = some c' → qpEmptySize c' ≤ qpEmptySize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpEmptyDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpEmptyDecodeInto_nil] at h
      cases h; simp
    rw [qpEmptyDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpEmptyStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpEmptyStep_size hst
        have hsuf := (qpEmptyStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `Empty` is no bigger than its bytes.** -/
theorem qpEmptyDecodeC_size {bs : List w8} {c : QpEmptyC} (h : qpEmptyDecodeC bs = some c) :
    qpEmptySize c ≤ bs.length := by
  have := qpEmptyDecodeInto_size bs.length bs qpEmptyEmpty c (Nat.le_refl _) h
  simpa [qpEmptySize, qpEmptyEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def qpEmptyMergeC (c src : QpEmptyC) : QpEmptyC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Empty{}`) holds exactly `src`. -/
theorem qpEmptyMergeC_empty (src : QpEmptyC) : qpEmptyMergeC qpEmptyEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [qpEmptyMergeC, qpEmptyEmpty, List.nil_append]

end QpxPb
end EtcdGrove
end Perennial
