/-
**The wire format of an `etcdserverpb.DefragmentRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbDefragmentRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message DefragmentRequest {}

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

/-- **A `DefragmentRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure DefragReqC where
  uf : List w8

/-- A `DefragmentRequest`'s fields as `Wire.lean`'s records, in number order. -/
def defragReqRecs (_c : DefragReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `DefragmentRequest` holding `c`.** -/
def defragReqEnc (c : DefragReqC) : List w8 := Wire.encode (defragReqRecs c) c.uf

/-- **protobuf's size of a `DefragmentRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def defragReqSize (c : DefragReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem defragReqEnc_length (c : DefragReqC) : (defragReqEnc c).length = defragReqSize c := by
  rfl

/-- **`defragReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem defragReqEnc_unfold (c : DefragReqC) :
    defragReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def defragReqApplyK (c : DefragReqC) (_p : Nat × Wire.FVal) : DefragReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def defragReqMerge (c : DefragReqC) (p : List (Nat × Wire.FVal) × List w8) : DefragReqC :=
  { p.1.foldl defragReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `DefragmentRequest` holding `c`** (merging), or `none` where it errs. -/
def defragReqDecodeInto (c : DefragReqC) (bs : List w8) : Option DefragReqC :=
  (Wire.decode defragReqSchema bs).map (defragReqMerge c)

/-- The empty `DefragmentRequest` (`DefragmentRequest{}`). -/
def defragReqEmpty : DefragReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `DefragmentRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def defragReqDecodeC (bs : List w8) : Option DefragReqC := defragReqDecodeInto defragReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def defragReqStep (c : DefragReqC) (num wt : Nat) (bs : List w8) : Option (DefragReqC × List w8) :=
  if Wire.known defragReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (defragReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem defragReqApplyK_uf (c : DefragReqC) (p : Nat × Wire.FVal) : (defragReqApplyK c p).uf = c.uf := rfl

theorem foldl_defragReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : DefragReqC) (u : List w8),
    ks.foldl defragReqApplyK { c with uf := u } = { ks.foldl defragReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : DefragReqC), ks.foldl defragReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem defragReqDecodeInto_nil (c : DefragReqC) : defragReqDecodeInto c [] = some c := by
  simp [defragReqDecodeInto, Wire.decode_nil, defragReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem defragReqDecodeInto_step (c : DefragReqC) (bs : List w8) (hne : bs ≠ []) :
    defragReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match defragReqStep c num wt r with
          | none => none
          | some (c', r') => defragReqDecodeInto c' r' := by
  unfold defragReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold defragReqStep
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
        simp only [Function.comp, defragReqMerge, foldl_defragReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem defragReqDecodeC_uf {bs : List w8} {c : DefragReqC} (h : defragReqDecodeC bs = some c) :
    ufWire defragReqSchema c.uf := by
  unfold defragReqDecodeC defragReqDecodeInto at h
  cases hd : Wire.decode defragReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [defragReqMerge, defragReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem defragReqRecs_ok (c : DefragReqC)  :
    ∀ p ∈ defragReqRecs c, Wire.RecOk defragReqSchema p := by
  intro p hp
  simp [defragReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `DefragmentRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem defragReqDecodeC_enc (c : DefragReqC) (hu : ufWire defragReqSchema c.uf)  :
    defragReqDecodeC (defragReqEnc c) = some c := by
  rw [defragReqDecodeC, defragReqDecodeInto, defragReqEnc, Wire.decode_encode (defragReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, defragReqMerge, defragReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [defragReqEmpty, List.nil_append]

/-- What `defragReqStep` leaves is a suffix of its input. -/
theorem defragReqStep_drop {c c' : DefragReqC} {num wt : Nat} {bs r : List w8}
    (h : defragReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold defragReqStep at h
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

theorem known_defragReq (num wt : Nat) :
    Wire.known defragReqSchema num wt = false := by
  simp [Wire.known, defragReqSchema]

/-! ## `defragReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem defragReqStep_unknown (c : DefragReqC) (num wt : Nat) (bs : List w8) :
    defragReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold defragReqStep
  simp only [known_defragReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem defragReqStep_size {c c1 : DefragReqC} {num wt : Nat} {r r1 : List w8}
    (h : defragReqStep c num wt r = some (c1, r1)) :
    defragReqSize c1 + r1.length ≤ defragReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [defragReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [defragReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `DefragmentRequest`**: its size grows by at most the input's length. -/
theorem defragReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DefragReqC), bs.length ≤ n →
    defragReqDecodeInto c bs = some c' → defragReqSize c' ≤ defragReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [defragReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [defragReqDecodeInto_nil] at h
      cases h; simp
    rw [defragReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : defragReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := defragReqStep_size hst
        have hsuf := (defragReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DefragmentRequest` is no bigger than its bytes.** -/
theorem defragReqDecodeC_size {bs : List w8} {c : DefragReqC} (h : defragReqDecodeC bs = some c) :
    defragReqSize c ≤ bs.length := by
  have := defragReqDecodeInto_size bs.length bs defragReqEmpty c (Nat.le_refl _) h
  simpa [defragReqSize, defragReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def defragReqMergeC (c src : DefragReqC) : DefragReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DefragmentRequest{}`) holds exactly `src`. -/
theorem defragReqMergeC_empty (src : DefragReqC) : defragReqMergeC defragReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [defragReqMergeC, defragReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
