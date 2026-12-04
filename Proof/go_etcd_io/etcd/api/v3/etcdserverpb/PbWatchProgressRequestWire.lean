/-
**The wire format of an `etcdserverpb.WatchProgressRequest`** (#37 S4.3 batch F, 2026-12-03, `AuthEnableRequest`'s files renamed; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbWatchProgressRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message WatchProgressRequest {}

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

/-- **A `WatchProgressRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure WatchProgressReqC where
  uf : List w8

/-- A `WatchProgressRequest`'s fields as `Wire.lean`'s records, in number order. -/
def watchProgressReqRecs (_c : WatchProgressReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `WatchProgressRequest` holding `c`.** -/
def watchProgressReqEnc (c : WatchProgressReqC) : List w8 := Wire.encode (watchProgressReqRecs c) c.uf

/-- **protobuf's size of a `WatchProgressRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def watchProgressReqSize (c : WatchProgressReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem watchProgressReqEnc_length (c : WatchProgressReqC) : (watchProgressReqEnc c).length = watchProgressReqSize c := by
  rfl

/-- **`watchProgressReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem watchProgressReqEnc_unfold (c : WatchProgressReqC) :
    watchProgressReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def watchProgressReqApplyK (c : WatchProgressReqC) (_p : Nat × Wire.FVal) : WatchProgressReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def watchProgressReqMerge (c : WatchProgressReqC) (p : List (Nat × Wire.FVal) × List w8) : WatchProgressReqC :=
  { p.1.foldl watchProgressReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `WatchProgressRequest` holding `c`** (merging), or `none` where it errs. -/
def watchProgressReqDecodeInto (c : WatchProgressReqC) (bs : List w8) : Option WatchProgressReqC :=
  (Wire.decode watchProgressReqSchema bs).map (watchProgressReqMerge c)

/-- The empty `WatchProgressRequest` (`WatchProgressRequest{}`). -/
def watchProgressReqEmpty : WatchProgressReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `WatchProgressRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def watchProgressReqDecodeC (bs : List w8) : Option WatchProgressReqC := watchProgressReqDecodeInto watchProgressReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def watchProgressReqStep (c : WatchProgressReqC) (num wt : Nat) (bs : List w8) : Option (WatchProgressReqC × List w8) :=
  if Wire.known watchProgressReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (watchProgressReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem watchProgressReqApplyK_uf (c : WatchProgressReqC) (p : Nat × Wire.FVal) : (watchProgressReqApplyK c p).uf = c.uf := rfl

theorem foldl_watchProgressReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : WatchProgressReqC) (u : List w8),
    ks.foldl watchProgressReqApplyK { c with uf := u } = { ks.foldl watchProgressReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : WatchProgressReqC), ks.foldl watchProgressReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem watchProgressReqDecodeInto_nil (c : WatchProgressReqC) : watchProgressReqDecodeInto c [] = some c := by
  simp [watchProgressReqDecodeInto, Wire.decode_nil, watchProgressReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem watchProgressReqDecodeInto_step (c : WatchProgressReqC) (bs : List w8) (hne : bs ≠ []) :
    watchProgressReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match watchProgressReqStep c num wt r with
          | none => none
          | some (c', r') => watchProgressReqDecodeInto c' r' := by
  unfold watchProgressReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold watchProgressReqStep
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
        simp only [Function.comp, watchProgressReqMerge, foldl_watchProgressReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem watchProgressReqDecodeC_uf {bs : List w8} {c : WatchProgressReqC} (h : watchProgressReqDecodeC bs = some c) :
    ufWire watchProgressReqSchema c.uf := by
  unfold watchProgressReqDecodeC watchProgressReqDecodeInto at h
  cases hd : Wire.decode watchProgressReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [watchProgressReqMerge, watchProgressReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem watchProgressReqRecs_ok (c : WatchProgressReqC)  :
    ∀ p ∈ watchProgressReqRecs c, Wire.RecOk watchProgressReqSchema p := by
  intro p hp
  simp [watchProgressReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `WatchProgressRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem watchProgressReqDecodeC_enc (c : WatchProgressReqC) (hu : ufWire watchProgressReqSchema c.uf)  :
    watchProgressReqDecodeC (watchProgressReqEnc c) = some c := by
  rw [watchProgressReqDecodeC, watchProgressReqDecodeInto, watchProgressReqEnc, Wire.decode_encode (watchProgressReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, watchProgressReqMerge, watchProgressReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [watchProgressReqEmpty, List.nil_append]

/-- What `watchProgressReqStep` leaves is a suffix of its input. -/
theorem watchProgressReqStep_drop {c c' : WatchProgressReqC} {num wt : Nat} {bs r : List w8}
    (h : watchProgressReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold watchProgressReqStep at h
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

theorem known_watchProgressReq (num wt : Nat) :
    Wire.known watchProgressReqSchema num wt = false := by
  simp [Wire.known, watchProgressReqSchema]

/-! ## `watchProgressReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem watchProgressReqStep_unknown (c : WatchProgressReqC) (num wt : Nat) (bs : List w8) :
    watchProgressReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold watchProgressReqStep
  simp only [known_watchProgressReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem watchProgressReqStep_size {c c1 : WatchProgressReqC} {num wt : Nat} {r r1 : List w8}
    (h : watchProgressReqStep c num wt r = some (c1, r1)) :
    watchProgressReqSize c1 + r1.length ≤ watchProgressReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [watchProgressReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [watchProgressReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `WatchProgressRequest`**: its size grows by at most the input's length. -/
theorem watchProgressReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : WatchProgressReqC), bs.length ≤ n →
    watchProgressReqDecodeInto c bs = some c' → watchProgressReqSize c' ≤ watchProgressReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [watchProgressReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [watchProgressReqDecodeInto_nil] at h
      cases h; simp
    rw [watchProgressReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : watchProgressReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := watchProgressReqStep_size hst
        have hsuf := (watchProgressReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `WatchProgressRequest` is no bigger than its bytes.** -/
theorem watchProgressReqDecodeC_size {bs : List w8} {c : WatchProgressReqC} (h : watchProgressReqDecodeC bs = some c) :
    watchProgressReqSize c ≤ bs.length := by
  have := watchProgressReqDecodeInto_size bs.length bs watchProgressReqEmpty c (Nat.le_refl _) h
  simpa [watchProgressReqSize, watchProgressReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def watchProgressReqMergeC (c src : WatchProgressReqC) : WatchProgressReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `WatchProgressRequest{}`) holds exactly `src`. -/
theorem watchProgressReqMergeC_empty (src : WatchProgressReqC) : watchProgressReqMergeC watchProgressReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [watchProgressReqMergeC, watchProgressReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
