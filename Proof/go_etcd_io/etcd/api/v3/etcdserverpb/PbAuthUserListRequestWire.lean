/-
**The wire format of an `etcdserverpb.AuthUserListRequest`** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbAuthUserListRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message AuthUserListRequest {}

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

/-- **A `AuthUserListRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure AuthUserListReqC where
  uf : List w8

/-- A `AuthUserListRequest`'s fields as `Wire.lean`'s records, in number order. -/
def authUserListReqRecs (_c : AuthUserListReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `AuthUserListRequest` holding `c`.** -/
def authUserListReqEnc (c : AuthUserListReqC) : List w8 := Wire.encode (authUserListReqRecs c) c.uf

/-- **protobuf's size of a `AuthUserListRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def authUserListReqSize (c : AuthUserListReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem authUserListReqEnc_length (c : AuthUserListReqC) : (authUserListReqEnc c).length = authUserListReqSize c := by
  rfl

/-- **`authUserListReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserListReqEnc_unfold (c : AuthUserListReqC) :
    authUserListReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def authUserListReqApplyK (c : AuthUserListReqC) (_p : Nat × Wire.FVal) : AuthUserListReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def authUserListReqMerge (c : AuthUserListReqC) (p : List (Nat × Wire.FVal) × List w8) : AuthUserListReqC :=
  { p.1.foldl authUserListReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `AuthUserListRequest` holding `c`** (merging), or `none` where it errs. -/
def authUserListReqDecodeInto (c : AuthUserListReqC) (bs : List w8) : Option AuthUserListReqC :=
  (Wire.decode authUserListReqSchema bs).map (authUserListReqMerge c)

/-- The empty `AuthUserListRequest` (`AuthUserListRequest{}`). -/
def authUserListReqEmpty : AuthUserListReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `AuthUserListRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def authUserListReqDecodeC (bs : List w8) : Option AuthUserListReqC := authUserListReqDecodeInto authUserListReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def authUserListReqStep (c : AuthUserListReqC) (num wt : Nat) (bs : List w8) : Option (AuthUserListReqC × List w8) :=
  if Wire.known authUserListReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (authUserListReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserListReqApplyK_uf (c : AuthUserListReqC) (p : Nat × Wire.FVal) : (authUserListReqApplyK c p).uf = c.uf := rfl

theorem foldl_authUserListReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserListReqC) (u : List w8),
    ks.foldl authUserListReqApplyK { c with uf := u } = { ks.foldl authUserListReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : AuthUserListReqC), ks.foldl authUserListReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem authUserListReqDecodeInto_nil (c : AuthUserListReqC) : authUserListReqDecodeInto c [] = some c := by
  simp [authUserListReqDecodeInto, Wire.decode_nil, authUserListReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserListReqDecodeInto_step (c : AuthUserListReqC) (bs : List w8) (hne : bs ≠ []) :
    authUserListReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserListReqStep c num wt r with
          | none => none
          | some (c', r') => authUserListReqDecodeInto c' r' := by
  unfold authUserListReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserListReqStep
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
        simp only [Function.comp, authUserListReqMerge, foldl_authUserListReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem authUserListReqDecodeC_uf {bs : List w8} {c : AuthUserListReqC} (h : authUserListReqDecodeC bs = some c) :
    ufWire authUserListReqSchema c.uf := by
  unfold authUserListReqDecodeC authUserListReqDecodeInto at h
  cases hd : Wire.decode authUserListReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [authUserListReqMerge, authUserListReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem authUserListReqRecs_ok (c : AuthUserListReqC)  :
    ∀ p ∈ authUserListReqRecs c, Wire.RecOk authUserListReqSchema p := by
  intro p hp
  simp [authUserListReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `AuthUserListRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem authUserListReqDecodeC_enc (c : AuthUserListReqC) (hu : ufWire authUserListReqSchema c.uf)  :
    authUserListReqDecodeC (authUserListReqEnc c) = some c := by
  rw [authUserListReqDecodeC, authUserListReqDecodeInto, authUserListReqEnc, Wire.decode_encode (authUserListReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, authUserListReqMerge, authUserListReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [authUserListReqEmpty, List.nil_append]

/-- What `authUserListReqStep` leaves is a suffix of its input. -/
theorem authUserListReqStep_drop {c c' : AuthUserListReqC} {num wt : Nat} {bs r : List w8}
    (h : authUserListReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserListReqStep at h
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

theorem known_authUserListReq (num wt : Nat) :
    Wire.known authUserListReqSchema num wt = false := by
  simp [Wire.known, authUserListReqSchema]

/-! ## `authUserListReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem authUserListReqStep_unknown (c : AuthUserListReqC) (num wt : Nat) (bs : List w8) :
    authUserListReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserListReqStep
  simp only [known_authUserListReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem authUserListReqStep_size {c c1 : AuthUserListReqC} {num wt : Nat} {r r1 : List w8}
    (h : authUserListReqStep c num wt r = some (c1, r1)) :
    authUserListReqSize c1 + r1.length ≤ authUserListReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [authUserListReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [authUserListReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `AuthUserListRequest`**: its size grows by at most the input's length. -/
theorem authUserListReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserListReqC), bs.length ≤ n →
    authUserListReqDecodeInto c bs = some c' → authUserListReqSize c' ≤ authUserListReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserListReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserListReqDecodeInto_nil] at h
      cases h; simp
    rw [authUserListReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserListReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserListReqStep_size hst
        have hsuf := (authUserListReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserListRequest` is no bigger than its bytes.** -/
theorem authUserListReqDecodeC_size {bs : List w8} {c : AuthUserListReqC} (h : authUserListReqDecodeC bs = some c) :
    authUserListReqSize c ≤ bs.length := by
  have := authUserListReqDecodeInto_size bs.length bs authUserListReqEmpty c (Nat.le_refl _) h
  simpa [authUserListReqSize, authUserListReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def authUserListReqMergeC (c src : AuthUserListReqC) : AuthUserListReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthUserListRequest{}`) holds exactly `src`. -/
theorem authUserListReqMergeC_empty (src : AuthUserListReqC) : authUserListReqMergeC authUserListReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [authUserListReqMergeC, authUserListReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
