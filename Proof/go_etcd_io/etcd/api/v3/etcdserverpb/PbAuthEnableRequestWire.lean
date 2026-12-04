/-
**The wire format of an `etcdserverpb.AuthEnableRequest`** (#37 S4.3, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbAuthEnableRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message AuthEnableRequest {}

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

/-- **A `AuthEnableRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure AuthEnableReqC where
  uf : List w8

/-- A `AuthEnableRequest`'s fields as `Wire.lean`'s records, in number order. -/
def authEnableReqRecs (_c : AuthEnableReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `AuthEnableRequest` holding `c`.** -/
def authEnableReqEnc (c : AuthEnableReqC) : List w8 := Wire.encode (authEnableReqRecs c) c.uf

/-- **protobuf's size of a `AuthEnableRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def authEnableReqSize (c : AuthEnableReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem authEnableReqEnc_length (c : AuthEnableReqC) : (authEnableReqEnc c).length = authEnableReqSize c := by
  rfl

/-- **`authEnableReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authEnableReqEnc_unfold (c : AuthEnableReqC) :
    authEnableReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def authEnableReqApplyK (c : AuthEnableReqC) (_p : Nat × Wire.FVal) : AuthEnableReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def authEnableReqMerge (c : AuthEnableReqC) (p : List (Nat × Wire.FVal) × List w8) : AuthEnableReqC :=
  { p.1.foldl authEnableReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `AuthEnableRequest` holding `c`** (merging), or `none` where it errs. -/
def authEnableReqDecodeInto (c : AuthEnableReqC) (bs : List w8) : Option AuthEnableReqC :=
  (Wire.decode authEnableReqSchema bs).map (authEnableReqMerge c)

/-- The empty `AuthEnableRequest` (`AuthEnableRequest{}`). -/
def authEnableReqEmpty : AuthEnableReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `AuthEnableRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def authEnableReqDecodeC (bs : List w8) : Option AuthEnableReqC := authEnableReqDecodeInto authEnableReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def authEnableReqStep (c : AuthEnableReqC) (num wt : Nat) (bs : List w8) : Option (AuthEnableReqC × List w8) :=
  if Wire.known authEnableReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (authEnableReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authEnableReqApplyK_uf (c : AuthEnableReqC) (p : Nat × Wire.FVal) : (authEnableReqApplyK c p).uf = c.uf := rfl

theorem foldl_authEnableReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthEnableReqC) (u : List w8),
    ks.foldl authEnableReqApplyK { c with uf := u } = { ks.foldl authEnableReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : AuthEnableReqC), ks.foldl authEnableReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem authEnableReqDecodeInto_nil (c : AuthEnableReqC) : authEnableReqDecodeInto c [] = some c := by
  simp [authEnableReqDecodeInto, Wire.decode_nil, authEnableReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authEnableReqDecodeInto_step (c : AuthEnableReqC) (bs : List w8) (hne : bs ≠ []) :
    authEnableReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authEnableReqStep c num wt r with
          | none => none
          | some (c', r') => authEnableReqDecodeInto c' r' := by
  unfold authEnableReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authEnableReqStep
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
        simp only [Function.comp, authEnableReqMerge, foldl_authEnableReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem authEnableReqDecodeC_uf {bs : List w8} {c : AuthEnableReqC} (h : authEnableReqDecodeC bs = some c) :
    ufWire authEnableReqSchema c.uf := by
  unfold authEnableReqDecodeC authEnableReqDecodeInto at h
  cases hd : Wire.decode authEnableReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [authEnableReqMerge, authEnableReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem authEnableReqRecs_ok (c : AuthEnableReqC)  :
    ∀ p ∈ authEnableReqRecs c, Wire.RecOk authEnableReqSchema p := by
  intro p hp
  simp [authEnableReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `AuthEnableRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem authEnableReqDecodeC_enc (c : AuthEnableReqC) (hu : ufWire authEnableReqSchema c.uf)  :
    authEnableReqDecodeC (authEnableReqEnc c) = some c := by
  rw [authEnableReqDecodeC, authEnableReqDecodeInto, authEnableReqEnc, Wire.decode_encode (authEnableReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, authEnableReqMerge, authEnableReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [authEnableReqEmpty, List.nil_append]

/-- What `authEnableReqStep` leaves is a suffix of its input. -/
theorem authEnableReqStep_drop {c c' : AuthEnableReqC} {num wt : Nat} {bs r : List w8}
    (h : authEnableReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authEnableReqStep at h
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

theorem known_authEnableReq (num wt : Nat) :
    Wire.known authEnableReqSchema num wt = false := by
  simp [Wire.known, authEnableReqSchema]

/-! ## `authEnableReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem authEnableReqStep_unknown (c : AuthEnableReqC) (num wt : Nat) (bs : List w8) :
    authEnableReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authEnableReqStep
  simp only [known_authEnableReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem authEnableReqStep_size {c c1 : AuthEnableReqC} {num wt : Nat} {r r1 : List w8}
    (h : authEnableReqStep c num wt r = some (c1, r1)) :
    authEnableReqSize c1 + r1.length ≤ authEnableReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [authEnableReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [authEnableReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `AuthEnableRequest`**: its size grows by at most the input's length. -/
theorem authEnableReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthEnableReqC), bs.length ≤ n →
    authEnableReqDecodeInto c bs = some c' → authEnableReqSize c' ≤ authEnableReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authEnableReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authEnableReqDecodeInto_nil] at h
      cases h; simp
    rw [authEnableReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authEnableReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authEnableReqStep_size hst
        have hsuf := (authEnableReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthEnableRequest` is no bigger than its bytes.** -/
theorem authEnableReqDecodeC_size {bs : List w8} {c : AuthEnableReqC} (h : authEnableReqDecodeC bs = some c) :
    authEnableReqSize c ≤ bs.length := by
  have := authEnableReqDecodeInto_size bs.length bs authEnableReqEmpty c (Nat.le_refl _) h
  simpa [authEnableReqSize, authEnableReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def authEnableReqMergeC (c src : AuthEnableReqC) : AuthEnableReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthEnableRequest{}`) holds exactly `src`. -/
theorem authEnableReqMergeC_empty (src : AuthEnableReqC) : authEnableReqMergeC authEnableReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [authEnableReqMergeC, authEnableReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
