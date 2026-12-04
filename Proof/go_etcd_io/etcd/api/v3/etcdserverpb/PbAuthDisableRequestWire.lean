/-
**The wire format of an `etcdserverpb.AuthDisableRequest`** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbAuthDisableRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message AuthDisableRequest {}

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

/-- **A `AuthDisableRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure AuthDisableReqC where
  uf : List w8

/-- A `AuthDisableRequest`'s fields as `Wire.lean`'s records, in number order. -/
def authDisableReqRecs (_c : AuthDisableReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `AuthDisableRequest` holding `c`.** -/
def authDisableReqEnc (c : AuthDisableReqC) : List w8 := Wire.encode (authDisableReqRecs c) c.uf

/-- **protobuf's size of a `AuthDisableRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def authDisableReqSize (c : AuthDisableReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem authDisableReqEnc_length (c : AuthDisableReqC) : (authDisableReqEnc c).length = authDisableReqSize c := by
  rfl

/-- **`authDisableReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authDisableReqEnc_unfold (c : AuthDisableReqC) :
    authDisableReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def authDisableReqApplyK (c : AuthDisableReqC) (_p : Nat × Wire.FVal) : AuthDisableReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def authDisableReqMerge (c : AuthDisableReqC) (p : List (Nat × Wire.FVal) × List w8) : AuthDisableReqC :=
  { p.1.foldl authDisableReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `AuthDisableRequest` holding `c`** (merging), or `none` where it errs. -/
def authDisableReqDecodeInto (c : AuthDisableReqC) (bs : List w8) : Option AuthDisableReqC :=
  (Wire.decode authDisableReqSchema bs).map (authDisableReqMerge c)

/-- The empty `AuthDisableRequest` (`AuthDisableRequest{}`). -/
def authDisableReqEmpty : AuthDisableReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `AuthDisableRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def authDisableReqDecodeC (bs : List w8) : Option AuthDisableReqC := authDisableReqDecodeInto authDisableReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def authDisableReqStep (c : AuthDisableReqC) (num wt : Nat) (bs : List w8) : Option (AuthDisableReqC × List w8) :=
  if Wire.known authDisableReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (authDisableReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authDisableReqApplyK_uf (c : AuthDisableReqC) (p : Nat × Wire.FVal) : (authDisableReqApplyK c p).uf = c.uf := rfl

theorem foldl_authDisableReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthDisableReqC) (u : List w8),
    ks.foldl authDisableReqApplyK { c with uf := u } = { ks.foldl authDisableReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : AuthDisableReqC), ks.foldl authDisableReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem authDisableReqDecodeInto_nil (c : AuthDisableReqC) : authDisableReqDecodeInto c [] = some c := by
  simp [authDisableReqDecodeInto, Wire.decode_nil, authDisableReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authDisableReqDecodeInto_step (c : AuthDisableReqC) (bs : List w8) (hne : bs ≠ []) :
    authDisableReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authDisableReqStep c num wt r with
          | none => none
          | some (c', r') => authDisableReqDecodeInto c' r' := by
  unfold authDisableReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authDisableReqStep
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
        simp only [Function.comp, authDisableReqMerge, foldl_authDisableReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem authDisableReqDecodeC_uf {bs : List w8} {c : AuthDisableReqC} (h : authDisableReqDecodeC bs = some c) :
    ufWire authDisableReqSchema c.uf := by
  unfold authDisableReqDecodeC authDisableReqDecodeInto at h
  cases hd : Wire.decode authDisableReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [authDisableReqMerge, authDisableReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem authDisableReqRecs_ok (c : AuthDisableReqC)  :
    ∀ p ∈ authDisableReqRecs c, Wire.RecOk authDisableReqSchema p := by
  intro p hp
  simp [authDisableReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `AuthDisableRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem authDisableReqDecodeC_enc (c : AuthDisableReqC) (hu : ufWire authDisableReqSchema c.uf)  :
    authDisableReqDecodeC (authDisableReqEnc c) = some c := by
  rw [authDisableReqDecodeC, authDisableReqDecodeInto, authDisableReqEnc, Wire.decode_encode (authDisableReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, authDisableReqMerge, authDisableReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [authDisableReqEmpty, List.nil_append]

/-- What `authDisableReqStep` leaves is a suffix of its input. -/
theorem authDisableReqStep_drop {c c' : AuthDisableReqC} {num wt : Nat} {bs r : List w8}
    (h : authDisableReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authDisableReqStep at h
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

theorem known_authDisableReq (num wt : Nat) :
    Wire.known authDisableReqSchema num wt = false := by
  simp [Wire.known, authDisableReqSchema]

/-! ## `authDisableReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem authDisableReqStep_unknown (c : AuthDisableReqC) (num wt : Nat) (bs : List w8) :
    authDisableReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authDisableReqStep
  simp only [known_authDisableReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem authDisableReqStep_size {c c1 : AuthDisableReqC} {num wt : Nat} {r r1 : List w8}
    (h : authDisableReqStep c num wt r = some (c1, r1)) :
    authDisableReqSize c1 + r1.length ≤ authDisableReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [authDisableReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [authDisableReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `AuthDisableRequest`**: its size grows by at most the input's length. -/
theorem authDisableReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthDisableReqC), bs.length ≤ n →
    authDisableReqDecodeInto c bs = some c' → authDisableReqSize c' ≤ authDisableReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authDisableReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authDisableReqDecodeInto_nil] at h
      cases h; simp
    rw [authDisableReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authDisableReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authDisableReqStep_size hst
        have hsuf := (authDisableReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthDisableRequest` is no bigger than its bytes.** -/
theorem authDisableReqDecodeC_size {bs : List w8} {c : AuthDisableReqC} (h : authDisableReqDecodeC bs = some c) :
    authDisableReqSize c ≤ bs.length := by
  have := authDisableReqDecodeInto_size bs.length bs authDisableReqEmpty c (Nat.le_refl _) h
  simpa [authDisableReqSize, authDisableReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def authDisableReqMergeC (c src : AuthDisableReqC) : AuthDisableReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthDisableRequest{}`) holds exactly `src`. -/
theorem authDisableReqMergeC_empty (src : AuthDisableReqC) : authDisableReqMergeC authDisableReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [authDisableReqMergeC, authDisableReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
