/-
**The wire format of an `etcdserverpb.AuthRoleListRequest`** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbAuthRoleListRequest.lean`.

`api/etcdserverpb/rpc.proto` (proto3):

    message AuthRoleListRequest {}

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

/-- **A `AuthRoleListRequest`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure AuthRoleListReqC where
  uf : List w8

/-- A `AuthRoleListRequest`'s fields as `Wire.lean`'s records, in number order. -/
def authRoleListReqRecs (_c : AuthRoleListReqC) : List (Nat × Wire.FVal) := []

/-- **The bytes protobuf-go writes for a `AuthRoleListRequest` holding `c`.** -/
def authRoleListReqEnc (c : AuthRoleListReqC) : List w8 := Wire.encode (authRoleListReqRecs c) c.uf

/-- **protobuf's size of a `AuthRoleListRequest`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def authRoleListReqSize (c : AuthRoleListReqC) : Nat := c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem authRoleListReqEnc_length (c : AuthRoleListReqC) : (authRoleListReqEnc c).length = authRoleListReqSize c := by
  rfl

/-- **`authRoleListReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleListReqEnc_unfold (c : AuthRoleListReqC) :
    authRoleListReqEnc c = c.uf := rfl

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def authRoleListReqApplyK (c : AuthRoleListReqC) (_p : Nat × Wire.FVal) : AuthRoleListReqC := c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def authRoleListReqMerge (c : AuthRoleListReqC) (p : List (Nat × Wire.FVal) × List w8) : AuthRoleListReqC :=
  { p.1.foldl authRoleListReqApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `AuthRoleListRequest` holding `c`** (merging), or `none` where it errs. -/
def authRoleListReqDecodeInto (c : AuthRoleListReqC) (bs : List w8) : Option AuthRoleListReqC :=
  (Wire.decode authRoleListReqSchema bs).map (authRoleListReqMerge c)

/-- The empty `AuthRoleListRequest` (`AuthRoleListRequest{}`). -/
def authRoleListReqEmpty : AuthRoleListReqC := ⟨[]⟩

/-- **`proto.Unmarshal` into a `AuthRoleListRequest`**: what it then holds exactly, or `none` where it returns an
error. -/
def authRoleListReqDecodeC (bs : List w8) : Option AuthRoleListReqC := authRoleListReqDecodeInto authRoleListReqEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def authRoleListReqStep (c : AuthRoleListReqC) (num wt : Nat) (bs : List w8) : Option (AuthRoleListReqC × List w8) :=
  if Wire.known authRoleListReqSchema num wt then
    (Wire.readKnown wt bs).map fun p => (authRoleListReqApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleListReqApplyK_uf (c : AuthRoleListReqC) (p : Nat × Wire.FVal) : (authRoleListReqApplyK c p).uf = c.uf := rfl

theorem foldl_authRoleListReqApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleListReqC) (u : List w8),
    ks.foldl authRoleListReqApplyK { c with uf := u } = { ks.foldl authRoleListReqApplyK c with uf := u } := by
  have h : ∀ (ks : List (Nat × Wire.FVal)) (c : AuthRoleListReqC), ks.foldl authRoleListReqApplyK c = c := by
    intro ks
    induction ks with
    | nil => intro c; rfl
    | cons p ks ih => intro c; exact ih c
  intro c u
  rw [h, h]

theorem authRoleListReqDecodeInto_nil (c : AuthRoleListReqC) : authRoleListReqDecodeInto c [] = some c := by
  simp [authRoleListReqDecodeInto, Wire.decode_nil, authRoleListReqMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleListReqDecodeInto_step (c : AuthRoleListReqC) (bs : List w8) (hne : bs ≠ []) :
    authRoleListReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleListReqStep c num wt r with
          | none => none
          | some (c', r') => authRoleListReqDecodeInto c' r' := by
  unfold authRoleListReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleListReqStep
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
        simp only [Function.comp, authRoleListReqMerge, foldl_authRoleListReqApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem authRoleListReqDecodeC_uf {bs : List w8} {c : AuthRoleListReqC} (h : authRoleListReqDecodeC bs = some c) :
    ufWire authRoleListReqSchema c.uf := by
  unfold authRoleListReqDecodeC authRoleListReqDecodeInto at h
  cases hd : Wire.decode authRoleListReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [authRoleListReqMerge, authRoleListReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem authRoleListReqRecs_ok (c : AuthRoleListReqC)  :
    ∀ p ∈ authRoleListReqRecs c, Wire.RecOk authRoleListReqSchema p := by
  intro p hp
  simp [authRoleListReqRecs] at hp

/-- **`proto.Unmarshal` decodes a `AuthRoleListRequest`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem authRoleListReqDecodeC_enc (c : AuthRoleListReqC) (hu : ufWire authRoleListReqSchema c.uf)  :
    authRoleListReqDecodeC (authRoleListReqEnc c) = some c := by
  rw [authRoleListReqDecodeC, authRoleListReqDecodeInto, authRoleListReqEnc, Wire.decode_encode (authRoleListReqRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, authRoleListReqMerge, authRoleListReqRecs, List.foldl_nil]
  rcases c with ⟨u⟩
  simp only [authRoleListReqEmpty, List.nil_append]

/-- What `authRoleListReqStep` leaves is a suffix of its input. -/
theorem authRoleListReqStep_drop {c c' : AuthRoleListReqC} {num wt : Nat} {bs r : List w8}
    (h : authRoleListReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleListReqStep at h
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

theorem known_authRoleListReq (num wt : Nat) :
    Wire.known authRoleListReqSchema num wt = false := by
  simp [Wire.known, authRoleListReqSchema]

/-! ## `authRoleListReqStep` field by field (`PbModelDecodeField`'s cases) -/

theorem authRoleListReqStep_unknown (c : AuthRoleListReqC) (num wt : Nat) (bs : List w8) :
    authRoleListReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleListReqStep
  simp only [known_authRoleListReq num wt, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem authRoleListReqStep_size {c c1 : AuthRoleListReqC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleListReqStep c num wt r = some (c1, r1)) :
    authRoleListReqSize c1 + r1.length ≤ authRoleListReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  rw [authRoleListReqStep_unknown] at h
  cases hs : Wire.skipE 10001 num wt r with
  | none => simp [hs] at h
  | some r' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Wire.skip_suffix _ _ _ _ _ _ hs
    simp only [authRoleListReqSize, List.length_append, List.length_take, Wire.tag]
    simp only [varintSize] at hpos ⊢
    omega

/-- **Decoding into a `AuthRoleListRequest`**: its size grows by at most the input's length. -/
theorem authRoleListReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleListReqC), bs.length ≤ n →
    authRoleListReqDecodeInto c bs = some c' → authRoleListReqSize c' ≤ authRoleListReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleListReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleListReqDecodeInto_nil] at h
      cases h; simp
    rw [authRoleListReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleListReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleListReqStep_size hst
        have hsuf := (authRoleListReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleListRequest` is no bigger than its bytes.** -/
theorem authRoleListReqDecodeC_size {bs : List w8} {c : AuthRoleListReqC} (h : authRoleListReqDecodeC bs = some c) :
    authRoleListReqSize c ≤ bs.length := by
  have := authRoleListReqDecodeInto_size bs.length bs authRoleListReqEmpty c (Nat.le_refl _) h
  simpa [authRoleListReqSize, authRoleListReqEmpty, EtcdPb.lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def authRoleListReqMergeC (c src : AuthRoleListReqC) : AuthRoleListReqC :=
  ⟨c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthRoleListRequest{}`) holds exactly `src`. -/
theorem authRoleListReqMergeC_empty (src : AuthRoleListReqC) : authRoleListReqMergeC authRoleListReqEmpty src = src := by
  rcases src with ⟨u⟩
  simp only [authRoleListReqMergeC, authRoleListReqEmpty, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial
