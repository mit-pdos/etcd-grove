/-
**The wire format of a `wrapperspb.StringValue`** (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s; by the S4.1 recipe:
`PbAuthenticateResponseWire.lean` without its `Header`): `value` (a proto3 `string`).

protobuf's `google/protobuf/wrappers.proto` (proto3), `google.protobuf.StringValue`:
`string value = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`strValApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `strValDecodeC_enc`
takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbSchema
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WrappersPb
open EtcdPb WrappersPb

open models_lab.pbcodec (utf8Valid)

/-- **An `StringValue`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure StrValC where
  value : List w8
  uf : List w8

/-- **protobuf's size of a `StringValue`.** -/
def strValSize (c : StrValC) : Nat :=
  EtcdPb.lenSize c.value + c.uf.length

def strValRecs (c : StrValC) : List (Nat × Wire.FVal) :=
  lenF 1 c.value

/-- **The bytes protobuf-go writes for a `StringValue` holding `c`** (for a valid string). -/
def strValEnc (c : StrValC) : List w8 := Wire.encode (strValRecs c) c.uf

theorem strValEnc_length (c : StrValC) : (strValEnc c).length = strValSize c := by
  unfold strValEnc strValRecs strValSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`strValEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem strValEnc_unfold (c : StrValC) :
    strValEnc c =
      (if c.value = [] then [] else Wire.tag 1 2 ++ (varintEnc c.value.length ++ c.value)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.value) =
      (if c.value = [] then [] else Wire.tag 1 2 ++ (varintEnc c.value.length ++ c.value)) := by
    unfold lenF
    by_cases hd : c.value = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold strValEnc strValRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def strValApplyK (c : StrValC) (p : Nat × Wire.FVal) : Option StrValC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with value := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def strValFold (oc : Option StrValC) (ks : List (Nat × Wire.FVal)) : Option StrValC :=
  ks.foldl (fun oc p => oc.bind (strValApplyK · p)) oc

/-- **`bs` decoded into a `StringValue` holding `c`** (merging), or `none` where it errs. -/
def strValDecodeInto (c : StrValC) (bs : List w8) : Option StrValC :=
  (Wire.decode strValSchema bs).bind fun p =>
    (strValFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def strValEmpty : StrValC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `StringValue`.** -/
def strValDecodeC (bs : List w8) : Option StrValC := strValDecodeInto strValEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def strValStep (c : StrValC) (num wt : Nat) (bs : List w8) : Option (StrValC × List w8) :=
  if Wire.known strValSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (strValApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem strValFold_none (ks : List (Nat × Wire.FVal)) : strValFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [strValFold] using ih

theorem strValApplyK_uf {c c' : StrValC} {p : Nat × Wire.FVal}
    (h : strValApplyK c p = some c') : c'.uf = c.uf := by
  unfold strValApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem strValApplyK_setuf (c : StrValC) (u : List w8) (p : Nat × Wire.FVal) :
    strValApplyK { c with uf := u } p =
      (strValApplyK c p).map fun c' => { c' with uf := u } := by
  unfold strValApplyK
  split
  · split <;> rfl
  · rfl

theorem strValFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : StrValC) (u : List w8),
    strValFold (some { c with uf := u }) ks =
      (strValFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [strValFold, List.foldl_cons, Option.bind_some]
    rw [strValApplyK_setuf]
    cases h : strValApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (strValApplyK · p)) none ks = none :=
        strValFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [strValFold] at this
      exact this

theorem strValDecodeInto_nil (c : StrValC) : strValDecodeInto c [] = some c := by
  simp [strValDecodeInto, Wire.decode_nil, strValFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem strValDecodeInto_step (c : StrValC) (bs : List w8) (hne : bs ≠ []) :
    strValDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match strValStep c num wt r with
          | none => none
          | some (c', r') => strValDecodeInto c' r' := by
  unfold strValDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold strValStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : strValApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode strValSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, strValFold, List.foldl_cons, ha]
            have := strValFold_none p.1
            simp only [strValFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode strValSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, strValFold, List.foldl_cons, ha]
            have hu := strValApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (strValApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode strValSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [strValFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : strValFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def strValUfValid (c : StrValC) : Prop :=
  ufWire strValSchema c.uf

theorem strValRecs_ok (c : StrValC) (hs : strValSize c < 2 ^ 63) :
    ∀ p ∈ strValRecs c, Wire.RecOk strValSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [strValRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [strValSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, strValSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem strValFold_append (oc : Option StrValC) (a b : List (Nat × Wire.FVal)) :
    strValFold oc (a ++ b) = strValFold (strValFold oc a) b := by
  simp [strValFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `StringValue`'s encoding back to it**, its string valid UTF-8. -/
theorem strValDecodeC_enc (c : StrValC) (hu : strValUfValid c)
    (he : utf8Valid c.value = true) (hs : strValSize c < 2 ^ 63) :
    strValDecodeC (strValEnc c) = some c := by
  have hu0 := hu
  rw [strValDecodeC, strValDecodeInto, strValEnc,
    Wire.decode_encode (strValRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, strValRecs]
  have e4 : ∀ c0 : StrValC, strValFold (some c0) (lenF 1 e) =
      some { c0 with value := if e = [] then c0.value else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [strValFold]
    · simp only [hd, ite_false, strValFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        strValApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, strValEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem strValStep_drop {c c' : StrValC} {num wt : Nat} {bs r : List w8}
    (h : strValStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold strValStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : strValApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_strVal (num wt : Nat) :
    Wire.known strValSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, strValSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem strValStep_len (c : StrValC) (num : Nat) (hn : num = 1) (bs : List w8) :
    strValStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (strValApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold strValStep
  have : Wire.known strValSchema num 2 = true := (known_strVal num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem strValStep_unknown (c : StrValC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    strValStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold strValStep
  have : Wire.known strValSchema num wt = false := by
    cases hk : Wire.known strValSchema num wt
    · rfl
    · exact absurd ((known_strVal num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem strValStep_size {c c1 : StrValC} {num wt : Nat} {r r1 : List w8}
    (h : strValStep c num wt r = some (c1, r1)) :
    strValSize c1 + r1.length ≤ strValSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [strValStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [strValApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [strValSize, List.length_drop]
            omega
          · simp at h
  · rw [strValStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [strValSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem strValDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : StrValC), bs.length ≤ n →
    strValDecodeInto c bs = some c' → strValSize c' ≤ strValSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [strValDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [strValDecodeInto_nil] at h
      cases h; simp
    rw [strValDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : strValStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := strValStep_size hst
        have hsuf := (strValStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `StringValue` is no bigger than its bytes.** -/
theorem strValDecodeC_size {bs : List w8} {c : StrValC} (h : strValDecodeC bs = some c) :
    strValSize c ≤ bs.length := by
  have := strValDecodeInto_size bs.length bs strValEmpty c (Nat.le_refl _) h
  simpa [strValSize, strValEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def strValSubValid (c : StrValC) : Prop := utf8Valid c.value = true

theorem strValApplyK_valid {c c1 : StrValC} {p : Nat × Wire.FVal}
    (hc : strValSubValid c) (h : strValApplyK c p = some c1) : strValSubValid c1 := by
  unfold strValApplyK at h
  split at h
  · split at h
    · cases h; unfold strValSubValid; assumption
    · cases h
  · cases h; exact hc

theorem strValFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : StrValC),
    strValSubValid c → strValFold (some c) ks = some c' → strValSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [strValFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [strValFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : strValApplyK c p with
    | none =>
      rw [h1] at h
      have := strValFold_none ks
      simp only [strValFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (strValApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem strValDecodeC_valid {bs : List w8} {c : StrValC} (h : strValDecodeC bs = some c) :
    strValUfValid c ∧ utf8Valid c.value = true := by
  unfold strValDecodeC strValDecodeInto at h
  cases hd : Wire.decode strValSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : strValFold (some strValEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := strValFold_valid p.1 strValEmpty c'
        (by simp [strValSubValid, strValEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [strValEmpty, strValUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def strValMergeC (c src : StrValC) : StrValC :=
  ⟨if src.value = [] then c.value else src.value, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `StringValue{}`) holds exactly `src`. -/
theorem strValMergeC_empty (src : StrValC) : strValMergeC strValEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [strValMergeC, strValEmpty, he]

end WrappersPb
end EtcdGrove
end Perennial
