/-
**The wire format of an `etcdserverpb.DowngradeVersionTestRequest`** (#37 IRR step 1, 2026-12-04; by the S4.1 recipe: `AuthRoleAddRequest`'s files, renamed): `ver` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`string ver = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`downgradeVersionTestReqApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `downgradeVersionTestReqDecodeC_enc`
takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **An `DowngradeVersionTestRequest`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure DowngradeVersionTestReqC where
  ver : List w8
  uf : List w8

/-- **protobuf's size of a `DowngradeVersionTestRequest`.** -/
def downgradeVersionTestReqSize (c : DowngradeVersionTestReqC) : Nat :=
  EtcdPb.lenSize c.ver + c.uf.length

def downgradeVersionTestReqRecs (c : DowngradeVersionTestReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.ver

/-- **The bytes protobuf-go writes for a `DowngradeVersionTestRequest` holding `c`** (for a valid string). -/
def downgradeVersionTestReqEnc (c : DowngradeVersionTestReqC) : List w8 := Wire.encode (downgradeVersionTestReqRecs c) c.uf

theorem downgradeVersionTestReqEnc_length (c : DowngradeVersionTestReqC) : (downgradeVersionTestReqEnc c).length = downgradeVersionTestReqSize c := by
  unfold downgradeVersionTestReqEnc downgradeVersionTestReqRecs downgradeVersionTestReqSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`downgradeVersionTestReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem downgradeVersionTestReqEnc_unfold (c : DowngradeVersionTestReqC) :
    downgradeVersionTestReqEnc c =
      (if c.ver = [] then [] else Wire.tag 1 2 ++ (varintEnc c.ver.length ++ c.ver)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.ver) =
      (if c.ver = [] then [] else Wire.tag 1 2 ++ (varintEnc c.ver.length ++ c.ver)) := by
    unfold lenF
    by_cases hd : c.ver = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold downgradeVersionTestReqEnc downgradeVersionTestReqRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def downgradeVersionTestReqApplyK (c : DowngradeVersionTestReqC) (p : Nat × Wire.FVal) : Option DowngradeVersionTestReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with ver := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def downgradeVersionTestReqFold (oc : Option DowngradeVersionTestReqC) (ks : List (Nat × Wire.FVal)) : Option DowngradeVersionTestReqC :=
  ks.foldl (fun oc p => oc.bind (downgradeVersionTestReqApplyK · p)) oc

/-- **`bs` decoded into a `DowngradeVersionTestRequest` holding `c`** (merging), or `none` where it errs. -/
def downgradeVersionTestReqDecodeInto (c : DowngradeVersionTestReqC) (bs : List w8) : Option DowngradeVersionTestReqC :=
  (Wire.decode downgradeVersionTestReqSchema bs).bind fun p =>
    (downgradeVersionTestReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def downgradeVersionTestReqEmpty : DowngradeVersionTestReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `DowngradeVersionTestRequest`.** -/
def downgradeVersionTestReqDecodeC (bs : List w8) : Option DowngradeVersionTestReqC := downgradeVersionTestReqDecodeInto downgradeVersionTestReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def downgradeVersionTestReqStep (c : DowngradeVersionTestReqC) (num wt : Nat) (bs : List w8) : Option (DowngradeVersionTestReqC × List w8) :=
  if Wire.known downgradeVersionTestReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (downgradeVersionTestReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem downgradeVersionTestReqFold_none (ks : List (Nat × Wire.FVal)) : downgradeVersionTestReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [downgradeVersionTestReqFold] using ih

theorem downgradeVersionTestReqApplyK_uf {c c' : DowngradeVersionTestReqC} {p : Nat × Wire.FVal}
    (h : downgradeVersionTestReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold downgradeVersionTestReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem downgradeVersionTestReqApplyK_setuf (c : DowngradeVersionTestReqC) (u : List w8) (p : Nat × Wire.FVal) :
    downgradeVersionTestReqApplyK { c with uf := u } p =
      (downgradeVersionTestReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold downgradeVersionTestReqApplyK
  split
  · split <;> rfl
  · rfl

theorem downgradeVersionTestReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : DowngradeVersionTestReqC) (u : List w8),
    downgradeVersionTestReqFold (some { c with uf := u }) ks =
      (downgradeVersionTestReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [downgradeVersionTestReqFold, List.foldl_cons, Option.bind_some]
    rw [downgradeVersionTestReqApplyK_setuf]
    cases h : downgradeVersionTestReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (downgradeVersionTestReqApplyK · p)) none ks = none :=
        downgradeVersionTestReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [downgradeVersionTestReqFold] at this
      exact this

theorem downgradeVersionTestReqDecodeInto_nil (c : DowngradeVersionTestReqC) : downgradeVersionTestReqDecodeInto c [] = some c := by
  simp [downgradeVersionTestReqDecodeInto, Wire.decode_nil, downgradeVersionTestReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem downgradeVersionTestReqDecodeInto_step (c : DowngradeVersionTestReqC) (bs : List w8) (hne : bs ≠ []) :
    downgradeVersionTestReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match downgradeVersionTestReqStep c num wt r with
          | none => none
          | some (c', r') => downgradeVersionTestReqDecodeInto c' r' := by
  unfold downgradeVersionTestReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold downgradeVersionTestReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : downgradeVersionTestReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode downgradeVersionTestReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeVersionTestReqFold, List.foldl_cons, ha]
            have := downgradeVersionTestReqFold_none p.1
            simp only [downgradeVersionTestReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode downgradeVersionTestReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeVersionTestReqFold, List.foldl_cons, ha]
            have hu := downgradeVersionTestReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (downgradeVersionTestReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode downgradeVersionTestReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [downgradeVersionTestReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : downgradeVersionTestReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def downgradeVersionTestReqUfValid (c : DowngradeVersionTestReqC) : Prop :=
  ufWire downgradeVersionTestReqSchema c.uf

theorem downgradeVersionTestReqRecs_ok (c : DowngradeVersionTestReqC) (hs : downgradeVersionTestReqSize c < 2 ^ 63) :
    ∀ p ∈ downgradeVersionTestReqRecs c, Wire.RecOk downgradeVersionTestReqSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [downgradeVersionTestReqRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [downgradeVersionTestReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeVersionTestReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem downgradeVersionTestReqFold_append (oc : Option DowngradeVersionTestReqC) (a b : List (Nat × Wire.FVal)) :
    downgradeVersionTestReqFold oc (a ++ b) = downgradeVersionTestReqFold (downgradeVersionTestReqFold oc a) b := by
  simp [downgradeVersionTestReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `DowngradeVersionTestRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem downgradeVersionTestReqDecodeC_enc (c : DowngradeVersionTestReqC) (hu : downgradeVersionTestReqUfValid c)
    (he : utf8Valid c.ver = true) (hs : downgradeVersionTestReqSize c < 2 ^ 63) :
    downgradeVersionTestReqDecodeC (downgradeVersionTestReqEnc c) = some c := by
  have hu0 := hu
  rw [downgradeVersionTestReqDecodeC, downgradeVersionTestReqDecodeInto, downgradeVersionTestReqEnc,
    Wire.decode_encode (downgradeVersionTestReqRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, downgradeVersionTestReqRecs]
  have e4 : ∀ c0 : DowngradeVersionTestReqC, downgradeVersionTestReqFold (some c0) (lenF 1 e) =
      some { c0 with ver := if e = [] then c0.ver else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [downgradeVersionTestReqFold]
    · simp only [hd, ite_false, downgradeVersionTestReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        downgradeVersionTestReqApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, downgradeVersionTestReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem downgradeVersionTestReqStep_drop {c c' : DowngradeVersionTestReqC} {num wt : Nat} {bs r : List w8}
    (h : downgradeVersionTestReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold downgradeVersionTestReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : downgradeVersionTestReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_downgradeVersionTestReq (num wt : Nat) :
    Wire.known downgradeVersionTestReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, downgradeVersionTestReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem downgradeVersionTestReqStep_len (c : DowngradeVersionTestReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    downgradeVersionTestReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (downgradeVersionTestReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold downgradeVersionTestReqStep
  have : Wire.known downgradeVersionTestReqSchema num 2 = true := (known_downgradeVersionTestReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem downgradeVersionTestReqStep_unknown (c : DowngradeVersionTestReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    downgradeVersionTestReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold downgradeVersionTestReqStep
  have : Wire.known downgradeVersionTestReqSchema num wt = false := by
    cases hk : Wire.known downgradeVersionTestReqSchema num wt
    · rfl
    · exact absurd ((known_downgradeVersionTestReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem downgradeVersionTestReqStep_size {c c1 : DowngradeVersionTestReqC} {num wt : Nat} {r r1 : List w8}
    (h : downgradeVersionTestReqStep c num wt r = some (c1, r1)) :
    downgradeVersionTestReqSize c1 + r1.length ≤ downgradeVersionTestReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [downgradeVersionTestReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [downgradeVersionTestReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [downgradeVersionTestReqSize, List.length_drop]
            omega
          · simp at h
  · rw [downgradeVersionTestReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [downgradeVersionTestReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem downgradeVersionTestReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DowngradeVersionTestReqC), bs.length ≤ n →
    downgradeVersionTestReqDecodeInto c bs = some c' → downgradeVersionTestReqSize c' ≤ downgradeVersionTestReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [downgradeVersionTestReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [downgradeVersionTestReqDecodeInto_nil] at h
      cases h; simp
    rw [downgradeVersionTestReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : downgradeVersionTestReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := downgradeVersionTestReqStep_size hst
        have hsuf := (downgradeVersionTestReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DowngradeVersionTestRequest` is no bigger than its bytes.** -/
theorem downgradeVersionTestReqDecodeC_size {bs : List w8} {c : DowngradeVersionTestReqC} (h : downgradeVersionTestReqDecodeC bs = some c) :
    downgradeVersionTestReqSize c ≤ bs.length := by
  have := downgradeVersionTestReqDecodeInto_size bs.length bs downgradeVersionTestReqEmpty c (Nat.le_refl _) h
  simpa [downgradeVersionTestReqSize, downgradeVersionTestReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def downgradeVersionTestReqSubValid (c : DowngradeVersionTestReqC) : Prop := utf8Valid c.ver = true

theorem downgradeVersionTestReqApplyK_valid {c c1 : DowngradeVersionTestReqC} {p : Nat × Wire.FVal}
    (hc : downgradeVersionTestReqSubValid c) (h : downgradeVersionTestReqApplyK c p = some c1) : downgradeVersionTestReqSubValid c1 := by
  unfold downgradeVersionTestReqApplyK at h
  split at h
  · split at h
    · cases h; unfold downgradeVersionTestReqSubValid; assumption
    · cases h
  · cases h; exact hc

theorem downgradeVersionTestReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DowngradeVersionTestReqC),
    downgradeVersionTestReqSubValid c → downgradeVersionTestReqFold (some c) ks = some c' → downgradeVersionTestReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [downgradeVersionTestReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [downgradeVersionTestReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : downgradeVersionTestReqApplyK c p with
    | none =>
      rw [h1] at h
      have := downgradeVersionTestReqFold_none ks
      simp only [downgradeVersionTestReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (downgradeVersionTestReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem downgradeVersionTestReqDecodeC_valid {bs : List w8} {c : DowngradeVersionTestReqC} (h : downgradeVersionTestReqDecodeC bs = some c) :
    downgradeVersionTestReqUfValid c ∧ utf8Valid c.ver = true := by
  unfold downgradeVersionTestReqDecodeC downgradeVersionTestReqDecodeInto at h
  cases hd : Wire.decode downgradeVersionTestReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeVersionTestReqFold (some downgradeVersionTestReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := downgradeVersionTestReqFold_valid p.1 downgradeVersionTestReqEmpty c'
        (by simp [downgradeVersionTestReqSubValid, downgradeVersionTestReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [downgradeVersionTestReqEmpty, downgradeVersionTestReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def downgradeVersionTestReqMergeC (c src : DowngradeVersionTestReqC) : DowngradeVersionTestReqC :=
  ⟨if src.ver = [] then c.ver else src.ver, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DowngradeVersionTestRequest{}`) holds exactly `src`. -/
theorem downgradeVersionTestReqMergeC_empty (src : DowngradeVersionTestReqC) : downgradeVersionTestReqMergeC downgradeVersionTestReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [downgradeVersionTestReqMergeC, downgradeVersionTestReqEmpty, he]

end EtcdPb
end EtcdGrove
end Perennial
