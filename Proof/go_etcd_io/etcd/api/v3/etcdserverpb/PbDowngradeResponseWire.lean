/-
**The wire format of an `etcdserverpb.DowngradeResponse`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbLeaseGrantResponseWire.lean` without its two `int64`s): `header` (a `ResponseHeader`), `version` (a proto3
`string`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  string version = 2;`

The string is written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go checks it is
valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`): the
encoder appends it and then fails, the decoder fails (`downgradeRespApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`, Go's `utf8.Valid`), and the round trip
`downgradeRespDecodeC_enc` takes it.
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

/-- **A `DowngradeResponse`'s wire content**: the sub-message's presence and content, the
string's bytes, and the unknown fields' bytes. -/
structure DowngradeRespC where
  header : Option HdrC
  version : List w8
  uf : List w8

/-- **protobuf's size of a `DowngradeResponse`.** -/
def downgradeRespSize (c : DowngradeRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + EtcdPb.lenSize c.version + c.uf.length

def downgradeRespRecs (c : DowngradeRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ lenF 2 c.version

/-- **The bytes protobuf-go writes for a `DowngradeResponse` holding `c`** (for a valid string). -/
def downgradeRespEnc (c : DowngradeRespC) : List w8 := Wire.encode (downgradeRespRecs c) c.uf

theorem downgradeRespEnc_length (c : DowngradeRespC) : (downgradeRespEnc c).length = downgradeRespSize c := by
  unfold downgradeRespEnc downgradeRespRecs downgradeRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`downgradeRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem downgradeRespEnc_unfold (c : DowngradeRespC) :
    downgradeRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h4 : Wire.encFields (lenF 2 c.version) =
      (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) := by
    unfold lenF
    by_cases hd : c.version = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold downgradeRespEnc downgradeRespRecs Wire.encode
  rw [Wire.encFields_append, h1, h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; the string overwritten if valid
UTF-8), or `none` where the sub-message's bytes do not decode or the string is not UTF-8. -/
def downgradeRespApplyK (c : DowngradeRespC) (p : Nat × Wire.FVal) : Option DowngradeRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => if utf8Valid bs then some { c with version := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def downgradeRespFold (oc : Option DowngradeRespC) (ks : List (Nat × Wire.FVal)) : Option DowngradeRespC :=
  ks.foldl (fun oc p => oc.bind (downgradeRespApplyK · p)) oc

/-- **`bs` decoded into a `DowngradeResponse` holding `c`** (merging), or `none` where it errs. -/
def downgradeRespDecodeInto (c : DowngradeRespC) (bs : List w8) : Option DowngradeRespC :=
  (Wire.decode downgradeRespSchema bs).bind fun p =>
    (downgradeRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def downgradeRespEmpty : DowngradeRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `DowngradeResponse`.** -/
def downgradeRespDecodeC (bs : List w8) : Option DowngradeRespC := downgradeRespDecodeInto downgradeRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def downgradeRespStep (c : DowngradeRespC) (num wt : Nat) (bs : List w8) : Option (DowngradeRespC × List w8) :=
  if Wire.known downgradeRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (downgradeRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem downgradeRespFold_none (ks : List (Nat × Wire.FVal)) : downgradeRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [downgradeRespFold] using ih

theorem downgradeRespApplyK_uf {c c' : DowngradeRespC} {p : Nat × Wire.FVal}
    (h : downgradeRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold downgradeRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem downgradeRespApplyK_setuf (c : DowngradeRespC) (u : List w8) (p : Nat × Wire.FVal) :
    downgradeRespApplyK { c with uf := u } p =
      (downgradeRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold downgradeRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · split <;> rfl
  · rfl

theorem downgradeRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : DowngradeRespC) (u : List w8),
    downgradeRespFold (some { c with uf := u }) ks =
      (downgradeRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [downgradeRespFold, List.foldl_cons, Option.bind_some]
    rw [downgradeRespApplyK_setuf]
    cases h : downgradeRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (downgradeRespApplyK · p)) none ks = none :=
        downgradeRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [downgradeRespFold] at this
      exact this

theorem downgradeRespDecodeInto_nil (c : DowngradeRespC) : downgradeRespDecodeInto c [] = some c := by
  simp [downgradeRespDecodeInto, Wire.decode_nil, downgradeRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem downgradeRespDecodeInto_step (c : DowngradeRespC) (bs : List w8) (hne : bs ≠ []) :
    downgradeRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match downgradeRespStep c num wt r with
          | none => none
          | some (c', r') => downgradeRespDecodeInto c' r' := by
  unfold downgradeRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold downgradeRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : downgradeRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode downgradeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeRespFold, List.foldl_cons, ha]
            have := downgradeRespFold_none p.1
            simp only [downgradeRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode downgradeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeRespFold, List.foldl_cons, ha]
            have hu := downgradeRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (downgradeRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode downgradeRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [downgradeRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : downgradeRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def downgradeRespUfValid (c : DowngradeRespC) : Prop :=
  ufWire downgradeRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem downgradeRespRecs_ok (c : DowngradeRespC) (hs : downgradeRespSize c < 2 ^ 63) :
    ∀ p ∈ downgradeRespRecs c, Wire.RecOk downgradeRespSchema p := by
  intro p hp
  rcases c with ⟨h, e, u⟩
  simp only [downgradeRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, downgradeRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [downgradeRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [downgradeRespSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem downgradeRespFold_append (oc : Option DowngradeRespC) (a b : List (Nat × Wire.FVal)) :
    downgradeRespFold oc (a ++ b) = downgradeRespFold (downgradeRespFold oc a) b := by
  simp [downgradeRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `DowngradeResponse`'s encoding back to it**, its string valid UTF-8. -/
theorem downgradeRespDecodeC_enc (c : DowngradeRespC) (hu : downgradeRespUfValid c)
    (he : utf8Valid c.version = true) (hs : downgradeRespSize c < 2 ^ 63) :
    downgradeRespDecodeC (downgradeRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [downgradeRespDecodeC, downgradeRespDecodeInto, downgradeRespEnc,
    Wire.decode_encode (downgradeRespRecs_ok c hs) hu0]
  rcases c with ⟨h, e, u⟩
  simp only at he
  simp only [Option.bind_some, downgradeRespRecs, downgradeRespFold_append]
  have e1 : downgradeRespFold (some downgradeRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { downgradeRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [downgradeRespFold, downgradeRespApplyK, downgradeRespEmpty, this, Wire.optF]
  have e4 : ∀ c0 : DowngradeRespC, downgradeRespFold (some c0) (lenF 2 e) =
      some { c0 with version := if e = [] then c0.version else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [downgradeRespFold]
    · simp only [hd, ite_false, downgradeRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        downgradeRespApplyK, he, ite_true]
  rw [e1, e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, downgradeRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem downgradeRespStep_drop {c c' : DowngradeRespC} {num wt : Nat} {bs r : List w8}
    (h : downgradeRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold downgradeRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : downgradeRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_downgradeResp (num wt : Nat) :
    Wire.known downgradeRespSchema num wt = true ↔
      (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, downgradeRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem downgradeRespStep_len (c : DowngradeRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    downgradeRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (downgradeRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold downgradeRespStep
  have : Wire.known downgradeRespSchema num 2 = true := (known_downgradeResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem downgradeRespStep_unknown (c : DowngradeRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    downgradeRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold downgradeRespStep
  have : Wire.known downgradeRespSchema num wt = false := by
    cases hk : Wire.known downgradeRespSchema num wt
    · rfl
    · exact absurd ((known_downgradeResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem downgradeRespStep_size {c c1 : DowngradeRespC} {num wt : Nat} {r r1 : List w8}
    (h : downgradeRespStep c num wt r = some (c1, r1)) :
    downgradeRespSize c1 + r1.length ≤ downgradeRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [downgradeRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [downgradeRespApplyK] at h
          cases hd : hdrDecodeInto (c.header.getD hdrEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some h' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hdrDecodeInto_size' hd
            rw [hbl] at h1
            have hE : hdrSize hdrEmpty = 0 := by simp [hdrSize, hdrEmpty, varSize]
            have h1' : hdrSize h' ≤ (c.header.map hdrSize).getD 0 + m := by
              cases hh : c.header with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            simp only [downgradeRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [downgradeRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [downgradeRespSize, List.length_drop]
            omega
          · simp at h
  · rw [downgradeRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [downgradeRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem downgradeRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DowngradeRespC), bs.length ≤ n →
    downgradeRespDecodeInto c bs = some c' → downgradeRespSize c' ≤ downgradeRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [downgradeRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [downgradeRespDecodeInto_nil] at h
      cases h; simp
    rw [downgradeRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : downgradeRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := downgradeRespStep_size hst
        have hsuf := (downgradeRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DowngradeResponse` is no bigger than its bytes.** -/
theorem downgradeRespDecodeC_size {bs : List w8} {c : DowngradeRespC} (h : downgradeRespDecodeC bs = some c) :
    downgradeRespSize c ≤ bs.length := by
  have := downgradeRespDecodeInto_size bs.length bs downgradeRespEmpty c (Nat.le_refl _) h
  simpa [downgradeRespSize, downgradeRespEmpty, optLenSize, varSize, EtcdPb.lenSize] using this

/-- The sub-message's unknown fields are valid, and the string is UTF-8. -/
def downgradeRespSubValid (c : DowngradeRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ utf8Valid c.version = true

theorem downgradeRespApplyK_valid {c c1 : DowngradeRespC} {p : Nat × Wire.FVal}
    (hc : downgradeRespSubValid c) (h : downgradeRespApplyK c p = some c1) : downgradeRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold downgradeRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hu2⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · split at h
    · cases h; exact ⟨hu1, by assumption⟩
    · cases h
  · cases h; exact ⟨hu1, hu2⟩

theorem downgradeRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DowngradeRespC),
    downgradeRespSubValid c → downgradeRespFold (some c) ks = some c' → downgradeRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [downgradeRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [downgradeRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : downgradeRespApplyK c p with
    | none =>
      rw [h1] at h
      have := downgradeRespFold_none ks
      simp only [downgradeRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (downgradeRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem downgradeRespDecodeC_valid {bs : List w8} {c : DowngradeRespC} (h : downgradeRespDecodeC bs = some c) :
    downgradeRespUfValid c ∧ utf8Valid c.version = true := by
  unfold downgradeRespDecodeC downgradeRespDecodeInto at h
  cases hd : Wire.decode downgradeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeRespFold (some downgradeRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := downgradeRespFold_valid p.1 downgradeRespEmpty c'
        (by simp [downgradeRespSubValid, downgradeRespEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [downgradeRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
