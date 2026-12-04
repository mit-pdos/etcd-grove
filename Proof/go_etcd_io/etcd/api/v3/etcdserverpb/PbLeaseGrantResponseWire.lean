/-
**The wire format of an `etcdserverpb.LeaseGrantResponse`** (#37 S4.3 batch B, 2026-12-03; by the S4.1 recipe,
from `PbRangeResponseWire.lean` with its repeated field removed): `header` (a `ResponseHeader`), `ID` and
`TTL` (`int64`), `error` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  int64 ID = 2;  int64 TTL = 3;  string error = 4;`

The string is written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go checks it is
valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`): the
encoder appends it and then fails, the decoder fails (`leaseGrantRespApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`, Go's `utf8.Valid`), and the round trip
`leaseGrantRespDecodeC_enc` takes it.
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

/-- **A `LeaseGrantResponse`'s wire content**: the sub-message's presence and content, the scalars, the
string's bytes, and the unknown fields' bytes. -/
structure LeaseGrantRespC where
  header : Option HdrC
  id : w64
  ttl : w64
  error : List w8
  uf : List w8

/-- **protobuf's size of a `LeaseGrantResponse`.** -/
def leaseGrantRespSize (c : LeaseGrantRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize c.id + varSize c.ttl + EtcdPb.lenSize c.error + c.uf.length

def leaseGrantRespRecs (c : LeaseGrantRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat c.id) ++ varF 3 (uint.nat c.ttl) ++
    lenF 4 c.error

/-- **The bytes protobuf-go writes for a `LeaseGrantResponse` holding `c`** (for a valid string). -/
def leaseGrantRespEnc (c : LeaseGrantRespC) : List w8 := Wire.encode (leaseGrantRespRecs c) c.uf

theorem leaseGrantRespEnc_length (c : LeaseGrantRespC) : (leaseGrantRespEnc c).length = leaseGrantRespSize c := by
  unfold leaseGrantRespEnc leaseGrantRespRecs leaseGrantRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 2 (by decide), varF_length 3 (by decide), lenF_length 4 (by decide)]
  have hx : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  have hy : (uint.nat c.ttl = 0) ↔ c.ttl = 0 := uint_nat_eq_zero c.ttl
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]
  unfold varSize
  by_cases hd : c.id = 0 <;> by_cases he : c.ttl = 0
  · simp [hd, he]
  · simp only [hd, he, show ¬ uint.nat c.ttl = 0 from fun h => he (hy.1 h), ite_false, ite_true]; simp
  · simp only [hd, he, show ¬ uint.nat c.id = 0 from fun h => hd (hx.1 h), ite_false, ite_true]; simp
  · simp only [hd, he, show ¬ uint.nat c.id = 0 from fun h => hd (hx.1 h),
      show ¬ uint.nat c.ttl = 0 from fun h => he (hy.1 h), ite_false]

/-- **`leaseGrantRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseGrantRespEnc_unfold (c : LeaseGrantRespC) :
    leaseGrantRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.id = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.id)) ++
      (if c.ttl = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.ttl)) ++
      (if c.error = [] then [] else Wire.tag 4 2 ++ (varintEnc c.error.length ++ c.error)) ++ c.uf := by
  have hx : (uint.nat c.id = 0) ↔ c.id = 0 := uint_nat_eq_zero c.id
  have hy : (uint.nat c.ttl = 0) ↔ c.ttl = 0 := uint_nat_eq_zero c.ttl
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (varF 2 (uint.nat c.id)) =
      (if c.id = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.id)) := by
    unfold varF
    by_cases hd : c.id = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat c.id = 0 from fun h => hd (hx.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h3 : Wire.encFields (varF 3 (uint.nat c.ttl)) =
      (if c.ttl = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.ttl)) := by
    unfold varF
    by_cases hd : c.ttl = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat c.ttl = 0 from fun h => hd (hy.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h4 : Wire.encFields (lenF 4 c.error) =
      (if c.error = [] then [] else Wire.tag 4 2 ++ (varintEnc c.error.length ++ c.error)) := by
    unfold lenF
    by_cases hd : c.error = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold leaseGrantRespEnc leaseGrantRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, h1, h2, h3, h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten; the string overwritten if valid
UTF-8), or `none` where the sub-message's bytes do not decode or the string is not UTF-8. -/
def leaseGrantRespApplyK (c : LeaseGrantRespC) (p : Nat × Wire.FVal) : Option LeaseGrantRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with id := BitVec.ofNat 64 n }
  | (3, .varint n) => some { c with ttl := BitVec.ofNat 64 n }
  | (4, .len bs) => if utf8Valid bs then some { c with error := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseGrantRespFold (oc : Option LeaseGrantRespC) (ks : List (Nat × Wire.FVal)) : Option LeaseGrantRespC :=
  ks.foldl (fun oc p => oc.bind (leaseGrantRespApplyK · p)) oc

/-- **`bs` decoded into a `LeaseGrantResponse` holding `c`** (merging), or `none` where it errs. -/
def leaseGrantRespDecodeInto (c : LeaseGrantRespC) (bs : List w8) : Option LeaseGrantRespC :=
  (Wire.decode leaseGrantRespSchema bs).bind fun p =>
    (leaseGrantRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseGrantRespEmpty : LeaseGrantRespC := ⟨none, 0, 0, [], []⟩

/-- **`proto.Unmarshal` into a `LeaseGrantResponse`.** -/
def leaseGrantRespDecodeC (bs : List w8) : Option LeaseGrantRespC := leaseGrantRespDecodeInto leaseGrantRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseGrantRespStep (c : LeaseGrantRespC) (num wt : Nat) (bs : List w8) : Option (LeaseGrantRespC × List w8) :=
  if Wire.known leaseGrantRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseGrantRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseGrantRespFold_none (ks : List (Nat × Wire.FVal)) : leaseGrantRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseGrantRespFold] using ih

theorem leaseGrantRespApplyK_uf {c c' : LeaseGrantRespC} {p : Nat × Wire.FVal}
    (h : leaseGrantRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold leaseGrantRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem leaseGrantRespApplyK_setuf (c : LeaseGrantRespC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseGrantRespApplyK { c with uf := u } p =
      (leaseGrantRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseGrantRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl

theorem leaseGrantRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseGrantRespC) (u : List w8),
    leaseGrantRespFold (some { c with uf := u }) ks =
      (leaseGrantRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseGrantRespFold, List.foldl_cons, Option.bind_some]
    rw [leaseGrantRespApplyK_setuf]
    cases h : leaseGrantRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseGrantRespApplyK · p)) none ks = none :=
        leaseGrantRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseGrantRespFold] at this
      exact this

theorem leaseGrantRespDecodeInto_nil (c : LeaseGrantRespC) : leaseGrantRespDecodeInto c [] = some c := by
  simp [leaseGrantRespDecodeInto, Wire.decode_nil, leaseGrantRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseGrantRespDecodeInto_step (c : LeaseGrantRespC) (bs : List w8) (hne : bs ≠ []) :
    leaseGrantRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseGrantRespStep c num wt r with
          | none => none
          | some (c', r') => leaseGrantRespDecodeInto c' r' := by
  unfold leaseGrantRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseGrantRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseGrantRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseGrantRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseGrantRespFold, List.foldl_cons, ha]
            have := leaseGrantRespFold_none p.1
            simp only [leaseGrantRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseGrantRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseGrantRespFold, List.foldl_cons, ha]
            have hu := leaseGrantRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseGrantRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseGrantRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseGrantRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseGrantRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseGrantRespUfValid (c : LeaseGrantRespC) : Prop :=
  ufWire leaseGrantRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem leaseGrantRespRecs_ok (c : LeaseGrantRespC) (hs : leaseGrantRespSize c < 2 ^ 63) :
    ∀ p ∈ leaseGrantRespRecs c, Wire.RecOk leaseGrantRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, y, e, u⟩
  simp only [leaseGrantRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, leaseGrantRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [leaseGrantRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseGrantRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseGrantRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [leaseGrantRespSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, leaseGrantRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem leaseGrantRespFold_append (oc : Option LeaseGrantRespC) (a b : List (Nat × Wire.FVal)) :
    leaseGrantRespFold oc (a ++ b) = leaseGrantRespFold (leaseGrantRespFold oc a) b := by
  simp [leaseGrantRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `LeaseGrantResponse`'s encoding back to it**, its string valid UTF-8. -/
theorem leaseGrantRespDecodeC_enc (c : LeaseGrantRespC) (hu : leaseGrantRespUfValid c)
    (he : utf8Valid c.error = true) (hs : leaseGrantRespSize c < 2 ^ 63) :
    leaseGrantRespDecodeC (leaseGrantRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [leaseGrantRespDecodeC, leaseGrantRespDecodeInto, leaseGrantRespEnc,
    Wire.decode_encode (leaseGrantRespRecs_ok c hs) hu0]
  rcases c with ⟨h, x, y, e, u⟩
  simp only at he
  simp only [Option.bind_some, leaseGrantRespRecs, leaseGrantRespFold_append]
  have e1 : leaseGrantRespFold (some leaseGrantRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { leaseGrantRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [leaseGrantRespFold, leaseGrantRespApplyK, leaseGrantRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : LeaseGrantRespC, leaseGrantRespFold (some c0) (varF 2 (uint.nat x)) =
      some { c0 with id := if x = 0 then c0.id else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [leaseGrantRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, leaseGrantRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseGrantRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : LeaseGrantRespC, leaseGrantRespFold (some c0) (varF 3 (uint.nat y)) =
      some { c0 with ttl := if y = 0 then c0.ttl else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [leaseGrantRespFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, leaseGrantRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseGrantRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e4 : ∀ c0 : LeaseGrantRespC, leaseGrantRespFold (some c0) (lenF 4 e) =
      some { c0 with error := if e = [] then c0.error else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [leaseGrantRespFold]
    · simp only [hd, ite_false, leaseGrantRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseGrantRespApplyK, he, ite_true]
  rw [e1, e2, e3, e4]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, leaseGrantRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hx]) <;> (try rw [if_neg hy]) <;> (try rw [if_neg hd]) <;>
    (try subst hx) <;> (try subst hy) <;> (try subst hd) <;> rfl

theorem leaseGrantRespStep_drop {c c' : LeaseGrantRespC} {num wt : Nat} {bs r : List w8}
    (h : leaseGrantRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseGrantRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseGrantRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseGrantResp (num wt : Nat) :
    Wire.known leaseGrantRespSchema num wt = true ↔
      ((num = 1 ∨ num = 4) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0) := by
  simp only [Wire.known, leaseGrantRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseGrantRespStep_len (c : LeaseGrantRespC) (num : Nat) (hn : num = 1 ∨ num = 4) (bs : List w8) :
    leaseGrantRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseGrantRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseGrantRespStep
  have : Wire.known leaseGrantRespSchema num 2 = true := (known_leaseGrantResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseGrantRespStep_var (c : LeaseGrantRespC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    leaseGrantRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (leaseGrantRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold leaseGrantRespStep
  have : Wire.known leaseGrantRespSchema num 0 = true := (known_leaseGrantResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseGrantRespStep_unknown (c : LeaseGrantRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 4) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0))) :
    leaseGrantRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseGrantRespStep
  have : Wire.known leaseGrantRespSchema num wt = false := by
    cases hk : Wire.known leaseGrantRespSchema num wt
    · rfl
    · exact absurd ((known_leaseGrantResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseGrantRespStep_size {c c1 : LeaseGrantRespC} {num wt : Nat} {r r1 : List w8}
    (h : leaseGrantRespStep c num wt r = some (c1, r1)) :
    leaseGrantRespSize c1 + r1.length ≤ leaseGrantRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 4) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [leaseGrantRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [leaseGrantRespApplyK] at h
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
            simp only [leaseGrantRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [leaseGrantRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [leaseGrantRespSize, List.length_drop]
            omega
          · simp at h
    · rw [leaseGrantRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl <;>
          simp only [leaseGrantRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [leaseGrantRespSize] <;> (repeat' split) <;> omega
  · rw [leaseGrantRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseGrantRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseGrantRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseGrantRespC), bs.length ≤ n →
    leaseGrantRespDecodeInto c bs = some c' → leaseGrantRespSize c' ≤ leaseGrantRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseGrantRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseGrantRespDecodeInto_nil] at h
      cases h; simp
    rw [leaseGrantRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseGrantRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseGrantRespStep_size hst
        have hsuf := (leaseGrantRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseGrantResponse` is no bigger than its bytes.** -/
theorem leaseGrantRespDecodeC_size {bs : List w8} {c : LeaseGrantRespC} (h : leaseGrantRespDecodeC bs = some c) :
    leaseGrantRespSize c ≤ bs.length := by
  have := leaseGrantRespDecodeInto_size bs.length bs leaseGrantRespEmpty c (Nat.le_refl _) h
  simpa [leaseGrantRespSize, leaseGrantRespEmpty, optLenSize, varSize, EtcdPb.lenSize] using this

/-- The sub-message's unknown fields are valid, and the string is UTF-8. -/
def leaseGrantRespSubValid (c : LeaseGrantRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ utf8Valid c.error = true

theorem leaseGrantRespApplyK_valid {c c1 : LeaseGrantRespC} {p : Nat × Wire.FVal}
    (hc : leaseGrantRespSubValid c) (h : leaseGrantRespApplyK c p = some c1) : leaseGrantRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold leaseGrantRespApplyK at h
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
  · cases h; exact ⟨hu1, hu2⟩
  · cases h; exact ⟨hu1, hu2⟩
  · split at h
    · cases h; exact ⟨hu1, by assumption⟩
    · cases h
  · cases h; exact ⟨hu1, hu2⟩

theorem leaseGrantRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseGrantRespC),
    leaseGrantRespSubValid c → leaseGrantRespFold (some c) ks = some c' → leaseGrantRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseGrantRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseGrantRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseGrantRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseGrantRespFold_none ks
      simp only [leaseGrantRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseGrantRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem leaseGrantRespDecodeC_valid {bs : List w8} {c : LeaseGrantRespC} (h : leaseGrantRespDecodeC bs = some c) :
    leaseGrantRespUfValid c ∧ utf8Valid c.error = true := by
  unfold leaseGrantRespDecodeC leaseGrantRespDecodeInto at h
  cases hd : Wire.decode leaseGrantRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseGrantRespFold (some leaseGrantRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseGrantRespFold_valid p.1 leaseGrantRespEmpty c'
        (by simp [leaseGrantRespSubValid, leaseGrantRespEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [leaseGrantRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
