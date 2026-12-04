/-
**The wire format of an `etcdserverpb.SnapshotResponse`** (#37 S4.3 batch I, 2026-12-04; `PbLeaseGrantResponseWire.lean`
with its second `int64` a `bytes` field, as `PutRequest`'s `key`): `header` (a `ResponseHeader`), `remaining_bytes`
(`uint64`), `blob` (`bytes`), `version` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  uint64 remaining_bytes = 2;  bytes blob = 3;  string version = 4;`

The bytes and the string are each written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go checks
the string is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`): the
encoder appends it and then fails, the decoder fails (`snapshotRespApplyK`'s `none`). So a content marshals iff its
string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `snapshotRespDecodeC_enc` takes it.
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

/-- **A `SnapshotResponse`'s wire content**: the sub-message's presence and content, the scalars, the
string's bytes, and the unknown fields' bytes. -/
structure SnapshotRespC where
  header : Option HdrC
  remainingBytes : w64
  blob : List w8
  version : List w8
  uf : List w8

/-- **protobuf's size of a `SnapshotResponse`.** -/
def snapshotRespSize (c : SnapshotRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize c.remainingBytes + EtcdPb.lenSize c.blob + EtcdPb.lenSize c.version +
    c.uf.length

def snapshotRespRecs (c : SnapshotRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat c.remainingBytes) ++ lenF 3 c.blob ++
    lenF 4 c.version

/-- **The bytes protobuf-go writes for a `SnapshotResponse` holding `c`** (for a valid string). -/
def snapshotRespEnc (c : SnapshotRespC) : List w8 := Wire.encode (snapshotRespRecs c) c.uf

theorem snapshotRespEnc_length (c : SnapshotRespC) : (snapshotRespEnc c).length = snapshotRespSize c := by
  unfold snapshotRespEnc snapshotRespRecs snapshotRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 2 (by decide), lenF_length 3 (by decide), lenF_length 4 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`snapshotRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem snapshotRespEnc_unfold (c : SnapshotRespC) :
    snapshotRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.remainingBytes = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.remainingBytes)) ++
      (if c.blob = [] then [] else Wire.tag 3 2 ++ (varintEnc c.blob.length ++ c.blob)) ++
      (if c.version = [] then [] else Wire.tag 4 2 ++ (varintEnc c.version.length ++ c.version)) ++ c.uf := by
  have hx : (uint.nat c.remainingBytes = 0) ↔ c.remainingBytes = 0 := uint_nat_eq_zero c.remainingBytes
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (varF 2 (uint.nat c.remainingBytes)) =
      (if c.remainingBytes = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.remainingBytes)) := by
    unfold varF
    by_cases hd : c.remainingBytes = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat c.remainingBytes = 0 from fun h => hd (hx.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h3 : Wire.encFields (lenF 3 c.blob) =
      (if c.blob = [] then [] else Wire.tag 3 2 ++ (varintEnc c.blob.length ++ c.blob)) := by
    unfold lenF
    by_cases hd : c.blob = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h4 : Wire.encFields (lenF 4 c.version) =
      (if c.version = [] then [] else Wire.tag 4 2 ++ (varintEnc c.version.length ++ c.version)) := by
    unfold lenF
    by_cases hd : c.version = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold snapshotRespEnc snapshotRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, h1, h2, h3, h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten; the string overwritten if valid
UTF-8), or `none` where the sub-message's bytes do not decode or the string is not UTF-8. -/
def snapshotRespApplyK (c : SnapshotRespC) (p : Nat × Wire.FVal) : Option SnapshotRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with remainingBytes := BitVec.ofNat 64 n }
  | (3, .len bs) => some { c with blob := bs }
  | (4, .len bs) => if utf8Valid bs then some { c with version := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def snapshotRespFold (oc : Option SnapshotRespC) (ks : List (Nat × Wire.FVal)) : Option SnapshotRespC :=
  ks.foldl (fun oc p => oc.bind (snapshotRespApplyK · p)) oc

/-- **`bs` decoded into a `SnapshotResponse` holding `c`** (merging), or `none` where it errs. -/
def snapshotRespDecodeInto (c : SnapshotRespC) (bs : List w8) : Option SnapshotRespC :=
  (Wire.decode snapshotRespSchema bs).bind fun p =>
    (snapshotRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def snapshotRespEmpty : SnapshotRespC := ⟨none, 0, [], [], []⟩

/-- **`proto.Unmarshal` into a `SnapshotResponse`.** -/
def snapshotRespDecodeC (bs : List w8) : Option SnapshotRespC := snapshotRespDecodeInto snapshotRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def snapshotRespStep (c : SnapshotRespC) (num wt : Nat) (bs : List w8) : Option (SnapshotRespC × List w8) :=
  if Wire.known snapshotRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (snapshotRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem snapshotRespFold_none (ks : List (Nat × Wire.FVal)) : snapshotRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [snapshotRespFold] using ih

theorem snapshotRespApplyK_uf {c c' : SnapshotRespC} {p : Nat × Wire.FVal}
    (h : snapshotRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold snapshotRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem snapshotRespApplyK_setuf (c : SnapshotRespC) (u : List w8) (p : Nat × Wire.FVal) :
    snapshotRespApplyK { c with uf := u } p =
      (snapshotRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold snapshotRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl

theorem snapshotRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : SnapshotRespC) (u : List w8),
    snapshotRespFold (some { c with uf := u }) ks =
      (snapshotRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [snapshotRespFold, List.foldl_cons, Option.bind_some]
    rw [snapshotRespApplyK_setuf]
    cases h : snapshotRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (snapshotRespApplyK · p)) none ks = none :=
        snapshotRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [snapshotRespFold] at this
      exact this

theorem snapshotRespDecodeInto_nil (c : SnapshotRespC) : snapshotRespDecodeInto c [] = some c := by
  simp [snapshotRespDecodeInto, Wire.decode_nil, snapshotRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem snapshotRespDecodeInto_step (c : SnapshotRespC) (bs : List w8) (hne : bs ≠ []) :
    snapshotRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match snapshotRespStep c num wt r with
          | none => none
          | some (c', r') => snapshotRespDecodeInto c' r' := by
  unfold snapshotRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold snapshotRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : snapshotRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode snapshotRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, snapshotRespFold, List.foldl_cons, ha]
            have := snapshotRespFold_none p.1
            simp only [snapshotRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode snapshotRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, snapshotRespFold, List.foldl_cons, ha]
            have hu := snapshotRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (snapshotRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode snapshotRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [snapshotRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : snapshotRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def snapshotRespUfValid (c : SnapshotRespC) : Prop :=
  ufWire snapshotRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem snapshotRespRecs_ok (c : SnapshotRespC) (hs : snapshotRespSize c < 2 ^ 63) :
    ∀ p ∈ snapshotRespRecs c, Wire.RecOk snapshotRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, y, e, u⟩
  simp only [snapshotRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, snapshotRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [snapshotRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, snapshotRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize y
      simp only [snapshotRespSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, snapshotRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [snapshotRespSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, snapshotRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem snapshotRespFold_append (oc : Option SnapshotRespC) (a b : List (Nat × Wire.FVal)) :
    snapshotRespFold oc (a ++ b) = snapshotRespFold (snapshotRespFold oc a) b := by
  simp [snapshotRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `SnapshotResponse`'s encoding back to it**, its string valid UTF-8. -/
theorem snapshotRespDecodeC_enc (c : SnapshotRespC) (hu : snapshotRespUfValid c)
    (he : utf8Valid c.version = true) (hs : snapshotRespSize c < 2 ^ 63) :
    snapshotRespDecodeC (snapshotRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [snapshotRespDecodeC, snapshotRespDecodeInto, snapshotRespEnc,
    Wire.decode_encode (snapshotRespRecs_ok c hs) hu0]
  rcases c with ⟨h, x, y, e, u⟩
  simp only at he
  simp only [Option.bind_some, snapshotRespRecs, snapshotRespFold_append]
  have e1 : snapshotRespFold (some snapshotRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { snapshotRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [snapshotRespFold, snapshotRespApplyK, snapshotRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : SnapshotRespC, snapshotRespFold (some c0) (varF 2 (uint.nat x)) =
      some { c0 with remainingBytes := if x = 0 then c0.remainingBytes else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [snapshotRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, snapshotRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        snapshotRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : SnapshotRespC, snapshotRespFold (some c0) (lenF 3 y) =
      some { c0 with blob := if y = [] then c0.blob else y } := by
    intro c0
    unfold lenF
    by_cases hy : y = []
    · subst hy; simp [snapshotRespFold]
    · simp only [hy, ite_false, snapshotRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        snapshotRespApplyK]
  have e4 : ∀ c0 : SnapshotRespC, snapshotRespFold (some c0) (lenF 4 e) =
      some { c0 with version := if e = [] then c0.version else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [snapshotRespFold]
    · simp only [hd, ite_false, snapshotRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        snapshotRespApplyK, he, ite_true]
  rw [e1, e2, e3, e4]
  by_cases hx : x = 0 <;> by_cases hy : y = [] <;> by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, snapshotRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hx]) <;> (try rw [if_neg hy]) <;> (try rw [if_neg hd]) <;>
    (try subst hx) <;> (try subst hy) <;> (try subst hd) <;> rfl

theorem snapshotRespStep_drop {c c' : SnapshotRespC} {num wt : Nat} {bs r : List w8}
    (h : snapshotRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold snapshotRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : snapshotRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_snapshotResp (num wt : Nat) :
    Wire.known snapshotRespSchema num wt = true ↔
      ((num = 1 ∨ num = 3 ∨ num = 4) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) := by
  simp only [Wire.known, snapshotRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem snapshotRespStep_len (c : SnapshotRespC) (num : Nat) (hn : num = 1 ∨ num = 3 ∨ num = 4) (bs : List w8) :
    snapshotRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (snapshotRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold snapshotRespStep
  have : Wire.known snapshotRespSchema num 2 = true := (known_snapshotResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem snapshotRespStep_var (c : SnapshotRespC) (num : Nat) (hn : num = 2) (bs : List w8) :
    snapshotRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (snapshotRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold snapshotRespStep
  have : Wire.known snapshotRespSchema num 0 = true := (known_snapshotResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem snapshotRespStep_unknown (c : SnapshotRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 3 ∨ num = 4) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0))) :
    snapshotRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold snapshotRespStep
  have : Wire.known snapshotRespSchema num wt = false := by
    cases hk : Wire.known snapshotRespSchema num wt
    · rfl
    · exact absurd ((known_snapshotResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem snapshotRespStep_size {c c1 : SnapshotRespC} {num wt : Nat} {r r1 : List w8}
    (h : snapshotRespStep c num wt r = some (c1, r1)) :
    snapshotRespSize c1 + r1.length ≤ snapshotRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 3 ∨ num = 4) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [snapshotRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl
        · simp only [snapshotRespApplyK] at h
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
            simp only [snapshotRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [snapshotRespApplyK, Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lenSize_le (r0.take m)
          rw [hbl] at hb
          simp only [snapshotRespSize, List.length_drop]
          omega
        · simp only [snapshotRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [snapshotRespSize, List.length_drop]
            omega
          · simp at h
    · rw [snapshotRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        subst hn
        all_goals
          simp only [snapshotRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [snapshotRespSize] <;> (repeat' split) <;> omega
  · rw [snapshotRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [snapshotRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem snapshotRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : SnapshotRespC), bs.length ≤ n →
    snapshotRespDecodeInto c bs = some c' → snapshotRespSize c' ≤ snapshotRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [snapshotRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [snapshotRespDecodeInto_nil] at h
      cases h; simp
    rw [snapshotRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : snapshotRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := snapshotRespStep_size hst
        have hsuf := (snapshotRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `SnapshotResponse` is no bigger than its bytes.** -/
theorem snapshotRespDecodeC_size {bs : List w8} {c : SnapshotRespC} (h : snapshotRespDecodeC bs = some c) :
    snapshotRespSize c ≤ bs.length := by
  have := snapshotRespDecodeInto_size bs.length bs snapshotRespEmpty c (Nat.le_refl _) h
  simpa [snapshotRespSize, snapshotRespEmpty, optLenSize, varSize, EtcdPb.lenSize] using this

/-- The sub-message's unknown fields are valid, and the string is UTF-8. -/
def snapshotRespSubValid (c : SnapshotRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ utf8Valid c.version = true

theorem snapshotRespApplyK_valid {c c1 : SnapshotRespC} {p : Nat × Wire.FVal}
    (hc : snapshotRespSubValid c) (h : snapshotRespApplyK c p = some c1) : snapshotRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold snapshotRespApplyK at h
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

theorem snapshotRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : SnapshotRespC),
    snapshotRespSubValid c → snapshotRespFold (some c) ks = some c' → snapshotRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [snapshotRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [snapshotRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : snapshotRespApplyK c p with
    | none =>
      rw [h1] at h
      have := snapshotRespFold_none ks
      simp only [snapshotRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (snapshotRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem snapshotRespDecodeC_valid {bs : List w8} {c : SnapshotRespC} (h : snapshotRespDecodeC bs = some c) :
    snapshotRespUfValid c ∧ utf8Valid c.version = true := by
  unfold snapshotRespDecodeC snapshotRespDecodeInto at h
  cases hd : Wire.decode snapshotRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : snapshotRespFold (some snapshotRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := snapshotRespFold_valid p.1 snapshotRespEmpty c'
        (by simp [snapshotRespSubValid, snapshotRespEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [snapshotRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
