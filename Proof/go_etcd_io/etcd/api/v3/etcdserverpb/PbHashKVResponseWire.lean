/-
**The wire format of an `etcdserverpb.HashKVResponse`** (#37 S4.3 batch I, 2026-12-04; `PbLeaseKeepAliveResponseWire.lean`
with `PbHashResponseWire.lean`'s `uint32` before its two `int64`s): `header` (a `ResponseHeader`), `hash` (`uint32`),
`compact_revision` and `hash_revision` (`int64`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  uint32 hash = 2;  int64 compact_revision = 3;  int64 hash_revision = 4;`

The `uint32` as `HashResponse`'s (the varint of its zero extension, read back as the low 32 bits:
`hashResp_zext_eq_zero`, `hashResp_ofNat_zext`, `hashResp_zextSize_le`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `HashKVResponse`'s wire content**: the sub-message's presence and content, the scalars, and
the unknown fields' bytes. -/
structure HashKVRespC where
  header : Option HdrC
  hash : w32
  compactRevision : w64
  hashRevision : w64
  uf : List w8

/-- **protobuf's size of a `HashKVResponse`.** -/
def hashKVRespSize (c : HashKVRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize (W64 (uint.Z c.hash)) + varSize c.compactRevision +
    varSize c.hashRevision + c.uf.length

def hashKVRespRecs (c : HashKVRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat (W64 (uint.Z c.hash))) ++
    varF 3 (uint.nat c.compactRevision) ++ varF 4 (uint.nat c.hashRevision)

/-- **The bytes protobuf-go writes for a `HashKVResponse` holding `c`.** -/
def hashKVRespEnc (c : HashKVRespC) : List w8 := Wire.encode (hashKVRespRecs c) c.uf

theorem hashKVRespEnc_length (c : HashKVRespC) : (hashKVRespEnc c).length = hashKVRespSize c := by
  unfold hashKVRespEnc hashKVRespRecs hashKVRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 2 (by decide), varF_length' 3 (by decide), varF_length' 4 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

theorem hashKVResp_encFields_varF (num : Nat) (x : w64) :
    Wire.encFields (varF num (uint.nat x)) = (if x = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat x)) := by
  have hx : (uint.nat x = 0) ↔ x = 0 := uint_nat_eq_zero x
  unfold varF
  by_cases hd : x = 0
  · simp [hd, Wire.encFields]
  · rw [if_neg hd, if_neg (show ¬ uint.nat x = 0 from fun h => hd (hx.1 h))]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **`hashKVRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem hashKVRespEnc_unfold (c : HashKVRespC) :
    hashKVRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if W64 (uint.Z c.hash) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (uint.Z c.hash)))) ++
      (if c.compactRevision = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.compactRevision)) ++
      (if c.hashRevision = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.hashRevision)) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold hashKVRespEnc hashKVRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, h1,
    hashKVResp_encFields_varF 2, hashKVResp_encFields_varF 3, hashKVResp_encFields_varF 4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten), or `none` where the
sub-message's bytes do not decode. -/
def hashKVRespApplyK (c : HashKVRespC) (p : Nat × Wire.FVal) : Option HashKVRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with hash := BitVec.ofNat 32 n }
  | (3, .varint n) => some { c with compactRevision := BitVec.ofNat 64 n }
  | (4, .varint n) => some { c with hashRevision := BitVec.ofNat 64 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def hashKVRespFold (oc : Option HashKVRespC) (ks : List (Nat × Wire.FVal)) : Option HashKVRespC :=
  ks.foldl (fun oc p => oc.bind (hashKVRespApplyK · p)) oc

/-- **`bs` decoded into a `HashKVResponse` holding `c`** (merging), or `none` where it errs. -/
def hashKVRespDecodeInto (c : HashKVRespC) (bs : List w8) : Option HashKVRespC :=
  (Wire.decode hashKVRespSchema bs).bind fun p =>
    (hashKVRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def hashKVRespEmpty : HashKVRespC := ⟨none, 0, 0, 0, []⟩

/-- **`proto.Unmarshal` into a `HashKVResponse`.** -/
def hashKVRespDecodeC (bs : List w8) : Option HashKVRespC := hashKVRespDecodeInto hashKVRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def hashKVRespStep (c : HashKVRespC) (num wt : Nat) (bs : List w8) : Option (HashKVRespC × List w8) :=
  if Wire.known hashKVRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (hashKVRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem hashKVRespFold_none (ks : List (Nat × Wire.FVal)) : hashKVRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [hashKVRespFold] using ih

theorem hashKVRespApplyK_uf {c c' : HashKVRespC} {p : Nat × Wire.FVal}
    (h : hashKVRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold hashKVRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem hashKVRespApplyK_setuf (c : HashKVRespC) (u : List w8) (p : Nat × Wire.FVal) :
    hashKVRespApplyK { c with uf := u } p =
      (hashKVRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold hashKVRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem hashKVRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : HashKVRespC) (u : List w8),
    hashKVRespFold (some { c with uf := u }) ks =
      (hashKVRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [hashKVRespFold, List.foldl_cons, Option.bind_some]
    rw [hashKVRespApplyK_setuf]
    cases h : hashKVRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (hashKVRespApplyK · p)) none ks = none :=
        hashKVRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [hashKVRespFold] at this
      exact this

theorem hashKVRespDecodeInto_nil (c : HashKVRespC) : hashKVRespDecodeInto c [] = some c := by
  simp [hashKVRespDecodeInto, Wire.decode_nil, hashKVRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem hashKVRespDecodeInto_step (c : HashKVRespC) (bs : List w8) (hne : bs ≠ []) :
    hashKVRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match hashKVRespStep c num wt r with
          | none => none
          | some (c', r') => hashKVRespDecodeInto c' r' := by
  unfold hashKVRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold hashKVRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : hashKVRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode hashKVRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, hashKVRespFold, List.foldl_cons, ha]
            have := hashKVRespFold_none p.1
            simp only [hashKVRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode hashKVRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, hashKVRespFold, List.foldl_cons, ha]
            have hu := hashKVRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (hashKVRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode hashKVRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [hashKVRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : hashKVRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def hashKVRespUfValid (c : HashKVRespC) : Prop :=
  ufWire hashKVRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem hashKVRespRecs_ok (c : HashKVRespC) (hs : hashKVRespSize c < 2 ^ 63) :
    ∀ p ∈ hashKVRespRecs c, Wire.RecOk hashKVRespSchema p := by
  intro p hp
  rcases c with ⟨h, z, x, y, u⟩
  simp only [hashKVRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, hashKVRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [hashKVRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, hashKVRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, hashKVRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, hashKVRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem hashKVRespFold_append (oc : Option HashKVRespC) (a b : List (Nat × Wire.FVal)) :
    hashKVRespFold oc (a ++ b) = hashKVRespFold (hashKVRespFold oc a) b := by
  simp [hashKVRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `HashKVResponse`'s encoding back to it.** -/
theorem hashKVRespDecodeC_enc (c : HashKVRespC) (hu : hashKVRespUfValid c)
    (hs : hashKVRespSize c < 2 ^ 63) :
    hashKVRespDecodeC (hashKVRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [hashKVRespDecodeC, hashKVRespDecodeInto, hashKVRespEnc,
    Wire.decode_encode (hashKVRespRecs_ok c hs) hu0]
  rcases c with ⟨h, z, x, y, u⟩
  simp only [Option.bind_some, hashKVRespRecs, hashKVRespFold_append]
  have e1 : hashKVRespFold (some hashKVRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { hashKVRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [hashKVRespFold, hashKVRespApplyK, hashKVRespEmpty, this, Wire.optF]
  have e2' : ∀ c0 : HashKVRespC, hashKVRespFold (some c0) (varF 2 (uint.nat (W64 (uint.Z z)))) =
      some { c0 with hash := if z = 0 then c0.hash else z } := by
    intro c0
    unfold varF
    by_cases hz : z = 0
    · subst hz; simp [hashKVRespFold]
    · have : ¬ uint.nat (W64 (uint.Z z)) = 0 := fun e =>
        hz ((hashResp_zext_eq_zero z).1 ((uint_nat_eq_zero _).1 e))
      simp only [this, hz, ite_false, hashKVRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        hashKVRespApplyK, hashResp_ofNat_zext]
  have e2 : ∀ c0 : HashKVRespC, hashKVRespFold (some c0) (varF 3 (uint.nat x)) =
      some { c0 with compactRevision := if x = 0 then c0.compactRevision else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [hashKVRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, hashKVRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        hashKVRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : HashKVRespC, hashKVRespFold (some c0) (varF 4 (uint.nat y)) =
      some { c0 with hashRevision := if y = 0 then c0.hashRevision else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [hashKVRespFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, hashKVRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        hashKVRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2', e2, e3]
  by_cases hz : z = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    (try simp only [Option.map_some, Option.some.injEq, hashKVRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hz]) <;> (try rw [if_neg hx]) <;> (try rw [if_neg hy]) <;>
    (try subst hz) <;> (try subst hx) <;> (try subst hy) <;> rfl

theorem hashKVRespStep_drop {c c' : HashKVRespC} {num wt : Nat} {bs r : List w8}
    (h : hashKVRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold hashKVRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : hashKVRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_hashKVResp (num wt : Nat) :
    Wire.known hashKVRespSchema num wt = true ↔
      (num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 0) := by
  simp only [Wire.known, hashKVRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem hashKVRespStep_len (c : HashKVRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    hashKVRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (hashKVRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold hashKVRespStep
  have : Wire.known hashKVRespSchema num 2 = true := (known_hashKVResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem hashKVRespStep_var (c : HashKVRespC) (num : Nat) (hn : num = 2 ∨ num = 3 ∨ num = 4) (bs : List w8) :
    hashKVRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (hashKVRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold hashKVRespStep
  have : Wire.known hashKVRespSchema num 0 = true := (known_hashKVResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem hashKVRespStep_unknown (c : HashKVRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 0))) :
    hashKVRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold hashKVRespStep
  have : Wire.known hashKVRespSchema num wt = false := by
    cases hk : Wire.known hashKVRespSchema num wt
    · rfl
    · exact absurd ((known_hashKVResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem hashKVRespStep_size {c c1 : HashKVRespC} {num wt : Nat} {r r1 : List w8}
    (h : hashKVRespStep c num wt r = some (c1, r1)) :
    hashKVRespSize c1 + r1.length ≤ hashKVRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [hashKVRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [hashKVRespApplyK] at h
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
          simp only [hashKVRespSize, Option.map_some, List.length_drop]
          omega
    · rw [hashKVRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have := hashResp_zextSize_le x
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl <;>
          simp only [hashKVRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [hashKVRespSize] <;> omega
  · rw [hashKVRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [hashKVRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem hashKVRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : HashKVRespC), bs.length ≤ n →
    hashKVRespDecodeInto c bs = some c' → hashKVRespSize c' ≤ hashKVRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [hashKVRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [hashKVRespDecodeInto_nil] at h
      cases h; simp
    rw [hashKVRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : hashKVRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := hashKVRespStep_size hst
        have hsuf := (hashKVRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `HashKVResponse` is no bigger than its bytes.** -/
theorem hashKVRespDecodeC_size {bs : List w8} {c : HashKVRespC} (h : hashKVRespDecodeC bs = some c) :
    hashKVRespSize c ≤ bs.length := by
  have := hashKVRespDecodeInto_size bs.length bs hashKVRespEmpty c (Nat.le_refl _) h
  simpa [hashKVRespSize, hashKVRespEmpty, optLenSize, varSize] using this

/-- The sub-message's unknown fields are valid. -/
def hashKVRespSubValid (c : HashKVRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem hashKVRespApplyK_valid {c c1 : HashKVRespC} {p : Nat × Wire.FVal}
    (hc : hashKVRespSubValid c) (h : hashKVRespApplyK c p = some c1) : hashKVRespSubValid c1 := by
  unfold hashKVRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hc h0 hh
  · cases h; exact hc
  · cases h; exact hc
  · cases h; exact hc
  · cases h; exact hc

theorem hashKVRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : HashKVRespC),
    hashKVRespSubValid c → hashKVRespFold (some c) ks = some c' → hashKVRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [hashKVRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [hashKVRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : hashKVRespApplyK c p with
    | none =>
      rw [h1] at h
      have := hashKVRespFold_none ks
      simp only [hashKVRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (hashKVRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem hashKVRespDecodeC_valid {bs : List w8} {c : HashKVRespC}
    (h : hashKVRespDecodeC bs = some c) : hashKVRespUfValid c := by
  unfold hashKVRespDecodeC hashKVRespDecodeInto at h
  cases hd : Wire.decode hashKVRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : hashKVRespFold (some hashKVRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := hashKVRespFold_valid p.1 hashKVRespEmpty c'
        (by intro h e; simp [hashKVRespEmpty] at e) hf
      refine ⟨?_, hv⟩
      simpa [hashKVRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
