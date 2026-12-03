/-
**The wire format of an `etcdserverpb.LeaseKeepAliveResponse`** (#37 S4.3 batch B, 2026-12-03; by the S4.1 recipe,
from `PbLeaseGrantResponseWire.lean` without its string): `header` (a `ResponseHeader`), `ID` and `TTL` (`int64`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  int64 ID = 2;  int64 TTL = 3;`
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `LeaseKeepAliveResponse`'s wire content**: the sub-message's presence and content, the scalars, and
the unknown fields' bytes. -/
structure LeaseKeepAliveRespC where
  header : Option HdrC
  id : w64
  ttl : w64
  uf : List w8

/-- **protobuf's size of a `LeaseKeepAliveResponse`.** -/
def leaseKeepAliveRespSize (c : LeaseKeepAliveRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize c.id + varSize c.ttl + c.uf.length

def leaseKeepAliveRespRecs (c : LeaseKeepAliveRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat c.id) ++ varF 3 (uint.nat c.ttl)

/-- **The bytes protobuf-go writes for a `LeaseKeepAliveResponse` holding `c`.** -/
def leaseKeepAliveRespEnc (c : LeaseKeepAliveRespC) : List w8 := Wire.encode (leaseKeepAliveRespRecs c) c.uf

theorem leaseKeepAliveRespEnc_length (c : LeaseKeepAliveRespC) : (leaseKeepAliveRespEnc c).length = leaseKeepAliveRespSize c := by
  unfold leaseKeepAliveRespEnc leaseKeepAliveRespRecs leaseKeepAliveRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 2 (by decide), varF_length 3 (by decide)]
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

/-- **`leaseKeepAliveRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseKeepAliveRespEnc_unfold (c : LeaseKeepAliveRespC) :
    leaseKeepAliveRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.id = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.id)) ++
      (if c.ttl = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.ttl)) ++ c.uf := by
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
  unfold leaseKeepAliveRespEnc leaseKeepAliveRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h1, h2, h3]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten), or `none` where the
sub-message's bytes do not decode. -/
def leaseKeepAliveRespApplyK (c : LeaseKeepAliveRespC) (p : Nat × Wire.FVal) : Option LeaseKeepAliveRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with id := BitVec.ofNat 64 n }
  | (3, .varint n) => some { c with ttl := BitVec.ofNat 64 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseKeepAliveRespFold (oc : Option LeaseKeepAliveRespC) (ks : List (Nat × Wire.FVal)) : Option LeaseKeepAliveRespC :=
  ks.foldl (fun oc p => oc.bind (leaseKeepAliveRespApplyK · p)) oc

/-- **`bs` decoded into a `LeaseKeepAliveResponse` holding `c`** (merging), or `none` where it errs. -/
def leaseKeepAliveRespDecodeInto (c : LeaseKeepAliveRespC) (bs : List w8) : Option LeaseKeepAliveRespC :=
  (Wire.decode leaseKeepAliveRespSchema bs).bind fun p =>
    (leaseKeepAliveRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseKeepAliveRespEmpty : LeaseKeepAliveRespC := ⟨none, 0, 0, []⟩

/-- **`proto.Unmarshal` into a `LeaseKeepAliveResponse`.** -/
def leaseKeepAliveRespDecodeC (bs : List w8) : Option LeaseKeepAliveRespC := leaseKeepAliveRespDecodeInto leaseKeepAliveRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseKeepAliveRespStep (c : LeaseKeepAliveRespC) (num wt : Nat) (bs : List w8) : Option (LeaseKeepAliveRespC × List w8) :=
  if Wire.known leaseKeepAliveRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseKeepAliveRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseKeepAliveRespFold_none (ks : List (Nat × Wire.FVal)) : leaseKeepAliveRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseKeepAliveRespFold] using ih

theorem leaseKeepAliveRespApplyK_uf {c c' : LeaseKeepAliveRespC} {p : Nat × Wire.FVal}
    (h : leaseKeepAliveRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold leaseKeepAliveRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem leaseKeepAliveRespApplyK_setuf (c : LeaseKeepAliveRespC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseKeepAliveRespApplyK { c with uf := u } p =
      (leaseKeepAliveRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseKeepAliveRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · rfl

theorem leaseKeepAliveRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseKeepAliveRespC) (u : List w8),
    leaseKeepAliveRespFold (some { c with uf := u }) ks =
      (leaseKeepAliveRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseKeepAliveRespFold, List.foldl_cons, Option.bind_some]
    rw [leaseKeepAliveRespApplyK_setuf]
    cases h : leaseKeepAliveRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseKeepAliveRespApplyK · p)) none ks = none :=
        leaseKeepAliveRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseKeepAliveRespFold] at this
      exact this

theorem leaseKeepAliveRespDecodeInto_nil (c : LeaseKeepAliveRespC) : leaseKeepAliveRespDecodeInto c [] = some c := by
  simp [leaseKeepAliveRespDecodeInto, Wire.decode_nil, leaseKeepAliveRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseKeepAliveRespDecodeInto_step (c : LeaseKeepAliveRespC) (bs : List w8) (hne : bs ≠ []) :
    leaseKeepAliveRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseKeepAliveRespStep c num wt r with
          | none => none
          | some (c', r') => leaseKeepAliveRespDecodeInto c' r' := by
  unfold leaseKeepAliveRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseKeepAliveRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseKeepAliveRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseKeepAliveRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseKeepAliveRespFold, List.foldl_cons, ha]
            have := leaseKeepAliveRespFold_none p.1
            simp only [leaseKeepAliveRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseKeepAliveRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseKeepAliveRespFold, List.foldl_cons, ha]
            have hu := leaseKeepAliveRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseKeepAliveRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseKeepAliveRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseKeepAliveRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseKeepAliveRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseKeepAliveRespUfValid (c : LeaseKeepAliveRespC) : Prop :=
  ufWire leaseKeepAliveRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem leaseKeepAliveRespRecs_ok (c : LeaseKeepAliveRespC) (hs : leaseKeepAliveRespSize c < 2 ^ 63) :
    ∀ p ∈ leaseKeepAliveRespRecs c, Wire.RecOk leaseKeepAliveRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, y, u⟩
  simp only [leaseKeepAliveRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, leaseKeepAliveRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [leaseKeepAliveRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseKeepAliveRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseKeepAliveRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem leaseKeepAliveRespFold_append (oc : Option LeaseKeepAliveRespC) (a b : List (Nat × Wire.FVal)) :
    leaseKeepAliveRespFold oc (a ++ b) = leaseKeepAliveRespFold (leaseKeepAliveRespFold oc a) b := by
  simp [leaseKeepAliveRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `LeaseKeepAliveResponse`'s encoding back to it.** -/
theorem leaseKeepAliveRespDecodeC_enc (c : LeaseKeepAliveRespC) (hu : leaseKeepAliveRespUfValid c)
    (hs : leaseKeepAliveRespSize c < 2 ^ 63) :
    leaseKeepAliveRespDecodeC (leaseKeepAliveRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [leaseKeepAliveRespDecodeC, leaseKeepAliveRespDecodeInto, leaseKeepAliveRespEnc,
    Wire.decode_encode (leaseKeepAliveRespRecs_ok c hs) hu0]
  rcases c with ⟨h, x, y, u⟩
  simp only [Option.bind_some, leaseKeepAliveRespRecs, leaseKeepAliveRespFold_append]
  have e1 : leaseKeepAliveRespFold (some leaseKeepAliveRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { leaseKeepAliveRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [leaseKeepAliveRespFold, leaseKeepAliveRespApplyK, leaseKeepAliveRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : LeaseKeepAliveRespC, leaseKeepAliveRespFold (some c0) (varF 2 (uint.nat x)) =
      some { c0 with id := if x = 0 then c0.id else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [leaseKeepAliveRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, leaseKeepAliveRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseKeepAliveRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : LeaseKeepAliveRespC, leaseKeepAliveRespFold (some c0) (varF 3 (uint.nat y)) =
      some { c0 with ttl := if y = 0 then c0.ttl else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [leaseKeepAliveRespFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, leaseKeepAliveRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseKeepAliveRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2, e3]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    (try simp only [Option.map_some, Option.some.injEq, leaseKeepAliveRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hx]) <;> (try rw [if_neg hy]) <;>
    (try subst hx) <;> (try subst hy) <;> rfl

theorem leaseKeepAliveRespStep_drop {c c' : LeaseKeepAliveRespC} {num wt : Nat} {bs r : List w8}
    (h : leaseKeepAliveRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseKeepAliveRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseKeepAliveRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseKeepAliveResp (num wt : Nat) :
    Wire.known leaseKeepAliveRespSchema num wt = true ↔
      (num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0) := by
  simp only [Wire.known, leaseKeepAliveRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseKeepAliveRespStep_len (c : LeaseKeepAliveRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    leaseKeepAliveRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseKeepAliveRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseKeepAliveRespStep
  have : Wire.known leaseKeepAliveRespSchema num 2 = true := (known_leaseKeepAliveResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseKeepAliveRespStep_var (c : LeaseKeepAliveRespC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    leaseKeepAliveRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (leaseKeepAliveRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold leaseKeepAliveRespStep
  have : Wire.known leaseKeepAliveRespSchema num 0 = true := (known_leaseKeepAliveResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseKeepAliveRespStep_unknown (c : LeaseKeepAliveRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0))) :
    leaseKeepAliveRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseKeepAliveRespStep
  have : Wire.known leaseKeepAliveRespSchema num wt = false := by
    cases hk : Wire.known leaseKeepAliveRespSchema num wt
    · rfl
    · exact absurd ((known_leaseKeepAliveResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseKeepAliveRespStep_size {c c1 : LeaseKeepAliveRespC} {num wt : Nat} {r r1 : List w8}
    (h : leaseKeepAliveRespStep c num wt r = some (c1, r1)) :
    leaseKeepAliveRespSize c1 + r1.length ≤ leaseKeepAliveRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 2) ∨ ((num = 2 ∨ num = 3) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [leaseKeepAliveRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [leaseKeepAliveRespApplyK] at h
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
          simp only [leaseKeepAliveRespSize, Option.map_some, List.length_drop]
          omega
    · rw [leaseKeepAliveRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl <;>
          simp only [leaseKeepAliveRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [leaseKeepAliveRespSize] <;> (repeat' split) <;> omega
  · rw [leaseKeepAliveRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseKeepAliveRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseKeepAliveRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseKeepAliveRespC), bs.length ≤ n →
    leaseKeepAliveRespDecodeInto c bs = some c' → leaseKeepAliveRespSize c' ≤ leaseKeepAliveRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseKeepAliveRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseKeepAliveRespDecodeInto_nil] at h
      cases h; simp
    rw [leaseKeepAliveRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseKeepAliveRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseKeepAliveRespStep_size hst
        have hsuf := (leaseKeepAliveRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseKeepAliveResponse` is no bigger than its bytes.** -/
theorem leaseKeepAliveRespDecodeC_size {bs : List w8} {c : LeaseKeepAliveRespC} (h : leaseKeepAliveRespDecodeC bs = some c) :
    leaseKeepAliveRespSize c ≤ bs.length := by
  have := leaseKeepAliveRespDecodeInto_size bs.length bs leaseKeepAliveRespEmpty c (Nat.le_refl _) h
  simpa [leaseKeepAliveRespSize, leaseKeepAliveRespEmpty, optLenSize, varSize] using this

/-- The sub-message's unknown fields are valid. -/
def leaseKeepAliveRespSubValid (c : LeaseKeepAliveRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem leaseKeepAliveRespApplyK_valid {c c1 : LeaseKeepAliveRespC} {p : Nat × Wire.FVal}
    (hc : leaseKeepAliveRespSubValid c) (h : leaseKeepAliveRespApplyK c p = some c1) : leaseKeepAliveRespSubValid c1 := by
  unfold leaseKeepAliveRespApplyK at h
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

theorem leaseKeepAliveRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseKeepAliveRespC),
    leaseKeepAliveRespSubValid c → leaseKeepAliveRespFold (some c) ks = some c' → leaseKeepAliveRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseKeepAliveRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseKeepAliveRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseKeepAliveRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseKeepAliveRespFold_none ks
      simp only [leaseKeepAliveRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseKeepAliveRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem leaseKeepAliveRespDecodeC_valid {bs : List w8} {c : LeaseKeepAliveRespC}
    (h : leaseKeepAliveRespDecodeC bs = some c) : leaseKeepAliveRespUfValid c := by
  unfold leaseKeepAliveRespDecodeC leaseKeepAliveRespDecodeInto at h
  cases hd : Wire.decode leaseKeepAliveRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseKeepAliveRespFold (some leaseKeepAliveRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseKeepAliveRespFold_valid p.1 leaseKeepAliveRespEmpty c'
        (by intro h e; simp [leaseKeepAliveRespEmpty] at e) hf
      refine ⟨?_, hv⟩
      simpa [leaseKeepAliveRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
