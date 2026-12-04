/-
**The wire format of an `etcdserverpb.HashResponse`** (#37 S4.3 batch I, 2026-12-04; `PbLeaseKeepAliveResponseWire.lean`
without its `TTL`, its `int64` `ID` a `uint32` `hash`): `header` (a `ResponseHeader`), `hash` (`uint32`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  uint32 hash = 2;`

A `uint32` is written iff non-zero, as the varint of its zero extension (`uint64(m.Hash)`); read back as the
varint's low 32 bits (`uint32(v)`).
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

/-- **A `HashResponse`'s wire content**: the sub-message's presence and content, the scalars, and
the unknown fields' bytes. -/
structure HashRespC where
  header : Option HdrC
  hash : w32
  uf : List w8

/-- **protobuf's size of a `HashResponse`.** -/
def hashRespSize (c : HashRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize (W64 (uint.Z c.hash)) + c.uf.length

def hashRespRecs (c : HashRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat (W64 (uint.Z c.hash)))

/-- **The bytes protobuf-go writes for a `HashResponse` holding `c`.** -/
def hashRespEnc (c : HashRespC) : List w8 := Wire.encode (hashRespRecs c) c.uf

theorem hashResp_zext_eq_zero (t : w32) : (W64 (uint.Z t) = 0) ↔ t = 0 := by
  have ht := t.isLt
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    apply BitVec.eq_of_toNat_eq
    simp only [uint.Z, W64, BitVec.toNat_ofInt] at h1
    have h0 : (0 : w64).toNat = 0 := rfl
    have h0' : (0 : w32).toNat = 0 := rfl
    rw [h0'] ; omega
  · intro h; subst h; rfl

theorem hashResp_ofNat_zext (t : w32) : BitVec.ofNat 32 (uint.nat (W64 (uint.Z t))) = t := by
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [uint.nat, uint.Z, W64, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- A `uint32` read from a varint `x` (its low 32 bits) re-encodes in at most `x`'s varint. -/
theorem hashResp_zextSize_le (x : Nat) :
    varSize (W64 (uint.Z (BitVec.ofNat 32 x : w32))) ≤ 1 + varintSize x := by
  have hv : uint.nat (W64 (uint.Z (BitVec.ofNat 32 x : w32))) ≤ x := by
    simp only [uint.nat, uint.Z, W64, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have := Nat.mod_le x (2 ^ 32)
    omega
  have := varintSize_mono x _ hv
  unfold varSize
  split <;> omega

theorem hashRespEnc_length (c : HashRespC) : (hashRespEnc c).length = hashRespSize c := by
  unfold hashRespEnc hashRespRecs hashRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length 2 (by decide)]
  have hx : (uint.nat (W64 (uint.Z c.hash)) = 0) ↔ W64 (uint.Z c.hash) = 0 := uint_nat_eq_zero _
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]
  unfold varSize
  by_cases hd : W64 (uint.Z c.hash) = 0
  · simp [hd]
  · simp only [hd, show ¬ uint.nat (W64 (uint.Z c.hash)) = 0 from fun h => hd (hx.1 h), ite_false]

/-- **`hashRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem hashRespEnc_unfold (c : HashRespC) :
    hashRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if W64 (uint.Z c.hash) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (uint.Z c.hash)))) ++
      c.uf := by
  have hx : (uint.nat (W64 (uint.Z c.hash)) = 0) ↔ W64 (uint.Z c.hash) = 0 := uint_nat_eq_zero _
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (varF 2 (uint.nat (W64 (uint.Z c.hash)))) =
      (if W64 (uint.Z c.hash) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (uint.Z c.hash)))) := by
    unfold varF
    by_cases hd : W64 (uint.Z c.hash) = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat (W64 (uint.Z c.hash)) = 0 from fun h => hd (hx.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold hashRespEnc hashRespRecs Wire.encode
  rw [Wire.encFields_append, h1, h2]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten), or `none` where the
sub-message's bytes do not decode. -/
def hashRespApplyK (c : HashRespC) (p : Nat × Wire.FVal) : Option HashRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with hash := BitVec.ofNat 32 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def hashRespFold (oc : Option HashRespC) (ks : List (Nat × Wire.FVal)) : Option HashRespC :=
  ks.foldl (fun oc p => oc.bind (hashRespApplyK · p)) oc

/-- **`bs` decoded into a `HashResponse` holding `c`** (merging), or `none` where it errs. -/
def hashRespDecodeInto (c : HashRespC) (bs : List w8) : Option HashRespC :=
  (Wire.decode hashRespSchema bs).bind fun p =>
    (hashRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def hashRespEmpty : HashRespC := ⟨none, 0, []⟩

/-- **`proto.Unmarshal` into a `HashResponse`.** -/
def hashRespDecodeC (bs : List w8) : Option HashRespC := hashRespDecodeInto hashRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def hashRespStep (c : HashRespC) (num wt : Nat) (bs : List w8) : Option (HashRespC × List w8) :=
  if Wire.known hashRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (hashRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem hashRespFold_none (ks : List (Nat × Wire.FVal)) : hashRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [hashRespFold] using ih

theorem hashRespApplyK_uf {c c' : HashRespC} {p : Nat × Wire.FVal}
    (h : hashRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold hashRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl

theorem hashRespApplyK_setuf (c : HashRespC) (u : List w8) (p : Nat × Wire.FVal) :
    hashRespApplyK { c with uf := u } p =
      (hashRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold hashRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl

theorem hashRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : HashRespC) (u : List w8),
    hashRespFold (some { c with uf := u }) ks =
      (hashRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [hashRespFold, List.foldl_cons, Option.bind_some]
    rw [hashRespApplyK_setuf]
    cases h : hashRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (hashRespApplyK · p)) none ks = none :=
        hashRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [hashRespFold] at this
      exact this

theorem hashRespDecodeInto_nil (c : HashRespC) : hashRespDecodeInto c [] = some c := by
  simp [hashRespDecodeInto, Wire.decode_nil, hashRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem hashRespDecodeInto_step (c : HashRespC) (bs : List w8) (hne : bs ≠ []) :
    hashRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match hashRespStep c num wt r with
          | none => none
          | some (c', r') => hashRespDecodeInto c' r' := by
  unfold hashRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold hashRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : hashRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode hashRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, hashRespFold, List.foldl_cons, ha]
            have := hashRespFold_none p.1
            simp only [hashRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode hashRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, hashRespFold, List.foldl_cons, ha]
            have hu := hashRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (hashRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode hashRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [hashRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : hashRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def hashRespUfValid (c : HashRespC) : Prop :=
  ufWire hashRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem hashRespRecs_ok (c : HashRespC) (hs : hashRespSize c < 2 ^ 63) :
    ∀ p ∈ hashRespRecs c, Wire.RecOk hashRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, u⟩
  simp only [hashRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, hashRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [hashRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, hashRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem hashRespFold_append (oc : Option HashRespC) (a b : List (Nat × Wire.FVal)) :
    hashRespFold oc (a ++ b) = hashRespFold (hashRespFold oc a) b := by
  simp [hashRespFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `HashResponse`'s encoding back to it.** -/
theorem hashRespDecodeC_enc (c : HashRespC) (hu : hashRespUfValid c)
    (hs : hashRespSize c < 2 ^ 63) :
    hashRespDecodeC (hashRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [hashRespDecodeC, hashRespDecodeInto, hashRespEnc,
    Wire.decode_encode (hashRespRecs_ok c hs) hu0]
  rcases c with ⟨h, x, u⟩
  simp only [Option.bind_some, hashRespRecs, hashRespFold_append]
  have e1 : hashRespFold (some hashRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { hashRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [hashRespFold, hashRespApplyK, hashRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : HashRespC, hashRespFold (some c0) (varF 2 (uint.nat (W64 (uint.Z x)))) =
      some { c0 with hash := if x = 0 then c0.hash else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [hashRespFold]
    · have : ¬ uint.nat (W64 (uint.Z x)) = 0 := fun e =>
        hx ((hashResp_zext_eq_zero x).1 ((uint_nat_eq_zero _).1 e))
      simp only [this, hx, ite_false, hashRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        hashRespApplyK, hashResp_ofNat_zext]
  rw [e1, e2]
  by_cases hx : x = 0 <;>
    (try simp only [Option.map_some, Option.some.injEq, hashRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hx]) <;>
    (try subst hx) <;> rfl

theorem hashRespStep_drop {c c' : HashRespC} {num wt : Nat} {bs r : List w8}
    (h : hashRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold hashRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : hashRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_hashResp (num wt : Nat) :
    Wire.known hashRespSchema num wt = true ↔
      (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) := by
  simp only [Wire.known, hashRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem hashRespStep_len (c : HashRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    hashRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (hashRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold hashRespStep
  have : Wire.known hashRespSchema num 2 = true := (known_hashResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem hashRespStep_var (c : HashRespC) (num : Nat) (hn : num = 2) (bs : List w8) :
    hashRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (hashRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold hashRespStep
  have : Wire.known hashRespSchema num 0 = true := (known_hashResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem hashRespStep_unknown (c : HashRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0))) :
    hashRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold hashRespStep
  have : Wire.known hashRespSchema num wt = false := by
    cases hk : Wire.known hashRespSchema num wt
    · rfl
    · exact absurd ((known_hashResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem hashRespStep_size {c c1 : HashRespC} {num wt : Nat} {r r1 : List w8}
    (h : hashRespStep c num wt r = some (c1, r1)) :
    hashRespSize c1 + r1.length ≤ hashRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [hashRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [hashRespApplyK] at h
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
          simp only [hashRespSize, Option.map_some, List.length_drop]
          omega
    · rw [hashRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := hashResp_zextSize_le x
        have hpx := varintSize_pos1 x
        subst hn
        simp only [hashRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [hashRespSize]
        have h0 : varSize (W64 (uint.Z c.hash)) ≥ 0 := Nat.zero_le _
        omega
  · rw [hashRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [hashRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem hashRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : HashRespC), bs.length ≤ n →
    hashRespDecodeInto c bs = some c' → hashRespSize c' ≤ hashRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [hashRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [hashRespDecodeInto_nil] at h
      cases h; simp
    rw [hashRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : hashRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := hashRespStep_size hst
        have hsuf := (hashRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `HashResponse` is no bigger than its bytes.** -/
theorem hashRespDecodeC_size {bs : List w8} {c : HashRespC} (h : hashRespDecodeC bs = some c) :
    hashRespSize c ≤ bs.length := by
  have := hashRespDecodeInto_size bs.length bs hashRespEmpty c (Nat.le_refl _) h
  simpa [hashRespSize, hashRespEmpty, optLenSize, varSize] using this

/-- The sub-message's unknown fields are valid. -/
def hashRespSubValid (c : HashRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem hashRespApplyK_valid {c c1 : HashRespC} {p : Nat × Wire.FVal}
    (hc : hashRespSubValid c) (h : hashRespApplyK c p = some c1) : hashRespSubValid c1 := by
  unfold hashRespApplyK at h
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

theorem hashRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : HashRespC),
    hashRespSubValid c → hashRespFold (some c) ks = some c' → hashRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [hashRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [hashRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : hashRespApplyK c p with
    | none =>
      rw [h1] at h
      have := hashRespFold_none ks
      simp only [hashRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (hashRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem hashRespDecodeC_valid {bs : List w8} {c : HashRespC}
    (h : hashRespDecodeC bs = some c) : hashRespUfValid c := by
  unfold hashRespDecodeC hashRespDecodeInto at h
  cases hd : Wire.decode hashRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : hashRespFold (some hashRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := hashRespFold_valid p.1 hashRespEmpty c'
        (by intro h e; simp [hashRespEmpty] at e) hf
      refine ⟨?_, hv⟩
      simpa [hashRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
