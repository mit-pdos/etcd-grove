/-
**The wire format of a `raxos.replica.src.RecorderResponse`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx3;
`mvccpb.Event`'s, `etcdserverpb/../mvccpb/PbEventWire.lean`: two optional message fields, both
`RecorderResponse.Proposal`s here, with an `int64` before them in place of the enum and a `bool` after them, as
`TxnResponse`'s `succeeded`).

`replica/src/consensus.proto` (proto3):
`message RecorderResponse { int64 S = 1; Proposal F = 2; Proposal M = 3; bool ClientBatchesNotFound = 4; }`.

The `int64` is written iff non-zero (its tag and varint), the `bool` iff set (its tag and `1`); a message field is
written iff its pointer is non-nil, and every occurrence decodes into the same sub-message (allocated at the first),
as `Event`'s. A `Proposal`'s strings are UTF-8-checked on both sides (`PbRecorderResponse_ProposalWire.lean`), so a
content marshals iff every present `Proposal`'s elements are UTF-8 (`qpRrMarshals`), and the round trip
`qpRrDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestWire
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_ProposalWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

open models_lab.pbcodec (utf8Valid)

/-- **A `RecorderResponse`'s wire content**: `S`, each `Proposal`'s presence and content, the flag, and the
unknown fields' bytes. -/
structure QpRrC where
  s : w64
  f : Option QpRrPropC
  m : Option QpRrPropC
  nf : Bool
  uf : List w8

/-- The flag's size: its tag and `1`, if set. -/
def qpRrBoolSize (b : Bool) : Nat := if b then 2 else 0

theorem qpRrBoolSize_le (b : Bool) : qpRrBoolSize b ≤ 2 := by cases b <;> simp [qpRrBoolSize]

/-- **protobuf's size of a `RecorderResponse`.** -/
def qpRrSize (c : QpRrC) : Nat :=
  varSize c.s + optLenSize (c.f.map qpRrPropSize) + optLenSize (c.m.map qpRrPropSize) + qpRrBoolSize c.nf +
    c.uf.length

def qpRrRecs (c : QpRrC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.s) ++ Wire.optF 2 (fun k => .len (qpRrPropEnc k)) c.f ++
    Wire.optF 3 (fun k => .len (qpRrPropEnc k)) c.m ++ boolF 4 c.nf

/-- **The bytes protobuf-go writes for a `RecorderResponse` holding `c`** (its `Proposal`s' elements UTF-8). -/
def qpRrEnc (c : QpRrC) : List w8 := Wire.encode (qpRrRecs c) c.uf

theorem qpRrEnc_length (c : QpRrC) : (qpRrEnc c).length = qpRrSize c := by
  rcases c with ⟨t, k, p, b, u⟩
  unfold qpRrEnc qpRrRecs qpRrSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length_w64 1 (by decide), boolF_length 4 (by decide)]
  cases k <;> cases p <;> cases b <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, qpRrPropEnc_length, varintSize, qpRrBoolSize] <;> omega

/-- **`qpRrEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpRrEnc_unfold (c : QpRrC) :
    qpRrEnc c =
      (if c.s = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.s)) ++
      (match c.f with
        | none => [] | some k => Wire.tag 2 2 ++ (varintEnc (qpRrPropSize k) ++ qpRrPropEnc k)) ++
      (match c.m with
        | none => [] | some k => Wire.tag 3 2 ++ (varintEnc (qpRrPropSize k) ++ qpRrPropEnc k)) ++
      (if c.nf then Wire.tag 4 0 ++ varintEnc 1 else []) ++ c.uf := by
  rcases c with ⟨t, k, p, b, u⟩
  unfold qpRrEnc qpRrRecs Wire.encode
  simp only [Wire.encFields_append, encFields_varF_w64, rangeReq_encFields_boolF]
  cases k <;> cases p <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, qpRrPropEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s four known cases: `S` overwritten, a
`Proposal`'s bytes decoded into it, allocated empty if nil, the flag set iff the varint is non-zero), or `none`
where a `Proposal`'s bytes do not decode. -/
def qpRrApplyK (c : QpRrC) (p : Nat × Wire.FVal) : Option QpRrC :=
  match p with
  | (1, .varint n) => some { c with s := BitVec.ofNat 64 n }
  | (2, .len bs) => (qpRrPropDecodeInto (c.f.getD qpRrPropEmpty) bs).map fun k => { c with f := some k }
  | (3, .len bs) => (qpRrPropDecodeInto (c.m.getD qpRrPropEmpty) bs).map fun k => { c with m := some k }
  | (4, .varint n) => some { c with nf := decide (n ≠ 0) }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpRrFold (oc : Option QpRrC) (ks : List (Nat × Wire.FVal)) : Option QpRrC :=
  ks.foldl (fun oc p => oc.bind (qpRrApplyK · p)) oc

/-- **`bs` decoded into a `RecorderResponse` holding `c`** (merging), or `none` where it errs. -/
def qpRrDecodeInto (c : QpRrC) (bs : List w8) : Option QpRrC :=
  (Wire.decode qpRrSchema bs).bind fun p =>
    (qpRrFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpRrEmpty : QpRrC := ⟨0, none, none, false, []⟩

/-- **`proto.Unmarshal` into a `RecorderResponse`.** -/
def qpRrDecodeC (bs : List w8) : Option QpRrC := qpRrDecodeInto qpRrEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpRrStep (c : QpRrC) (num wt : Nat) (bs : List w8) : Option (QpRrC × List w8) :=
  if Wire.known qpRrSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpRrApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpRrFold_none (ks : List (Nat × Wire.FVal)) : qpRrFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpRrFold] using ih

theorem qpRrApplyK_uf {c c' : QpRrC} {p : Nat × Wire.FVal} (h : qpRrApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold qpRrApplyK at h
  split at h
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl

theorem qpRrApplyK_setuf (c : QpRrC) (u : List w8) (p : Nat × Wire.FVal) :
    qpRrApplyK { c with uf := u } p = (qpRrApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpRrApplyK
  split
  · rfl
  · cases qpRrPropDecodeInto _ _ <;> rfl
  · cases qpRrPropDecodeInto _ _ <;> rfl
  · rfl
  · rfl

theorem qpRrFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpRrC) (u : List w8),
    qpRrFold (some { c with uf := u }) ks = (qpRrFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpRrFold, List.foldl_cons, Option.bind_some]
    rw [qpRrApplyK_setuf]
    cases h : qpRrApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpRrApplyK · p)) none ks = none := qpRrFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpRrFold] at this
      exact this

theorem qpRrDecodeInto_nil (c : QpRrC) : qpRrDecodeInto c [] = some c := by
  simp [qpRrDecodeInto, Wire.decode_nil, qpRrFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpRrDecodeInto_step (c : QpRrC) (bs : List w8) (hne : bs ≠ []) :
    qpRrDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpRrStep c num wt r with
          | none => none
          | some (c', r') => qpRrDecodeInto c' r' := by
  unfold qpRrDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpRrStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpRrApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpRrSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpRrFold, List.foldl_cons, ha]
            have := qpRrFold_none p.1
            simp only [qpRrFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpRrSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpRrFold, List.foldl_cons, ha]
            have hu := qpRrApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpRrApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpRrSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpRrFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpRrFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The `Proposal`s' validity -/

/-- **A `Proposal` as the decoder leaves it**: its unknown fields valid, its elements UTF-8. -/
def qpRrPropOk (k : QpRrPropC) : Prop := qpRrPropUfValid k ∧ ∀ s ∈ k.ids, utf8Valid s = true

/-- **Decoding into a `Proposal` keeps it as the decoder leaves it.** -/
theorem qpRrPropDecodeInto_ok {bs : List w8} {c c' : QpRrPropC} (hc : qpRrPropOk c)
    (h : qpRrPropDecodeInto c bs = some c') : qpRrPropOk c' := by
  unfold qpRrPropDecodeInto at h
  cases hd : Wire.decode qpRrPropSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpRrPropFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpRrPropFold_valid p.1 c c1 hc.2 hf
      refine ⟨?_, hv⟩
      show ufWire qpRrPropSchema (c.uf ++ p.2)
      exact ufWire_append hc.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem qpRrPropDecodeInto_size' {c c' : QpRrPropC} {bs : List w8} (h : qpRrPropDecodeInto c bs = some c') :
    qpRrPropSize c' ≤ qpRrPropSize c + bs.length := qpRrPropDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem qpRrPropOk_empty : qpRrPropOk qpRrPropEmpty :=
  ⟨by simp [qpRrPropUfValid, qpRrPropEmpty]; exact .nil, by simp [qpRrPropEmpty]⟩

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpRrUfValid (c : QpRrC) : Prop :=
  ufWire qpRrSchema c.uf ∧ (∀ k, c.f = some k → ufWire qpRrPropSchema k.uf) ∧
    (∀ k, c.m = some k → ufWire qpRrPropSchema k.uf)

/-- **A content marshals** iff every present `Proposal`'s elements are UTF-8. -/
def qpRrMarshals (c : QpRrC) : Prop :=
  (∀ k, c.f = some k → ∀ s ∈ k.ids, utf8Valid s = true) ∧
    (∀ k, c.m = some k → ∀ s ∈ k.ids, utf8Valid s = true)

theorem qpRrRecs_ok (c : QpRrC) (hs : qpRrSize c < 2 ^ 63) :
    ∀ p ∈ qpRrRecs c, Wire.RecOk qpRrSchema p := by
  intro p hp
  rcases c with ⟨t, k, q, b, u⟩
  simp only [qpRrRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpRrSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · cases k with
    | none => simp at hp
    | some k =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, qpRrSchema, Wire.FVal.wt], ?_⟩
      show (qpRrPropEnc k).length < 2 ^ 64
      rw [qpRrPropEnc_length]
      simp only [qpRrSize, Option.map_some, optLenSize] at hs
      omega
  · cases q with
    | none => simp at hp
    | some k =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, qpRrSchema, Wire.FVal.wt], ?_⟩
      show (qpRrPropEnc k).length < 2 ^ 64
      rw [qpRrPropEnc_length]
      simp only [qpRrSize, Option.map_some, optLenSize] at hs
      omega
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpRrSchema, Wire.FVal.wt], by simp [Wire.FVal.Fits]⟩
    · simp at hp

/-- `S`'s record decodes to `S`. -/
theorem qpRr_fold_s (t : w64) :
    List.foldl (fun oc p => oc.bind (qpRrApplyK · p)) (some qpRrEmpty)
      (varF 1 (uint.nat t)) = some ⟨t, none, none, false, []⟩ := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · rw [if_neg (fun h => ht ((uint_nat_eq_zero t).1 h))]
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, qpRrApplyK, qpRrEmpty]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

/-- The flag's record decodes to the flag. -/
theorem qpRr_fold_bool (c : QpRrC) (hb : c.nf = false) (b : Bool) :
    List.foldl (fun oc p => oc.bind (qpRrApplyK · p)) (some c) (boolF 4 b) = some { c with nf := b } := by
  unfold boolF
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
    rcases c with ⟨_, _, _, _, _⟩
    simp only at hb
    subst hb
    rfl
  · simp [qpRrApplyK]

/-- `F`'s record decodes to `F` (its `Proposal` round-tripping). -/
theorem qpRr_fold_f (c : QpRrC) (hf : c.f = none) (o : Option QpRrPropC)
    (hk : ∀ k, o = some k → qpRrPropDecodeC (qpRrPropEnc k) = some k) :
    List.foldl (fun oc p => oc.bind (qpRrApplyK · p)) (some c) (Wire.optF 2 (fun k => .len (qpRrPropEnc k)) o) =
      some { c with f := o } := by
  cases o with
  | none =>
    rcases c with ⟨_, _, _, _, _⟩
    simp only at hf
    subst hf
    rfl
  | some k =>
    have e := hk k rfl
    simp only [qpRrPropDecodeC] at e
    simp [Wire.optF, qpRrApplyK, hf, e]

/-- `M`'s record decodes to `M`. -/
theorem qpRr_fold_m (c : QpRrC) (hm : c.m = none) (o : Option QpRrPropC)
    (hk : ∀ k, o = some k → qpRrPropDecodeC (qpRrPropEnc k) = some k) :
    List.foldl (fun oc p => oc.bind (qpRrApplyK · p)) (some c) (Wire.optF 3 (fun k => .len (qpRrPropEnc k)) o) =
      some { c with m := o } := by
  cases o with
  | none =>
    rcases c with ⟨_, _, _, _, _⟩
    simp only at hm
    subst hm
    rfl
  | some k =>
    have e := hk k rfl
    simp only [qpRrPropDecodeC] at e
    simp [Wire.optF, qpRrApplyK, hm, e]

/-- **`proto.Unmarshal` decodes a `RecorderResponse`'s encoding back to it**, its `Proposal`s' elements UTF-8. -/
theorem qpRrDecodeC_enc (c : QpRrC) (hu : qpRrUfValid c) (hm : qpRrMarshals c) (hs : qpRrSize c < 2 ^ 63) :
    qpRrDecodeC (qpRrEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  obtain ⟨hm1, hm2⟩ := hm
  rw [qpRrDecodeC, qpRrDecodeInto, qpRrEnc, Wire.decode_encode (qpRrRecs_ok c hs) hu0]
  rcases c with ⟨t, k, q, b, u⟩
  simp only [Option.bind_some]
  have hsz := hs
  simp only [qpRrSize] at hsz
  unfold qpRrFold
  rw [qpRrRecs, List.foldl_append, List.foldl_append, List.foldl_append, qpRr_fold_s]
  have hk1 : ∀ x, k = some x → qpRrPropDecodeC (qpRrPropEnc x) = some x := by
    intro x hx; subst hx
    exact qpRrPropDecodeC_enc x (hu1 x rfl) (hm1 x rfl) (by simp [optLenSize] at hsz; omega)
  have hk2 : ∀ x, q = some x → qpRrPropDecodeC (qpRrPropEnc x) = some x := by
    intro x hx; subst hx
    exact qpRrPropDecodeC_enc x (hu2 x rfl) (hm2 x rfl) (by simp [optLenSize] at hsz; omega)
  rw [qpRr_fold_f _ rfl k hk1, qpRr_fold_m _ rfl q hk2, qpRr_fold_bool _ rfl]
  simp [qpRrEmpty]

theorem qpRrStep_drop {c c' : QpRrC} {num wt : Nat} {bs r : List w8}
    (h : qpRrStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpRrStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpRrApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpRr (num wt : Nat) :
    Wire.known qpRrSchema num wt = true ↔ ((num = 1 ∨ num = 4) ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2) := by
  simp only [Wire.known, qpRrSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpRrStep_var1 (c : QpRrC) (bs : List w8) :
    qpRrStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with s := BitVec.ofNat 64 p.1 }, p.2) := by
  unfold qpRrStep
  have : Wire.known qpRrSchema 1 0 = true := (known_qpRr 1 0).2 (Or.inl ⟨Or.inl rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpRrStep_var4 (c : QpRrC) (bs : List w8) :
    qpRrStep c 4 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with nf := decide (p.1 ≠ 0) }, p.2) := by
  unfold qpRrStep
  have : Wire.known qpRrSchema 4 0 = true := (known_qpRr 4 0).2 (Or.inl ⟨Or.inr rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpRrStep_len (c : QpRrC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    qpRrStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpRrApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpRrStep
  have : Wire.known qpRrSchema num 2 = true := (known_qpRr num 2).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpRrStep_unknown (c : QpRrC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 4) ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2))) :
    qpRrStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpRrStep
  have : Wire.known qpRrSchema num wt = false := by
    cases hk : Wire.known qpRrSchema num wt
    · rfl
    · exact absurd ((known_qpRr num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- A `Proposal` field decoded from `m` bytes: its cost grows by at most its occurrence's bytes. -/
theorem qpRr_propStep_size (o : Option QpRrPropC) (k' : QpRrPropC) (m : Nat)
    (h1 : qpRrPropSize k' ≤ qpRrPropSize (o.getD qpRrPropEmpty) + m) :
    optLenSize (some (qpRrPropSize k')) ≤ optLenSize (o.map qpRrPropSize) + varintSize m + m + 1 := by
  have hE : qpRrPropSize qpRrPropEmpty = 0 := by simp [qpRrPropSize, qpRrPropEmpty, varSize, bytesRepSize]
  have h1' : qpRrPropSize k' ≤ (o.map qpRrPropSize).getD 0 + m := by
    cases o with
    | none => simp only [Option.getD_none, hE] at h1; simp only [Option.map_none, Option.getD_none]; omega
    | some k0 => simp only [Option.getD_some] at h1; simp only [Option.map_some, Option.getD_some]; omega
  exact optLenSize_le _ _ m h1'

/-- `S` decoded from a varint: its re-encoding is no longer than the varint's record. -/
theorem qpRr_varSize_ofNat (x : Nat) : varSize (BitVec.ofNat 64 x) ≤ 1 + varintSize x := by
  unfold varSize
  split
  · omega
  · have : uint.nat (BitVec.ofNat 64 x) ≤ x := by simp [uint.nat]; omega
    have := varintSize_mono _ _ this
    omega

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem qpRrStep_size {c c1 : QpRrC} {num wt : Nat} {r r1 : List w8}
    (h : qpRrStep c num wt r = some (c1, r1)) :
    qpRrSize c1 + r1.length ≤ qpRrSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 4) ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rcases hn with rfl | rfl
      · rw [qpRrStep_var1 c] at h
        cases hv : Wire.readVarint r with
        | none => simp [hv] at h
        | some p =>
          obtain ⟨x, r'⟩ := p
          simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hs, hx⟩ := readVarint_size hv
          have hpx := varintSize_pos1 x
          have := qpRr_varSize_ofNat x
          simp only [qpRrSize]
          omega
      · rw [qpRrStep_var4 c] at h
        cases hv : Wire.readVarint r with
        | none => simp [hv] at h
        | some p =>
          obtain ⟨x, r'⟩ := p
          simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hs, hx⟩ := readVarint_size hv
          have hpx := varintSize_pos1 x
          have := qpRrBoolSize_le (decide (x ≠ 0))
          simp only [qpRrSize]
          omega
    · rw [qpRrStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [qpRrApplyK] at h
          cases hd : qpRrPropDecodeInto (c.f.getD qpRrPropEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpRrPropDecodeInto_size' hd
            rw [hbl] at h1
            have h2 := qpRr_propStep_size _ _ m h1
            simp only [qpRrSize, Option.map_some, List.length_drop]
            omega
        · simp only [qpRrApplyK] at h
          cases hd : qpRrPropDecodeInto (c.m.getD qpRrPropEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpRrPropDecodeInto_size' hd
            rw [hbl] at h1
            have h2 := qpRr_propStep_size _ _ m h1
            simp only [qpRrSize, Option.map_some, List.length_drop]
            omega
  · rw [qpRrStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpRrSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `RecorderResponse`**: its size grows by at most the input's length. -/
theorem qpRrDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpRrC), bs.length ≤ n →
    qpRrDecodeInto c bs = some c' → qpRrSize c' ≤ qpRrSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpRrDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpRrDecodeInto_nil] at h
      cases h; simp
    rw [qpRrDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpRrStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpRrStep_size hst
        have hsuf := (qpRrStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem qpRrSize_empty : qpRrSize qpRrEmpty = 0 := by
  simp [qpRrSize, qpRrEmpty, varSize, optLenSize, qpRrBoolSize]

/-- **`proto.Unmarshal`'s `RecorderResponse` is no bigger than its bytes.** -/
theorem qpRrDecodeC_size {bs : List w8} {c : QpRrC} (h : qpRrDecodeC bs = some c) :
    qpRrSize c ≤ bs.length := by
  have := qpRrDecodeInto_size bs.length bs qpRrEmpty c (Nat.le_refl _) h
  rw [qpRrSize_empty] at this
  omega

/-- The `Proposal`s as the decoder leaves them. -/
def qpRrSubValid (c : QpRrC) : Prop :=
  (∀ k, c.f = some k → qpRrPropOk k) ∧ (∀ k, c.m = some k → qpRrPropOk k)

theorem qpRrApplyK_valid {c c1 : QpRrC} {p : Nat × Wire.FVal} (hc : qpRrSubValid c)
    (h : qpRrApplyK c p = some c1) : qpRrSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold qpRrApplyK at h
  split at h
  · cases h; exact ⟨hu1, hu2⟩
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨?_, hu2⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine qpRrPropDecodeInto_ok ?_ hd
    cases hh : c.f with
    | none => exact qpRrPropOk_empty
    | some k0 => exact hu1 k0 hh
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, ?_⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine qpRrPropDecodeInto_ok ?_ hd
    cases hh : c.m with
    | none => exact qpRrPropOk_empty
    | some k0 => exact hu2 k0 hh
  · cases h; exact ⟨hu1, hu2⟩
  · cases h; exact ⟨hu1, hu2⟩

theorem qpRrFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpRrC), qpRrSubValid c →
    qpRrFold (some c) ks = some c' → qpRrSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpRrFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpRrFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpRrApplyK c p with
    | none =>
      rw [h1] at h
      have := qpRrFold_none ks
      simp only [qpRrFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpRrApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
`Proposal`s' elements are UTF-8. -/
theorem qpRrDecodeC_valid {bs : List w8} {c : QpRrC} (h : qpRrDecodeC bs = some c) :
    qpRrUfValid c ∧ qpRrMarshals c := by
  unfold qpRrDecodeC qpRrDecodeInto at h
  cases hd : Wire.decode qpRrSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpRrFold (some qpRrEmpty) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpRrFold_valid p.1 qpRrEmpty c1 ⟨by simp [qpRrEmpty], by simp [qpRrEmpty]⟩ hf
      refine ⟨⟨?_, fun k hk => (hv.1 k hk).1, fun k hk => (hv.2 k hk).1⟩,
        fun k hk => (hv.1 k hk).2, fun k hk => (hv.2 k hk).2⟩
      simpa [qpRrEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-zero `S` copied, a present `Proposal` of `src` merged
into `c`'s (allocated empty if nil), a set flag copied, `src`'s unknown fields appended. -/
def qpRrMergeC (c src : QpRrC) : QpRrC :=
  ⟨if src.s = 0 then c.s else src.s,
   match src.f with
    | none => c.f | some sk => some (qpRrPropMergeC (c.f.getD qpRrPropEmpty) sk),
   match src.m with
    | none => c.m | some sk => some (qpRrPropMergeC (c.m.getD qpRrPropEmpty) sk),
   if src.nf then src.nf else c.nf,
   c.uf ++ src.uf⟩

theorem qpRrMergeC_empty (src : QpRrC) : qpRrMergeC qpRrEmpty src = src := by
  rcases src with ⟨t, _ | k, _ | k', b, u⟩ <;> cases b <;>
    simp only [qpRrMergeC, qpRrEmpty, qpRrPropMergeC_empty, qpIte0, List.nil_append,
      Option.getD_none, Bool.false_eq_true, ↓reduceIte]

end QpxPb
end EtcdGrove
end Perennial
