/-
**The wire format of a `raxos.replica.src.ProposerMessage_DecidedSlot`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx;
`PbDecideRequestWire.lean`'s repeated string between two `int64`s, as `PbLeaseTimeToLiveResponseWire.lean`'s):
`index`, `ids`, `proposer`.

`replica/src/consensus.proto` (proto3), `ProposerMessage`'s nested
`message DecidedSlot { int64 index = 1; repeated string ids = 2; int64 proposer = 3; }`.

An `int64` is written iff non-zero (its tag and varint); the repeated string element by element, each
UTF-8-checked on both sides (`PbDecideRequestWire.lean`). So a content marshals iff every element is valid
UTF-8, and the round trip `qpPmSlotDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestWire
public import QuePaxa.Proof.raxos.replica.src.PbConsensusSchema
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

open models_lab.pbcodec (utf8Valid)

/-- **A `ProposerMessage_DecidedSlot`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure QpPmSlotC where
  index : w64
  ids : List (List w8)
  proposer : w64
  uf : List w8

/-- **protobuf's size of a `ProposerMessage_DecidedSlot`.** -/
def qpPmSlotSize (c : QpPmSlotC) : Nat :=
  varSize c.index + bytesRepSize c.ids + varSize c.proposer + c.uf.length

def qpPmSlotRecs (c : QpPmSlotC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.index) ++ bytesRepF 2 c.ids ++ varF 3 (uint.nat c.proposer)

/-- **The bytes protobuf-go writes for a `ProposerMessage_DecidedSlot` holding `c`** (its elements valid UTF-8). -/
def qpPmSlotEnc (c : QpPmSlotC) : List w8 := Wire.encode (qpPmSlotRecs c) c.uf

theorem qpPmSlotEnc_length (c : QpPmSlotC) : (qpPmSlotEnc c).length = qpPmSlotSize c := by
  unfold qpPmSlotEnc qpPmSlotRecs qpPmSlotSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 2 (by decide)]
  rw [varF_length_w64 1 (by decide), varF_length_w64 3 (by decide)]

/-- **`qpPmSlotEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpPmSlotEnc_unfold (c : QpPmSlotC) :
    qpPmSlotEnc c =
      (if c.index = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.index)) ++
      c.ids.flatMap (bytesRec 2) ++
      (if c.proposer = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.proposer)) ++ c.uf := by
  unfold qpPmSlotEnc qpPmSlotRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, encFields_varF_w64, encFields_bytesRepF,
    encFields_varF_w64]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: a scalar overwritten, an element
appended if valid UTF-8), or `none` where it is not UTF-8. -/
def qpPmSlotApplyK (c : QpPmSlotC) (p : Nat × Wire.FVal) : Option QpPmSlotC :=
  match p with
  | (1, .varint n) => some { c with index := BitVec.ofNat 64 n }
  | (2, .len bs) => if utf8Valid bs then some { c with ids := c.ids ++ [bs] } else none
  | (3, .varint n) => some { c with proposer := BitVec.ofNat 64 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpPmSlotFold (oc : Option QpPmSlotC) (ks : List (Nat × Wire.FVal)) : Option QpPmSlotC :=
  ks.foldl (fun oc p => oc.bind (qpPmSlotApplyK · p)) oc

/-- **`bs` decoded into a `ProposerMessage_DecidedSlot` holding `c`** (merging), or `none` where it errs. -/
def qpPmSlotDecodeInto (c : QpPmSlotC) (bs : List w8) : Option QpPmSlotC :=
  (Wire.decode qpPmSlotSchema bs).bind fun p =>
    (qpPmSlotFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpPmSlotEmpty : QpPmSlotC := ⟨0, [], 0, []⟩

/-- **`proto.Unmarshal` into a `ProposerMessage_DecidedSlot`.** -/
def qpPmSlotDecodeC (bs : List w8) : Option QpPmSlotC := qpPmSlotDecodeInto qpPmSlotEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpPmSlotStep (c : QpPmSlotC) (num wt : Nat) (bs : List w8) : Option (QpPmSlotC × List w8) :=
  if Wire.known qpPmSlotSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpPmSlotApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpPmSlotFold_none (ks : List (Nat × Wire.FVal)) : qpPmSlotFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpPmSlotFold] using ih

theorem qpPmSlotApplyK_uf {c c' : QpPmSlotC} {p : Nat × Wire.FVal}
    (h : qpPmSlotApplyK c p = some c') : c'.uf = c.uf := by
  unfold qpPmSlotApplyK at h
  split at h <;> (try split at h) <;> (first | (cases h; rfl) | cases h)

theorem qpPmSlotApplyK_setuf (c : QpPmSlotC) (u : List w8) (p : Nat × Wire.FVal) :
    qpPmSlotApplyK { c with uf := u } p =
      (qpPmSlotApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpPmSlotApplyK
  split <;> (try split) <;> rfl

theorem qpPmSlotFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpPmSlotC) (u : List w8),
    qpPmSlotFold (some { c with uf := u }) ks =
      (qpPmSlotFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpPmSlotFold, List.foldl_cons, Option.bind_some]
    rw [qpPmSlotApplyK_setuf]
    cases h : qpPmSlotApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpPmSlotApplyK · p)) none ks = none :=
        qpPmSlotFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpPmSlotFold] at this
      exact this

theorem qpPmSlotDecodeInto_nil (c : QpPmSlotC) : qpPmSlotDecodeInto c [] = some c := by
  simp [qpPmSlotDecodeInto, Wire.decode_nil, qpPmSlotFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpPmSlotDecodeInto_step (c : QpPmSlotC) (bs : List w8) (hne : bs ≠ []) :
    qpPmSlotDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpPmSlotStep c num wt r with
          | none => none
          | some (c', r') => qpPmSlotDecodeInto c' r' := by
  unfold qpPmSlotDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpPmSlotStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpPmSlotApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpPmSlotSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmSlotFold, List.foldl_cons, ha]
            have := qpPmSlotFold_none p.1
            simp only [qpPmSlotFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpPmSlotSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmSlotFold, List.foldl_cons, ha]
            have hu := qpPmSlotApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpPmSlotApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpPmSlotSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpPmSlotFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpPmSlotFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpPmSlotUfValid (c : QpPmSlotC) : Prop :=
  ufWire qpPmSlotSchema c.uf

theorem qpPmSlotRecs_ok (c : QpPmSlotC) (hs : qpPmSlotSize c < 2 ^ 63) :
    ∀ p ∈ qpPmSlotRecs c, Wire.RecOk qpPmSlotSchema p := by
  intro p hp
  rcases c with ⟨x, ks, z, u⟩
  simp only [qpPmSlotRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmSlotSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpPmSlotSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [qpPmSlotSize] at hs
    unfold bytesRecSize at this
    omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmSlotSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem qpPmSlotFold_append (oc : Option QpPmSlotC) (a b : List (Nat × Wire.FVal)) :
    qpPmSlotFold oc (a ++ b) = qpPmSlotFold (qpPmSlotFold oc a) b := by
  simp [qpPmSlotFold, List.foldl_append]

/-- The elements' records, each valid UTF-8, appended in order. -/
theorem qpPmSlotFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : QpPmSlotC, qpPmSlotFold (some c) (bytesRepF 2 ks) = some { c with ids := c.ids ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpPmSlotFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with ids := c.ids ++ [k] }
    simp only [qpPmSlotFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpPmSlotApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `ProposerMessage_DecidedSlot`'s encoding back to it**, its elements valid UTF-8. -/
theorem qpPmSlotDecodeC_enc (c : QpPmSlotC) (hu : qpPmSlotUfValid c)
    (he : ∀ s ∈ c.ids, utf8Valid s = true) (hs : qpPmSlotSize c < 2 ^ 63) :
    qpPmSlotDecodeC (qpPmSlotEnc c) = some c := by
  have hu0 := hu
  rw [qpPmSlotDecodeC, qpPmSlotDecodeInto, qpPmSlotEnc,
    Wire.decode_encode (qpPmSlotRecs_ok c hs) hu0]
  rcases c with ⟨x, ks, z, u⟩
  simp only at he
  simp only [Option.bind_some, qpPmSlotRecs, qpPmSlotFold_append]
  have e1 : ∀ c0 : QpPmSlotC, qpPmSlotFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with index := if x = 0 then c0.index else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [qpPmSlotFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, qpPmSlotFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmSlotApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : QpPmSlotC, qpPmSlotFold (some c0) (varF 3 (uint.nat z)) =
      some { c0 with proposer := if z = 0 then c0.proposer else z } := by
    intro c0
    unfold varF
    by_cases hz : z = 0
    · subst hz; simp [qpPmSlotFold]
    · have : ¬ uint.nat z = 0 := fun e => hz ((uint_nat_eq_zero z).1 e)
      simp only [this, hz, ite_false, qpPmSlotFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmSlotApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, qpPmSlotFold_bytesRep ks he, e3]
  simp only [Option.map_some, qpPmSlotEmpty, List.nil_append, qpIte0]

theorem qpPmSlotStep_drop {c c' : QpPmSlotC} {num wt : Nat} {bs r : List w8}
    (h : qpPmSlotStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpPmSlotStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpPmSlotApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpPmSlot (num wt : Nat) :
    Wire.known qpPmSlotSchema num wt = true ↔ (num = 2 ∧ wt = 2) ∨ ((num = 1 ∨ num = 3) ∧ wt = 0) := by
  simp only [Wire.known, qpPmSlotSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpPmSlotStep_len (c : QpPmSlotC) (num : Nat) (hn : num = 2) (bs : List w8) :
    qpPmSlotStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpPmSlotApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpPmSlotStep
  have : Wire.known qpPmSlotSchema num 2 = true := (known_qpPmSlot num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpPmSlotStep_var (c : QpPmSlotC) (num : Nat) (hn : num = 1 ∨ num = 3) (bs : List w8) :
    qpPmSlotStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (qpPmSlotApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold qpPmSlotStep
  have : Wire.known qpPmSlotSchema num 0 = true := (known_qpPmSlot num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpPmSlotStep_unknown (c : QpPmSlotC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 2 ∧ wt = 2) ∨ ((num = 1 ∨ num = 3) ∧ wt = 0))) :
    qpPmSlotStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpPmSlotStep
  have : Wire.known qpPmSlotSchema num wt = false := by
    cases hk : Wire.known qpPmSlotSchema num wt
    · rfl
    · exact absurd ((known_qpPmSlot num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpPmSlotStep_size {c c1 : QpPmSlotC} {num wt : Nat} {r r1 : List w8}
    (h : qpPmSlotStep c num wt r = some (c1, r1)) :
    qpPmSlotSize c1 + r1.length ≤ qpPmSlotSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 2 ∧ wt = 2) ∨ ((num = 1 ∨ num = 3) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [qpPmSlotStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [qpPmSlotApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [qpPmSlotSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
          omega
        · simp at h
    · rw [qpPmSlotStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl <;>
          simp only [qpPmSlotApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [qpPmSlotSize] <;> (repeat' split) <;> omega
  · rw [qpPmSlotStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpPmSlotSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpPmSlotDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpPmSlotC), bs.length ≤ n →
    qpPmSlotDecodeInto c bs = some c' → qpPmSlotSize c' ≤ qpPmSlotSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpPmSlotDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpPmSlotDecodeInto_nil] at h
      cases h; simp
    rw [qpPmSlotDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpPmSlotStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpPmSlotStep_size hst
        have hsuf := (qpPmSlotStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `ProposerMessage_DecidedSlot` is no bigger than its bytes.** -/
theorem qpPmSlotDecodeC_size {bs : List w8} {c : QpPmSlotC} (h : qpPmSlotDecodeC bs = some c) :
    qpPmSlotSize c ≤ bs.length := by
  have := qpPmSlotDecodeInto_size bs.length bs qpPmSlotEmpty c (Nat.le_refl _) h
  simpa [qpPmSlotSize, qpPmSlotEmpty, varSize, bytesRepSize] using this

/-- Every element is UTF-8. -/
def qpPmSlotSubValid (c : QpPmSlotC) : Prop := ∀ s ∈ c.ids, utf8Valid s = true

theorem qpPmSlotApplyK_valid {c c1 : QpPmSlotC} {p : Nat × Wire.FVal}
    (hc : qpPmSlotSubValid c) (h : qpPmSlotApplyK c p = some c1) : qpPmSlotSubValid c1 := by
  unfold qpPmSlotApplyK at h
  split at h
  · cases h; exact hc
  · split at h
    · cases h
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hc s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact hc
  · cases h; exact hc

theorem qpPmSlotFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpPmSlotC),
    qpPmSlotSubValid c → qpPmSlotFold (some c) ks = some c' → qpPmSlotSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpPmSlotFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpPmSlotFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpPmSlotApplyK c p with
    | none =>
      rw [h1] at h
      have := qpPmSlotFold_none ks
      simp only [qpPmSlotFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpPmSlotApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its elements are UTF-8. -/
theorem qpPmSlotDecodeC_valid {bs : List w8} {c : QpPmSlotC} (h : qpPmSlotDecodeC bs = some c) :
    qpPmSlotUfValid c ∧ ∀ s ∈ c.ids, utf8Valid s = true := by
  unfold qpPmSlotDecodeC qpPmSlotDecodeInto at h
  cases hd : Wire.decode qpPmSlotSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpPmSlotFold (some qpPmSlotEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpPmSlotFold_valid p.1 qpPmSlotEmpty c'
        (by intro s hs; simp [qpPmSlotEmpty] at hs) hf
      refine ⟨?_, hv⟩
      simpa [qpPmSlotEmpty, qpPmSlotUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-zero scalar of `src`
overwrites `c`'s, `src`'s elements appended, `src`'s unknown fields appended. -/
def qpPmSlotMergeC (c src : QpPmSlotC) : QpPmSlotC :=
  ⟨if src.index = 0 then c.index else src.index, c.ids ++ src.ids,
   if src.proposer = 0 then c.proposer else src.proposer, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `ProposerMessage_DecidedSlot{}`) holds exactly `src`. -/
theorem qpPmSlotMergeC_empty (src : QpPmSlotC) : qpPmSlotMergeC qpPmSlotEmpty src = src := by
  rcases src with ⟨x, ks, z, u⟩
  simp only [qpPmSlotMergeC, qpPmSlotEmpty, List.nil_append, qpIte0]

end QpxPb
end EtcdGrove
end Perennial
