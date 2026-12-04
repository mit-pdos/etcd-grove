/-
**The wire format of a `raxos.replica.src.RecorderResponse_Proposal`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2;
`PbDecisions_DecidedSlotWire.lean` with three `int64`s before the repeated string): `priority`, `proposer_id`,
`thread_id`, `ids`.

`replica/src/consensus.proto` (proto3), `RecorderResponse`'s nested
`message Proposal { int64 priority = 1; int64 proposer_id = 2; int64 thread_id = 3; repeated string ids = 4; }`.

An `int64` is written iff non-zero (its tag and varint); the repeated string element by element, each
UTF-8-checked on both sides (`PbDecideRequestWire.lean`). So a content marshals iff every element is valid
UTF-8, and the round trip `qpRrPropDecodeC_enc` takes it.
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

/-- **A `RecorderResponse_Proposal`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure QpRrPropC where
  priority : w64
  proposerId : w64
  threadId : w64
  ids : List (List w8)
  uf : List w8

/-- **protobuf's size of a `RecorderResponse_Proposal`.** -/
def qpRrPropSize (c : QpRrPropC) : Nat :=
  varSize c.priority + varSize c.proposerId + varSize c.threadId + bytesRepSize c.ids + c.uf.length

def qpRrPropRecs (c : QpRrPropC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.priority) ++ varF 2 (uint.nat c.proposerId) ++ varF 3 (uint.nat c.threadId) ++
    bytesRepF 4 c.ids

/-- **The bytes protobuf-go writes for a `RecorderResponse_Proposal` holding `c`** (its elements valid UTF-8). -/
def qpRrPropEnc (c : QpRrPropC) : List w8 := Wire.encode (qpRrPropRecs c) c.uf

theorem qpRrPropEnc_length (c : QpRrPropC) : (qpRrPropEnc c).length = qpRrPropSize c := by
  unfold qpRrPropEnc qpRrPropRecs qpRrPropSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 4 (by decide)]
  rw [varF_length_w64 1 (by decide), varF_length_w64 2 (by decide), varF_length_w64 3 (by decide)]

/-- **`qpRrPropEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpRrPropEnc_unfold (c : QpRrPropC) :
    qpRrPropEnc c =
      (if c.priority = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.priority)) ++
      (if c.proposerId = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.proposerId)) ++
      (if c.threadId = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.threadId)) ++
      c.ids.flatMap (bytesRec 4) ++ c.uf := by
  unfold qpRrPropEnc qpRrPropRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, encFields_varF_w64,
    encFields_varF_w64, encFields_varF_w64, encFields_bytesRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: a scalar overwritten, an element
appended if valid UTF-8), or `none` where it is not UTF-8. -/
def qpRrPropApplyK (c : QpRrPropC) (p : Nat × Wire.FVal) : Option QpRrPropC :=
  match p with
  | (1, .varint n) => some { c with priority := BitVec.ofNat 64 n }
  | (2, .varint n) => some { c with proposerId := BitVec.ofNat 64 n }
  | (3, .varint n) => some { c with threadId := BitVec.ofNat 64 n }
  | (4, .len bs) => if utf8Valid bs then some { c with ids := c.ids ++ [bs] } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpRrPropFold (oc : Option QpRrPropC) (ks : List (Nat × Wire.FVal)) : Option QpRrPropC :=
  ks.foldl (fun oc p => oc.bind (qpRrPropApplyK · p)) oc

/-- **`bs` decoded into a `RecorderResponse_Proposal` holding `c`** (merging), or `none` where it errs. -/
def qpRrPropDecodeInto (c : QpRrPropC) (bs : List w8) : Option QpRrPropC :=
  (Wire.decode qpRrPropSchema bs).bind fun p =>
    (qpRrPropFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpRrPropEmpty : QpRrPropC := ⟨0, 0, 0, [], []⟩

/-- **`proto.Unmarshal` into a `RecorderResponse_Proposal`.** -/
def qpRrPropDecodeC (bs : List w8) : Option QpRrPropC := qpRrPropDecodeInto qpRrPropEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpRrPropStep (c : QpRrPropC) (num wt : Nat) (bs : List w8) : Option (QpRrPropC × List w8) :=
  if Wire.known qpRrPropSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpRrPropApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpRrPropFold_none (ks : List (Nat × Wire.FVal)) : qpRrPropFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpRrPropFold] using ih

theorem qpRrPropApplyK_uf {c c' : QpRrPropC} {p : Nat × Wire.FVal}
    (h : qpRrPropApplyK c p = some c') : c'.uf = c.uf := by
  unfold qpRrPropApplyK at h
  split at h <;> (try split at h) <;> (first | (cases h; rfl) | cases h)

theorem qpRrPropApplyK_setuf (c : QpRrPropC) (u : List w8) (p : Nat × Wire.FVal) :
    qpRrPropApplyK { c with uf := u } p =
      (qpRrPropApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpRrPropApplyK
  split <;> (try split) <;> rfl

theorem qpRrPropFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpRrPropC) (u : List w8),
    qpRrPropFold (some { c with uf := u }) ks =
      (qpRrPropFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpRrPropFold, List.foldl_cons, Option.bind_some]
    rw [qpRrPropApplyK_setuf]
    cases h : qpRrPropApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpRrPropApplyK · p)) none ks = none :=
        qpRrPropFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpRrPropFold] at this
      exact this

theorem qpRrPropDecodeInto_nil (c : QpRrPropC) : qpRrPropDecodeInto c [] = some c := by
  simp [qpRrPropDecodeInto, Wire.decode_nil, qpRrPropFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpRrPropDecodeInto_step (c : QpRrPropC) (bs : List w8) (hne : bs ≠ []) :
    qpRrPropDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpRrPropStep c num wt r with
          | none => none
          | some (c', r') => qpRrPropDecodeInto c' r' := by
  unfold qpRrPropDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpRrPropStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpRrPropApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpRrPropSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpRrPropFold, List.foldl_cons, ha]
            have := qpRrPropFold_none p.1
            simp only [qpRrPropFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpRrPropSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpRrPropFold, List.foldl_cons, ha]
            have hu := qpRrPropApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpRrPropApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpRrPropSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpRrPropFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpRrPropFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpRrPropUfValid (c : QpRrPropC) : Prop :=
  ufWire qpRrPropSchema c.uf

theorem qpRrPropRecs_ok (c : QpRrPropC) (hs : qpRrPropSize c < 2 ^ 63) :
    ∀ p ∈ qpRrPropRecs c, Wire.RecOk qpRrPropSchema p := by
  intro p hp
  rcases c with ⟨x, y, z, ks, u⟩
  simp only [qpRrPropRecs, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpRrPropSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpRrPropSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpRrPropSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpRrPropSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [qpRrPropSize] at hs
    unfold bytesRecSize at this
    omega

theorem qpRrPropFold_append (oc : Option QpRrPropC) (a b : List (Nat × Wire.FVal)) :
    qpRrPropFold oc (a ++ b) = qpRrPropFold (qpRrPropFold oc a) b := by
  simp [qpRrPropFold, List.foldl_append]

/-- The elements' records, each valid UTF-8, appended in order. -/
theorem qpRrPropFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : QpRrPropC, qpRrPropFold (some c) (bytesRepF 4 ks) = some { c with ids := c.ids ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpRrPropFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with ids := c.ids ++ [k] }
    simp only [qpRrPropFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpRrPropApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `RecorderResponse_Proposal`'s encoding back to it**, its elements valid UTF-8. -/
theorem qpRrPropDecodeC_enc (c : QpRrPropC) (hu : qpRrPropUfValid c)
    (he : ∀ s ∈ c.ids, utf8Valid s = true) (hs : qpRrPropSize c < 2 ^ 63) :
    qpRrPropDecodeC (qpRrPropEnc c) = some c := by
  have hu0 := hu
  rw [qpRrPropDecodeC, qpRrPropDecodeInto, qpRrPropEnc,
    Wire.decode_encode (qpRrPropRecs_ok c hs) hu0]
  rcases c with ⟨x, y, z, ks, u⟩
  simp only at he
  simp only [Option.bind_some, qpRrPropRecs, qpRrPropFold_append]
  have e1 : ∀ c0 : QpRrPropC, qpRrPropFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with priority := if x = 0 then c0.priority else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [qpRrPropFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, qpRrPropFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpRrPropApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e2 : ∀ c0 : QpRrPropC, qpRrPropFold (some c0) (varF 2 (uint.nat y)) =
      some { c0 with proposerId := if y = 0 then c0.proposerId else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [qpRrPropFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, qpRrPropFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpRrPropApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : QpRrPropC, qpRrPropFold (some c0) (varF 3 (uint.nat z)) =
      some { c0 with threadId := if z = 0 then c0.threadId else z } := by
    intro c0
    unfold varF
    by_cases hz : z = 0
    · subst hz; simp [qpRrPropFold]
    · have : ¬ uint.nat z = 0 := fun e => hz ((uint_nat_eq_zero z).1 e)
      simp only [this, hz, ite_false, qpRrPropFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpRrPropApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2, e3, qpRrPropFold_bytesRep ks he]
  simp only [Option.map_some, qpRrPropEmpty, List.nil_append, qpIte0]

theorem qpRrPropStep_drop {c c' : QpRrPropC} {num wt : Nat} {bs r : List w8}
    (h : qpRrPropStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpRrPropStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpRrPropApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpRrProp (num wt : Nat) :
    Wire.known qpRrPropSchema num wt = true ↔ (num = 4 ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 0) := by
  simp only [Wire.known, qpRrPropSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpRrPropStep_len (c : QpRrPropC) (num : Nat) (hn : num = 4) (bs : List w8) :
    qpRrPropStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpRrPropApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpRrPropStep
  have : Wire.known qpRrPropSchema num 2 = true := (known_qpRrProp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpRrPropStep_var (c : QpRrPropC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    qpRrPropStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (qpRrPropApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold qpRrPropStep
  have : Wire.known qpRrPropSchema num 0 = true := (known_qpRrProp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpRrPropStep_unknown (c : QpRrPropC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 4 ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 0))) :
    qpRrPropStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpRrPropStep
  have : Wire.known qpRrPropSchema num wt = false := by
    cases hk : Wire.known qpRrPropSchema num wt
    · rfl
    · exact absurd ((known_qpRrProp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpRrPropStep_size {c c1 : QpRrPropC} {num wt : Nat} {r r1 : List w8}
    (h : qpRrPropStep c num wt r = some (c1, r1)) :
    qpRrPropSize c1 + r1.length ≤ qpRrPropSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 4 ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [qpRrPropStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [qpRrPropApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [qpRrPropSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
          omega
        · simp at h
    · rw [qpRrPropStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl <;>
          simp only [qpRrPropApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [qpRrPropSize] <;> (repeat' split) <;> omega
  · rw [qpRrPropStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpRrPropSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpRrPropDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpRrPropC), bs.length ≤ n →
    qpRrPropDecodeInto c bs = some c' → qpRrPropSize c' ≤ qpRrPropSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpRrPropDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpRrPropDecodeInto_nil] at h
      cases h; simp
    rw [qpRrPropDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpRrPropStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpRrPropStep_size hst
        have hsuf := (qpRrPropStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `RecorderResponse_Proposal` is no bigger than its bytes.** -/
theorem qpRrPropDecodeC_size {bs : List w8} {c : QpRrPropC} (h : qpRrPropDecodeC bs = some c) :
    qpRrPropSize c ≤ bs.length := by
  have := qpRrPropDecodeInto_size bs.length bs qpRrPropEmpty c (Nat.le_refl _) h
  simpa [qpRrPropSize, qpRrPropEmpty, varSize, bytesRepSize] using this

/-- Every element is UTF-8. -/
def qpRrPropSubValid (c : QpRrPropC) : Prop := ∀ s ∈ c.ids, utf8Valid s = true

theorem qpRrPropApplyK_valid {c c1 : QpRrPropC} {p : Nat × Wire.FVal}
    (hc : qpRrPropSubValid c) (h : qpRrPropApplyK c p = some c1) : qpRrPropSubValid c1 := by
  unfold qpRrPropApplyK at h
  split at h
  · cases h; exact hc
  · cases h; exact hc
  · cases h; exact hc
  · split at h
    · cases h
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hc s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact hc

theorem qpRrPropFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpRrPropC),
    qpRrPropSubValid c → qpRrPropFold (some c) ks = some c' → qpRrPropSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpRrPropFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpRrPropFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpRrPropApplyK c p with
    | none =>
      rw [h1] at h
      have := qpRrPropFold_none ks
      simp only [qpRrPropFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpRrPropApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its elements are UTF-8. -/
theorem qpRrPropDecodeC_valid {bs : List w8} {c : QpRrPropC} (h : qpRrPropDecodeC bs = some c) :
    qpRrPropUfValid c ∧ ∀ s ∈ c.ids, utf8Valid s = true := by
  unfold qpRrPropDecodeC qpRrPropDecodeInto at h
  cases hd : Wire.decode qpRrPropSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpRrPropFold (some qpRrPropEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpRrPropFold_valid p.1 qpRrPropEmpty c'
        (by intro s hs; simp [qpRrPropEmpty] at hs) hf
      refine ⟨?_, hv⟩
      simpa [qpRrPropEmpty, qpRrPropUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-zero scalar of `src`
overwrites `c`'s, `src`'s elements appended, `src`'s unknown fields appended. -/
def qpRrPropMergeC (c src : QpRrPropC) : QpRrPropC :=
  ⟨if src.priority = 0 then c.priority else src.priority,
   if src.proposerId = 0 then c.proposerId else src.proposerId,
   if src.threadId = 0 then c.threadId else src.threadId, c.ids ++ src.ids, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `RecorderResponse_Proposal{}`) holds exactly `src`. -/
theorem qpRrPropMergeC_empty (src : QpRrPropC) : qpRrPropMergeC qpRrPropEmpty src = src := by
  rcases src with ⟨x, y, z, ks, u⟩
  simp only [qpRrPropMergeC, qpRrPropEmpty, List.nil_append, qpIte0]

end QpxPb
end EtcdGrove
end Perennial
