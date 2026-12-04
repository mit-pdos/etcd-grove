/-
**The wire format of a `raxos.replica.src.ProposerMessage`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx5;
`PbRecorderResponseWire.lean`'s optional message field (one, `P`, a `ProposerMessage_Proposal`), with three `int64`s
around it, and `PbDecisionsWire.lean`'s repeated message field (`decidedSlots`, its elements
`ProposerMessage_DecidedSlot`s) after them).

`replica/src/consensus.proto` (proto3):
`message ProposerMessage { int64 sender = 1; int64 index = 2; Proposal P = 3; int64 S = 4;
repeated DecidedSlot decidedSlots = 5; }`.

An `int64` is written iff non-zero (its tag and varint); the message field iff its pointer is non-nil, every
occurrence decoding into the same sub-message (allocated at the first), as `RecorderResponse`'s; the repeated message
element by element, each as its own record, the decoder appending one new element per record (decoded from the
record's bytes alone), as `Decisions`'. A `Proposal`'s strings and a `DecidedSlot`'s are UTF-8-checked on both sides,
so a content marshals iff its `Proposal` (if present) marshals and every `DecidedSlot`'s strings are UTF-8
(`qpPmMarshals`), and the round trip `qpPmDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ProposalWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlotWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

open models_lab.pbcodec (utf8Valid)

/-- **A `ProposerMessage`'s wire content**: `sender`, `index`, the `Proposal`'s presence and content, `S`, the
`DecidedSlot`s' contents in order, and the unknown fields' bytes. -/
structure QpPmC where
  sender : w64
  index : w64
  p : Option QpPmPropC
  s : w64
  slots : List QpPmSlotC
  uf : List w8

/-! ### A repeated `ProposerMessage_DecidedSlot` field (`qpPmSlotRep*`, as `Decisions`' `qpDecSlotRep*`) -/

/-- A repeated `ProposerMessage_DecidedSlot` field numbered `num`: one record per element, in order. -/
def qpPmSlotRepF (num : Nat) (ks : List QpPmSlotC) : List (Nat × Wire.FVal) :=
  ks.map fun k => (num, .len (qpPmSlotEnc k))

/-- One element's record size. -/
def qpPmSlotRecSize (k : QpPmSlotC) : Nat := 1 + varintSize (qpPmSlotSize k) + qpPmSlotSize k

/-- A repeated `ProposerMessage_DecidedSlot` field's size (a small field number: a one-byte tag). -/
def qpPmSlotRepSize (ks : List QpPmSlotC) : Nat := (ks.map qpPmSlotRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def qpPmSlotRec (num : Nat) (k : QpPmSlotC) : List w8 :=
  Wire.tag num 2 ++ (varintEnc (qpPmSlotSize k) ++ qpPmSlotEnc k)

theorem encFields_qpPmSlotRepF (num : Nat) (ks : List QpPmSlotC) :
    Wire.encFields (qpPmSlotRepF num ks) = ks.flatMap (qpPmSlotRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [qpPmSlotRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      qpPmSlotRec, qpPmSlotEnc_length]

theorem qpPmSlotRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : QpPmSlotC) :
    (qpPmSlotRec num k).length = qpPmSlotRecSize k := by
  simp [qpPmSlotRec, qpPmSlotRecSize, Wire.tag_length_small _ _ h, qpPmSlotEnc_length, varintSize]
  omega

theorem flatMap_qpPmSlotRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List QpPmSlotC) :
    (ks.flatMap (qpPmSlotRec num)).length = qpPmSlotRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, qpPmSlotRec_length num h, qpPmSlotRepSize,
      List.map_cons, List.sum_cons]

theorem qpPmSlotRepSize_take_succ (ks : List QpPmSlotC) (j : Nat) (k : QpPmSlotC) (hk : ks[j]? = some k) :
    qpPmSlotRepSize (ks.take (j + 1)) = qpPmSlotRepSize (ks.take j) + qpPmSlotRecSize k := by
  unfold qpPmSlotRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_qpPmSlotRec_take_succ (num : Nat) (ks : List QpPmSlotC) (j : Nat) (k : QpPmSlotC)
    (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (qpPmSlotRec num) = (ks.take j).flatMap (qpPmSlotRec num) ++ qpPmSlotRec num k := by
  rw [List.take_succ, hk]
  simp

theorem qpPmSlotRepSize_append (ks : List QpPmSlotC) (k : QpPmSlotC) :
    qpPmSlotRepSize (ks ++ [k]) = qpPmSlotRepSize ks + qpPmSlotRecSize k := by
  simp [qpPmSlotRepSize]

theorem qpPmSlotRepSize_mem_le (ks : List QpPmSlotC) (k : QpPmSlotC) (hk : k ∈ ks) :
    qpPmSlotRecSize k ≤ qpPmSlotRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [qpPmSlotRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

/-! ### The level -/

/-- **protobuf's size of a `ProposerMessage`.** -/
def qpPmSize (c : QpPmC) : Nat :=
  varSize c.sender + varSize c.index + optLenSize (c.p.map qpPmPropSize) + varSize c.s +
    qpPmSlotRepSize c.slots + c.uf.length

def qpPmRecs (c : QpPmC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.sender) ++ varF 2 (uint.nat c.index) ++ Wire.optF 3 (fun k => .len (qpPmPropEnc k)) c.p ++
    varF 4 (uint.nat c.s) ++ qpPmSlotRepF 5 c.slots

/-- **The bytes protobuf-go writes for a `ProposerMessage` holding `c`** (when it marshals). -/
def qpPmEnc (c : QpPmC) : List w8 := Wire.encode (qpPmRecs c) c.uf

theorem qpPmEnc_length (c : QpPmC) : (qpPmEnc c).length = qpPmSize c := by
  rcases c with ⟨a, b, k, t, ks, u⟩
  unfold qpPmEnc qpPmRecs qpPmSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_qpPmSlotRepF,
    flatMap_qpPmSlotRec_length 5 (by decide)]
  rw [varF_length_w64 1 (by decide), varF_length_w64 2 (by decide), varF_length_w64 4 (by decide)]
  cases k <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, qpPmPropEnc_length, varintSize] <;> omega

/-- **`qpPmEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpPmEnc_unfold (c : QpPmC) :
    qpPmEnc c =
      (if c.sender = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.sender)) ++
      (if c.index = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.index)) ++
      (match c.p with
        | none => [] | some k => Wire.tag 3 2 ++ (varintEnc (qpPmPropSize k) ++ qpPmPropEnc k)) ++
      (if c.s = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.s)) ++
      c.slots.flatMap (qpPmSlotRec 5) ++ c.uf := by
  rcases c with ⟨a, b, k, t, ks, u⟩
  unfold qpPmEnc qpPmRecs Wire.encode
  simp only [Wire.encFields_append, encFields_varF_w64, encFields_qpPmSlotRepF]
  cases k <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, qpPmPropEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: an `int64` overwritten, the
`Proposal`'s bytes decoded into it, allocated empty if nil, a `DecidedSlot`'s bytes decoded into a new element,
appended), or `none` where a sub-message's bytes do not decode. -/
def qpPmApplyK (c : QpPmC) (p : Nat × Wire.FVal) : Option QpPmC :=
  match p with
  | (1, .varint n) => some { c with sender := BitVec.ofNat 64 n }
  | (2, .varint n) => some { c with index := BitVec.ofNat 64 n }
  | (3, .len bs) => (qpPmPropDecodeInto (c.p.getD qpPmPropEmpty) bs).map fun k => { c with p := some k }
  | (4, .varint n) => some { c with s := BitVec.ofNat 64 n }
  | (5, .len bs) => (qpPmSlotDecodeInto qpPmSlotEmpty bs).map fun k => { c with slots := c.slots ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpPmFold (oc : Option QpPmC) (ks : List (Nat × Wire.FVal)) : Option QpPmC :=
  ks.foldl (fun oc p => oc.bind (qpPmApplyK · p)) oc

/-- **`bs` decoded into a `ProposerMessage` holding `c`** (merging), or `none` where it errs. -/
def qpPmDecodeInto (c : QpPmC) (bs : List w8) : Option QpPmC :=
  (Wire.decode qpPmSchema bs).bind fun p =>
    (qpPmFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpPmEmpty : QpPmC := ⟨0, 0, none, 0, [], []⟩

/-- **`proto.Unmarshal` into a `ProposerMessage`.** -/
def qpPmDecodeC (bs : List w8) : Option QpPmC := qpPmDecodeInto qpPmEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpPmStep (c : QpPmC) (num wt : Nat) (bs : List w8) : Option (QpPmC × List w8) :=
  if Wire.known qpPmSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpPmApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpPmFold_none (ks : List (Nat × Wire.FVal)) : qpPmFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpPmFold] using ih

theorem qpPmApplyK_uf {c c' : QpPmC} {p : Nat × Wire.FVal} (h : qpPmApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold qpPmApplyK at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem qpPmApplyK_setuf (c : QpPmC) (u : List w8) (p : Nat × Wire.FVal) :
    qpPmApplyK { c with uf := u } p = (qpPmApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpPmApplyK
  split
  · rfl
  · rfl
  · cases qpPmPropDecodeInto _ _ <;> rfl
  · rfl
  · cases qpPmSlotDecodeInto _ _ <;> rfl
  · rfl

theorem qpPmFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpPmC) (u : List w8),
    qpPmFold (some { c with uf := u }) ks = (qpPmFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpPmFold, List.foldl_cons, Option.bind_some]
    rw [qpPmApplyK_setuf]
    cases h : qpPmApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpPmApplyK · p)) none ks = none := qpPmFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpPmFold] at this
      exact this

theorem qpPmDecodeInto_nil (c : QpPmC) : qpPmDecodeInto c [] = some c := by
  simp [qpPmDecodeInto, Wire.decode_nil, qpPmFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpPmDecodeInto_step (c : QpPmC) (bs : List w8) (hne : bs ≠ []) :
    qpPmDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpPmStep c num wt r with
          | none => none
          | some (c', r') => qpPmDecodeInto c' r' := by
  unfold qpPmDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpPmStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpPmApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpPmSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmFold, List.foldl_cons, ha]
            have := qpPmFold_none p.1
            simp only [qpPmFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpPmSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmFold, List.foldl_cons, ha]
            have hu := qpPmApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpPmApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpPmSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpPmFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpPmFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The `Proposal`'s validity -/

/-- **A `Proposal` as the decoder leaves it**: its unknown fields valid at every level, its strings UTF-8. -/
def qpPmPropOk (k : QpPmPropC) : Prop := qpPmPropUfValid k ∧ ∀ s ∈ k.ids, utf8Valid s = true

/-- **Decoding into a `Proposal` keeps it as the decoder leaves it.** -/
theorem qpPmPropDecodeInto_ok {bs : List w8} {c c' : QpPmPropC} (hc : qpPmPropOk c)
    (h : qpPmPropDecodeInto c bs = some c') : qpPmPropOk c' := by
  unfold qpPmPropDecodeInto at h
  cases hd : Wire.decode qpPmPropSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpPmPropFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpPmPropFold_valid p.1 c c1 ⟨hc.2, hc.1.2⟩ hf
      refine ⟨⟨?_, hv.2⟩, hv.1⟩
      show ufWire qpPmPropSchema (c.uf ++ p.2)
      exact ufWire_append hc.1.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem qpPmPropOk_empty : qpPmPropOk qpPmPropEmpty :=
  ⟨⟨by simp [qpPmPropEmpty]; exact .nil, by intro k hk; simp [qpPmPropEmpty] at hk⟩,
    by intro s hs; simp [qpPmPropEmpty] at hs⟩

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpPmUfValid (c : QpPmC) : Prop :=
  ufWire qpPmSchema c.uf ∧ (∀ k, c.p = some k → qpPmPropUfValid k) ∧ (∀ k ∈ c.slots, qpPmSlotUfValid k)

/-- **A content marshals** iff its `Proposal` (if present) marshals and every `DecidedSlot`'s strings are UTF-8. -/
def qpPmMarshals (c : QpPmC) : Prop :=
  (∀ k, c.p = some k → qpPmPropMarshals k) ∧ (∀ k ∈ c.slots, ∀ s ∈ k.ids, utf8Valid s = true)

theorem qpPmRecs_ok (c : QpPmC) (hs : qpPmSize c < 2 ^ 63) :
    ∀ p ∈ qpPmRecs c, Wire.RecOk qpPmSchema p := by
  intro p hp
  rcases c with ⟨a, b, k, t, ks, u⟩
  simp only [qpPmRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp)
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · cases k with
    | none => simp at hp
    | some k =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, qpPmSchema, Wire.FVal.wt], ?_⟩
      show (qpPmPropEnc k).length < 2 ^ 64
      rw [qpPmPropEnc_length]
      simp only [qpPmSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [qpPmSlotRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpPmSchema, Wire.FVal.wt], ?_⟩
    show (qpPmSlotEnc k).length < 2 ^ 64
    rw [qpPmSlotEnc_length]
    have := qpPmSlotRepSize_mem_le ks k hk
    simp only [qpPmSize] at hs
    unfold qpPmSlotRecSize at this
    omega

theorem qpPmFold_append (oc : Option QpPmC) (a b : List (Nat × Wire.FVal)) :
    qpPmFold oc (a ++ b) = qpPmFold (qpPmFold oc a) b := by
  simp [qpPmFold, List.foldl_append]

theorem qpPm_ofNat_uint (t : w64) : BitVec.ofNat 64 (uint.nat t) = t := by
  apply BitVec.eq_of_toNat_eq
  simp [uint.nat]

/-- `sender`'s record decodes to `sender`. -/
theorem qpPm_fold_sender (c : QpPmC) (h0 : c.sender = 0) (t : w64) :
    qpPmFold (some c) (varF 1 (uint.nat t)) = some { c with sender := t } := by
  unfold varF qpPmFold
  by_cases ht : t = 0
  · subst ht
    rcases c with ⟨_, _, _, _, _, _⟩
    simp only at h0
    subst h0
    rfl
  · rw [if_neg (fun h => ht ((uint_nat_eq_zero t).1 h))]
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, qpPmApplyK, qpPm_ofNat_uint]

/-- `index`'s record decodes to `index`. -/
theorem qpPm_fold_index (c : QpPmC) (h0 : c.index = 0) (t : w64) :
    qpPmFold (some c) (varF 2 (uint.nat t)) = some { c with index := t } := by
  unfold varF qpPmFold
  by_cases ht : t = 0
  · subst ht
    rcases c with ⟨_, _, _, _, _, _⟩
    simp only at h0
    subst h0
    rfl
  · rw [if_neg (fun h => ht ((uint_nat_eq_zero t).1 h))]
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, qpPmApplyK, qpPm_ofNat_uint]

/-- `S`'s record decodes to `S`. -/
theorem qpPm_fold_s (c : QpPmC) (h0 : c.s = 0) (t : w64) :
    qpPmFold (some c) (varF 4 (uint.nat t)) = some { c with s := t } := by
  unfold varF qpPmFold
  by_cases ht : t = 0
  · subst ht
    rcases c with ⟨_, _, _, _, _, _⟩
    simp only at h0
    subst h0
    rfl
  · rw [if_neg (fun h => ht ((uint_nat_eq_zero t).1 h))]
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, qpPmApplyK, qpPm_ofNat_uint]

/-- `P`'s record decodes to `P` (its `Proposal` round-tripping). -/
theorem qpPm_fold_p (c : QpPmC) (hp : c.p = none) (o : Option QpPmPropC)
    (hk : ∀ k, o = some k → qpPmPropDecodeC (qpPmPropEnc k) = some k) :
    qpPmFold (some c) (Wire.optF 3 (fun k => .len (qpPmPropEnc k)) o) = some { c with p := o } := by
  unfold qpPmFold
  cases o with
  | none =>
    rcases c with ⟨_, _, _, _, _, _⟩
    simp only at hp
    subst hp
    rfl
  | some k =>
    have e := hk k rfl
    simp only [qpPmPropDecodeC] at e
    simp [Wire.optF, qpPmApplyK, hp, e]

theorem qpPmFold_qpPmSlotRep (ks : List QpPmSlotC)
    (hk : ∀ k ∈ ks, qpPmSlotDecodeInto qpPmSlotEmpty (qpPmSlotEnc k) = some k) :
    ∀ c : QpPmC, qpPmFold (some c) (qpPmSlotRepF 5 ks) = some { c with slots := c.slots ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpPmFold, qpPmSlotRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with slots := c.slots ++ [k] }
    simp only [qpPmFold, qpPmSlotRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpPmApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `ProposerMessage`'s encoding back to it**, when it marshals. -/
theorem qpPmDecodeC_enc (c : QpPmC) (hu : qpPmUfValid c) (hm : qpPmMarshals c) (hs : qpPmSize c < 2 ^ 63) :
    qpPmDecodeC (qpPmEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  obtain ⟨hm1, hm2⟩ := hm
  rw [qpPmDecodeC, qpPmDecodeInto, qpPmEnc, Wire.decode_encode (qpPmRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.slots, qpPmSlotDecodeInto qpPmSlotEmpty (qpPmSlotEnc k) = some k := by
    intro k hk
    have := qpPmSlotRepSize_mem_le c.slots k hk
    simp only [qpPmSize] at hs
    unfold qpPmSlotRecSize at this
    exact qpPmSlotDecodeC_enc k (hu2 k hk) (hm2 k hk) (by omega)
  rcases c with ⟨a, b, k, t, ks, u⟩
  simp only [Option.bind_some]
  have hsz := hs
  simp only [qpPmSize] at hsz
  have hk1 : ∀ x, k = some x → qpPmPropDecodeC (qpPmPropEnc x) = some x := by
    intro x hx; subst hx
    exact qpPmPropDecodeC_enc x (hu1 x rfl) (hm1 x rfl) (by simp [optLenSize] at hsz; omega)
  rw [qpPmRecs, qpPmFold_append, qpPmFold_append, qpPmFold_append, qpPmFold_append,
    qpPm_fold_sender _ rfl, qpPm_fold_index _ rfl, qpPm_fold_p _ rfl k hk1, qpPm_fold_s _ rfl,
    qpPmFold_qpPmSlotRep ks hks]
  simp [qpPmEmpty]

theorem qpPmStep_drop {c c' : QpPmC} {num wt : Nat} {bs r : List w8}
    (h : qpPmStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpPmStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpPmApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpPm (num wt : Nat) :
    Wire.known qpPmSchema num wt = true ↔
      ((num = 3 ∨ num = 5) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 4) ∧ wt = 0) := by
  simp only [Wire.known, qpPmSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpPmStep_len (c : QpPmC) (num : Nat) (hn : num = 3 ∨ num = 5) (bs : List w8) :
    qpPmStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpPmApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpPmStep
  have : Wire.known qpPmSchema num 2 = true := (known_qpPm num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpPmStep_var (c : QpPmC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 4) (bs : List w8) :
    qpPmStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (qpPmApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold qpPmStep
  have : Wire.known qpPmSchema num 0 = true := (known_qpPm num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpPmStep_unknown (c : QpPmC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 3 ∨ num = 5) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 4) ∧ wt = 0))) :
    qpPmStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpPmStep
  have : Wire.known qpPmSchema num wt = false := by
    cases hk : Wire.known qpPmSchema num wt
    · rfl
    · exact absurd ((known_qpPm num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpPmPropSize_empty : qpPmPropSize qpPmPropEmpty = 0 := by
  simp [qpPmPropSize, qpPmPropEmpty, varSize, bytesRepSize, qpPmBatchRepSize]

/-- The `Proposal` decoded from `m` bytes: its cost grows by at most its occurrence's bytes. -/
theorem qpPm_propStep_size (o : Option QpPmPropC) (k' : QpPmPropC) (m : Nat)
    (h1 : qpPmPropSize k' ≤ qpPmPropSize (o.getD qpPmPropEmpty) + m) :
    optLenSize (some (qpPmPropSize k')) ≤ optLenSize (o.map qpPmPropSize) + varintSize m + m + 1 := by
  have hE := qpPmPropSize_empty
  have h1' : qpPmPropSize k' ≤ (o.map qpPmPropSize).getD 0 + m := by
    cases o with
    | none => simp only [Option.getD_none, hE] at h1; simp only [Option.map_none, Option.getD_none]; omega
    | some k0 => simp only [Option.getD_some] at h1; simp only [Option.map_some, Option.getD_some]; omega
  exact optLenSize_le _ _ m h1'

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem qpPmStep_size {c c1 : QpPmC} {num wt : Nat} {r r1 : List w8}
    (h : qpPmStep c num wt r = some (c1, r1)) :
    qpPmSize c1 + r1.length ≤ qpPmSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 3 ∨ num = 5) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 4) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [qpPmStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [qpPmApplyK] at h
          cases hd : qpPmPropDecodeInto (c.p.getD qpPmPropEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpPmPropDecodeInto_size (r0.take m).length (r0.take m) _ k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have h2 := qpPm_propStep_size _ _ m h1
            simp only [qpPmSize, Option.map_some, List.length_drop]
            omega
        · simp only [qpPmApplyK] at h
          cases hd : qpPmSlotDecodeInto qpPmSlotEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpPmSlotDecodeInto_size (r0.take m).length (r0.take m) qpPmSlotEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : qpPmSlotSize qpPmSlotEmpty = 0 := by
              simp [qpPmSlotSize, qpPmSlotEmpty, varSize, bytesRepSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (qpPmSlotSize k') (by omega)
            simp only [qpPmSize, qpPmSlotRepSize_append, qpPmSlotRecSize, List.length_drop]
            omega
    · rw [qpPmStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl <;>
          simp only [qpPmApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [qpPmSize] <;> (repeat' split) <;> omega
  · rw [qpPmStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpPmSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `ProposerMessage`**: its size grows by at most the input's length. -/
theorem qpPmDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpPmC), bs.length ≤ n →
    qpPmDecodeInto c bs = some c' → qpPmSize c' ≤ qpPmSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpPmDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpPmDecodeInto_nil] at h
      cases h; simp
    rw [qpPmDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpPmStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpPmStep_size hst
        have hsuf := (qpPmStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem qpPmSize_empty : qpPmSize qpPmEmpty = 0 := by
  simp [qpPmSize, qpPmEmpty, varSize, optLenSize, qpPmSlotRepSize]

/-- **`proto.Unmarshal`'s `ProposerMessage` is no bigger than its bytes.** -/
theorem qpPmDecodeC_size {bs : List w8} {c : QpPmC} (h : qpPmDecodeC bs = some c) :
    qpPmSize c ≤ bs.length := by
  have := qpPmDecodeInto_size bs.length bs qpPmEmpty c (Nat.le_refl _) h
  rw [qpPmSize_empty] at this
  omega

/-- The `Proposal` and the `DecidedSlot`s as the decoder leaves them. -/
def qpPmSubValid (c : QpPmC) : Prop :=
  (∀ k, c.p = some k → qpPmPropOk k) ∧ (∀ k ∈ c.slots, qpPmSlotUfValid k)

theorem qpPmApplyK_valid {c c1 : QpPmC} {p : Nat × Wire.FVal} (hc : qpPmSubValid c)
    (h : qpPmApplyK c p = some c1) : qpPmSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold qpPmApplyK at h
  split at h
  · cases h; exact ⟨hu1, hu2⟩
  · cases h; exact ⟨hu1, hu2⟩
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨?_, hu2⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine qpPmPropDecodeInto_ok ?_ hd
    cases hh : c.p with
    | none => exact qpPmPropOk_empty
    | some k0 => exact hu1 k0 hh
  · cases h; exact ⟨hu1, hu2⟩
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact (qpPmSlotDecodeC_valid hd).1
  · cases h; exact ⟨hu1, hu2⟩

theorem qpPmFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpPmC), qpPmSubValid c →
    qpPmFold (some c) ks = some c' → qpPmSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpPmFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpPmFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpPmApplyK c p with
    | none =>
      rw [h1] at h
      have := qpPmFold_none ks
      simp only [qpPmFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpPmApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem qpPmDecodeC_valid {bs : List w8} {c : QpPmC} (h : qpPmDecodeC bs = some c) : qpPmUfValid c := by
  unfold qpPmDecodeC qpPmDecodeInto at h
  cases hd : Wire.decode qpPmSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpPmFold (some qpPmEmpty) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpPmFold_valid p.1 qpPmEmpty c1 ⟨by simp [qpPmEmpty], by simp [qpPmEmpty]⟩ hf
      refine ⟨?_, fun k hk => (hv.1 k hk).1, hv.2⟩
      simpa [qpPmEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-zero `int64` of `src` copied, a present `Proposal` of
`src` merged into `c`'s (allocated empty if nil), `src`'s `DecidedSlot`s cloned and appended, `src`'s unknown fields
appended. -/
def qpPmMergeC (c src : QpPmC) : QpPmC :=
  ⟨if src.sender = 0 then c.sender else src.sender,
   if src.index = 0 then c.index else src.index,
   match src.p with
    | none => c.p | some sk => some (qpPmPropMergeC (c.p.getD qpPmPropEmpty) sk),
   if src.s = 0 then c.s else src.s,
   c.slots ++ src.slots,
   c.uf ++ src.uf⟩

theorem qpPmMergeC_empty (src : QpPmC) : qpPmMergeC qpPmEmpty src = src := by
  rcases src with ⟨a, b, _ | k, t, ks, u⟩ <;>
    simp only [qpPmMergeC, qpPmEmpty, qpPmPropMergeC_empty, qpIte0, List.nil_append, Option.getD_none]

end QpxPb
end EtcdGrove
end Perennial
