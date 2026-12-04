/-
**The wire format of a `raxos.replica.src.ProposerMessage_Proposal`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4;
`PbRecorderResponse_ProposalWire.lean` with a repeated message field after the strings, as
`PbDecideResponseWire.lean`'s, its elements `ProposerMessage_ClientBatch`es): `priority`, `proposer_id`,
`thread_id`, `ids`, `client_batches`.

`replica/src/consensus.proto` (proto3), `ProposerMessage`'s nested
`message Proposal { int64 priority = 1; int64 proposer_id = 2; int64 thread_id = 3; repeated string ids = 4;
repeated ClientBatch client_batches = 5; }`.

An `int64` is written iff non-zero (its tag and varint); the repeated string element by element, each
UTF-8-checked on both sides (`PbDecideRequestWire.lean`); the repeated message element by element, each as its
own record, the decoder appending one new element per record (decoded from the record's bytes alone). So a
content marshals iff every string element is valid UTF-8 and every `ClientBatch` marshals (its `Id` and its
messages UTF-8): `qpPmPropMarshals`, which the round trip `qpPmPropDecodeC_enc` takes.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestWire
public import QuePaxa.Proof.raxos.replica.src.PbConsensusSchema
public import Net.Proof.models_lab.pbcodec.Utf8Defs
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatchWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

open models_lab.pbcodec (utf8Valid)

/-- **A `ProposerMessage_Proposal`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure QpPmPropC where
  priority : w64
  proposerId : w64
  threadId : w64
  ids : List (List w8)
  batches : List QpPmBatchC
  uf : List w8

/-! ### A repeated `ProposerMessage_ClientBatch` field (`qpPmBatchRep*`, as `Decisions`' `qpDecSlotRep*`) -/

/-- A repeated `ProposerMessage_ClientBatch` field numbered `num`: one record per element, in order. -/
def qpPmBatchRepF (num : Nat) (ks : List QpPmBatchC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (qpPmBatchEnc k))

/-- One element's record size. -/
def qpPmBatchRecSize (k : QpPmBatchC) : Nat := 1 + varintSize (qpPmBatchSize k) + qpPmBatchSize k

/-- A repeated `ProposerMessage_ClientBatch` field's size (a small field number: a one-byte tag). -/
def qpPmBatchRepSize (ks : List QpPmBatchC) : Nat := (ks.map qpPmBatchRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def qpPmBatchRec (num : Nat) (k : QpPmBatchC) : List w8 := Wire.tag num 2 ++ (varintEnc (qpPmBatchSize k) ++ qpPmBatchEnc k)

theorem encFields_qpPmBatchRepF (num : Nat) (ks : List QpPmBatchC) :
    Wire.encFields (qpPmBatchRepF num ks) = ks.flatMap (qpPmBatchRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [qpPmBatchRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      qpPmBatchRec, qpPmBatchEnc_length]

theorem qpPmBatchRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : QpPmBatchC) : (qpPmBatchRec num k).length = qpPmBatchRecSize k := by
  simp [qpPmBatchRec, qpPmBatchRecSize, Wire.tag_length_small _ _ h, qpPmBatchEnc_length, varintSize]
  omega

theorem flatMap_qpPmBatchRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List QpPmBatchC) :
    (ks.flatMap (qpPmBatchRec num)).length = qpPmBatchRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, qpPmBatchRec_length num h, qpPmBatchRepSize, List.map_cons,
      List.sum_cons]

theorem qpPmBatchRepSize_take_succ (ks : List QpPmBatchC) (j : Nat) (k : QpPmBatchC) (hk : ks[j]? = some k) :
    qpPmBatchRepSize (ks.take (j + 1)) = qpPmBatchRepSize (ks.take j) + qpPmBatchRecSize k := by
  unfold qpPmBatchRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_qpPmBatchRec_take_succ (num : Nat) (ks : List QpPmBatchC) (j : Nat) (k : QpPmBatchC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (qpPmBatchRec num) = (ks.take j).flatMap (qpPmBatchRec num) ++ qpPmBatchRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `ProposerMessage_Proposal`.** -/
def qpPmPropSize (c : QpPmPropC) : Nat :=
  varSize c.priority + varSize c.proposerId + varSize c.threadId + bytesRepSize c.ids +
    qpPmBatchRepSize c.batches + c.uf.length

def qpPmPropRecs (c : QpPmPropC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.priority) ++ varF 2 (uint.nat c.proposerId) ++ varF 3 (uint.nat c.threadId) ++
    bytesRepF 4 c.ids ++ qpPmBatchRepF 5 c.batches

/-- **The bytes protobuf-go writes for a `ProposerMessage_Proposal` holding `c`** (its elements valid UTF-8). -/
def qpPmPropEnc (c : QpPmPropC) : List w8 := Wire.encode (qpPmPropRecs c) c.uf

theorem qpPmPropEnc_length (c : QpPmPropC) : (qpPmPropEnc c).length = qpPmPropSize c := by
  unfold qpPmPropEnc qpPmPropRecs qpPmPropSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 4 (by decide), encFields_qpPmBatchRepF, flatMap_qpPmBatchRec_length 5 (by decide)]
  rw [varF_length_w64 1 (by decide), varF_length_w64 2 (by decide), varF_length_w64 3 (by decide)]

/-- **`qpPmPropEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpPmPropEnc_unfold (c : QpPmPropC) :
    qpPmPropEnc c =
      (if c.priority = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.priority)) ++
      (if c.proposerId = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.proposerId)) ++
      (if c.threadId = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.threadId)) ++
      c.ids.flatMap (bytesRec 4) ++ c.batches.flatMap (qpPmBatchRec 5) ++ c.uf := by
  unfold qpPmPropEnc qpPmPropRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, Wire.encFields_append,
    encFields_varF_w64, encFields_varF_w64, encFields_varF_w64, encFields_bytesRepF, encFields_qpPmBatchRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: a scalar overwritten, an element
appended if valid UTF-8, a `ClientBatch`'s bytes decoded into a new element, appended), or `none` where a string
is not UTF-8 or an element's bytes do not decode. -/
def qpPmPropApplyK (c : QpPmPropC) (p : Nat × Wire.FVal) : Option QpPmPropC :=
  match p with
  | (1, .varint n) => some { c with priority := BitVec.ofNat 64 n }
  | (2, .varint n) => some { c with proposerId := BitVec.ofNat 64 n }
  | (3, .varint n) => some { c with threadId := BitVec.ofNat 64 n }
  | (4, .len bs) => if utf8Valid bs then some { c with ids := c.ids ++ [bs] } else none
  | (5, .len bs) => (qpPmBatchDecodeInto qpPmBatchEmpty bs).map fun k => { c with batches := c.batches ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpPmPropFold (oc : Option QpPmPropC) (ks : List (Nat × Wire.FVal)) : Option QpPmPropC :=
  ks.foldl (fun oc p => oc.bind (qpPmPropApplyK · p)) oc

/-- **`bs` decoded into a `ProposerMessage_Proposal` holding `c`** (merging), or `none` where it errs. -/
def qpPmPropDecodeInto (c : QpPmPropC) (bs : List w8) : Option QpPmPropC :=
  (Wire.decode qpPmPropSchema bs).bind fun p =>
    (qpPmPropFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpPmPropEmpty : QpPmPropC := ⟨0, 0, 0, [], [], []⟩

/-- **`proto.Unmarshal` into a `ProposerMessage_Proposal`.** -/
def qpPmPropDecodeC (bs : List w8) : Option QpPmPropC := qpPmPropDecodeInto qpPmPropEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpPmPropStep (c : QpPmPropC) (num wt : Nat) (bs : List w8) : Option (QpPmPropC × List w8) :=
  if Wire.known qpPmPropSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpPmPropApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpPmPropFold_none (ks : List (Nat × Wire.FVal)) : qpPmPropFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpPmPropFold] using ih

theorem qpPmPropApplyK_uf {c c' : QpPmPropC} {p : Nat × Wire.FVal}
    (h : qpPmPropApplyK c p = some c') : c'.uf = c.uf := by
  unfold qpPmPropApplyK at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem qpPmPropApplyK_setuf (c : QpPmPropC) (u : List w8) (p : Nat × Wire.FVal) :
    qpPmPropApplyK { c with uf := u } p =
      (qpPmPropApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpPmPropApplyK
  split
  · rfl
  · rfl
  · rfl
  · split <;> rfl
  · cases qpPmBatchDecodeInto _ _ <;> rfl
  · rfl

theorem qpPmPropFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpPmPropC) (u : List w8),
    qpPmPropFold (some { c with uf := u }) ks =
      (qpPmPropFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpPmPropFold, List.foldl_cons, Option.bind_some]
    rw [qpPmPropApplyK_setuf]
    cases h : qpPmPropApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpPmPropApplyK · p)) none ks = none :=
        qpPmPropFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpPmPropFold] at this
      exact this

theorem qpPmPropDecodeInto_nil (c : QpPmPropC) : qpPmPropDecodeInto c [] = some c := by
  simp [qpPmPropDecodeInto, Wire.decode_nil, qpPmPropFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpPmPropDecodeInto_step (c : QpPmPropC) (bs : List w8) (hne : bs ≠ []) :
    qpPmPropDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpPmPropStep c num wt r with
          | none => none
          | some (c', r') => qpPmPropDecodeInto c' r' := by
  unfold qpPmPropDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpPmPropStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpPmPropApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpPmPropSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmPropFold, List.foldl_cons, ha]
            have := qpPmPropFold_none p.1
            simp only [qpPmPropFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpPmPropSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmPropFold, List.foldl_cons, ha]
            have hu := qpPmPropApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpPmPropApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpPmPropSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpPmPropFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpPmPropFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpPmPropUfValid (c : QpPmPropC) : Prop :=
  ufWire qpPmPropSchema c.uf ∧ (∀ k ∈ c.batches, qpPmBatchUfValid k)

theorem qpPmBatchRepSize_append (ks : List QpPmBatchC) (k : QpPmBatchC) :
    qpPmBatchRepSize (ks ++ [k]) = qpPmBatchRepSize ks + qpPmBatchRecSize k := by
  simp [qpPmBatchRepSize]

/-- **A content marshals**: every string element UTF-8, every `ClientBatch`'s `Id` and messages UTF-8. -/
def qpPmPropMarshals (c : QpPmPropC) : Prop :=
  (∀ s ∈ c.ids, utf8Valid s = true) ∧
    ∀ k ∈ c.batches, utf8Valid k.id = true ∧ ∀ s ∈ k.msgs, utf8Valid s.name = true

theorem qpPmBatchRepSize_mem_le (ks : List QpPmBatchC) (k : QpPmBatchC) (hk : k ∈ ks) :
    qpPmBatchRecSize k ≤ qpPmBatchRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [qpPmBatchRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem qpPmPropRecs_ok (c : QpPmPropC) (hs : qpPmPropSize c < 2 ^ 63) :
    ∀ p ∈ qpPmPropRecs c, Wire.RecOk qpPmPropSchema p := by
  intro p hp
  rcases c with ⟨x, y, z, ks, bs, u⟩
  simp only [qpPmPropRecs, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmPropSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmPropSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmPropSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpPmPropSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [qpPmPropSize] at hs
    unfold bytesRecSize at this
    omega
  · simp only [qpPmBatchRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpPmPropSchema, Wire.FVal.wt], ?_⟩
    show (qpPmBatchEnc k).length < 2 ^ 64
    rw [qpPmBatchEnc_length]
    have := qpPmBatchRepSize_mem_le bs k hk
    simp only [qpPmPropSize] at hs
    unfold qpPmBatchRecSize at this
    omega

theorem qpPmPropFold_append (oc : Option QpPmPropC) (a b : List (Nat × Wire.FVal)) :
    qpPmPropFold oc (a ++ b) = qpPmPropFold (qpPmPropFold oc a) b := by
  simp [qpPmPropFold, List.foldl_append]

/-- The elements' records, each valid UTF-8, appended in order. -/
theorem qpPmPropFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : QpPmPropC, qpPmPropFold (some c) (bytesRepF 4 ks) = some { c with ids := c.ids ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpPmPropFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with ids := c.ids ++ [k] }
    simp only [qpPmPropFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpPmPropApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

theorem qpPmPropFold_qpPmBatchRep (ks : List QpPmBatchC)
    (hk : ∀ k ∈ ks, qpPmBatchDecodeInto qpPmBatchEmpty (qpPmBatchEnc k) = some k) :
    ∀ c : QpPmPropC, qpPmPropFold (some c) (qpPmBatchRepF 5 ks) = some { c with batches := c.batches ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpPmPropFold, qpPmBatchRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with batches := c.batches ++ [k] }
    simp only [qpPmPropFold, qpPmBatchRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpPmPropApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `ProposerMessage_Proposal`'s encoding back to it**, when it marshals. -/
theorem qpPmPropDecodeC_enc (c : QpPmPropC) (hu : qpPmPropUfValid c)
    (hm : qpPmPropMarshals c) (hs : qpPmPropSize c < 2 ^ 63) :
    qpPmPropDecodeC (qpPmPropEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  obtain ⟨he, hb⟩ := hm
  rw [qpPmPropDecodeC, qpPmPropDecodeInto, qpPmPropEnc,
    Wire.decode_encode (qpPmPropRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.batches, qpPmBatchDecodeInto qpPmBatchEmpty (qpPmBatchEnc k) = some k := by
    intro k hk
    have := qpPmBatchRepSize_mem_le c.batches k hk
    simp only [qpPmPropSize] at hs
    unfold qpPmBatchRecSize at this
    exact qpPmBatchDecodeC_enc k (hu2 k hk) (hb k hk).2 (hb k hk).1 (by omega)
  rcases c with ⟨x, y, z, ks, bs, u⟩
  simp only at he hks
  simp only [Option.bind_some, qpPmPropRecs, qpPmPropFold_append]
  have e1 : ∀ c0 : QpPmPropC, qpPmPropFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with priority := if x = 0 then c0.priority else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [qpPmPropFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, qpPmPropFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmPropApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e2 : ∀ c0 : QpPmPropC, qpPmPropFold (some c0) (varF 2 (uint.nat y)) =
      some { c0 with proposerId := if y = 0 then c0.proposerId else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [qpPmPropFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, qpPmPropFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmPropApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : QpPmPropC, qpPmPropFold (some c0) (varF 3 (uint.nat z)) =
      some { c0 with threadId := if z = 0 then c0.threadId else z } := by
    intro c0
    unfold varF
    by_cases hz : z = 0
    · subst hz; simp [qpPmPropFold]
    · have : ¬ uint.nat z = 0 := fun e => hz ((uint_nat_eq_zero z).1 e)
      simp only [this, hz, ite_false, qpPmPropFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmPropApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2, e3, qpPmPropFold_bytesRep ks he, qpPmPropFold_qpPmBatchRep bs hks]
  simp only [Option.map_some, qpPmPropEmpty, List.nil_append, qpIte0]

theorem qpPmPropStep_drop {c c' : QpPmPropC} {num wt : Nat} {bs r : List w8}
    (h : qpPmPropStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpPmPropStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpPmPropApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpPmProp (num wt : Nat) :
    Wire.known qpPmPropSchema num wt = true ↔
      ((num = 4 ∨ num = 5) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 0) := by
  simp only [Wire.known, qpPmPropSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpPmPropStep_len (c : QpPmPropC) (num : Nat) (hn : num = 4 ∨ num = 5) (bs : List w8) :
    qpPmPropStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpPmPropApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpPmPropStep
  have : Wire.known qpPmPropSchema num 2 = true := (known_qpPmProp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpPmPropStep_var (c : QpPmPropC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    qpPmPropStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (qpPmPropApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold qpPmPropStep
  have : Wire.known qpPmPropSchema num 0 = true := (known_qpPmProp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpPmPropStep_unknown (c : QpPmPropC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 4 ∨ num = 5) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 0))) :
    qpPmPropStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpPmPropStep
  have : Wire.known qpPmPropSchema num wt = false := by
    cases hk : Wire.known qpPmPropSchema num wt
    · rfl
    · exact absurd ((known_qpPmProp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpPmPropStep_size {c c1 : QpPmPropC} {num wt : Nat} {r r1 : List w8}
    (h : qpPmPropStep c num wt r = some (c1, r1)) :
    qpPmPropSize c1 + r1.length ≤ qpPmPropSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 4 ∨ num = 5) ∧ wt = 2) ∨ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [qpPmPropStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [qpPmPropApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [qpPmPropSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
            omega
          · simp at h
        · simp only [qpPmPropApplyK] at h
          cases hd : qpPmBatchDecodeInto qpPmBatchEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpPmBatchDecodeInto_size (r0.take m).length (r0.take m) qpPmBatchEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : qpPmBatchSize qpPmBatchEmpty = 0 := by
              simp [qpPmBatchSize, qpPmBatchEmpty, varSize, qpPmSingleRepSize, EtcdPb.lenSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (qpPmBatchSize k') (by omega)
            simp only [qpPmPropSize, qpPmBatchRepSize_append, qpPmBatchRecSize, List.length_drop]
            omega
    · rw [qpPmPropStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl <;>
          simp only [qpPmPropApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [qpPmPropSize] <;> (repeat' split) <;> omega
  · rw [qpPmPropStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpPmPropSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpPmPropDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpPmPropC), bs.length ≤ n →
    qpPmPropDecodeInto c bs = some c' → qpPmPropSize c' ≤ qpPmPropSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpPmPropDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpPmPropDecodeInto_nil] at h
      cases h; simp
    rw [qpPmPropDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpPmPropStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpPmPropStep_size hst
        have hsuf := (qpPmPropStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `ProposerMessage_Proposal` is no bigger than its bytes.** -/
theorem qpPmPropDecodeC_size {bs : List w8} {c : QpPmPropC} (h : qpPmPropDecodeC bs = some c) :
    qpPmPropSize c ≤ bs.length := by
  have := qpPmPropDecodeInto_size bs.length bs qpPmPropEmpty c (Nat.le_refl _) h
  simpa [qpPmPropSize, qpPmPropEmpty, varSize, bytesRepSize, qpPmBatchRepSize] using this

/-- Every string element is UTF-8, every `ClientBatch`'s unknown fields valid. -/
def qpPmPropSubValid (c : QpPmPropC) : Prop :=
  (∀ s ∈ c.ids, utf8Valid s = true) ∧ ∀ k ∈ c.batches, qpPmBatchUfValid k

theorem qpPmPropApplyK_valid {c c1 : QpPmPropC} {p : Nat × Wire.FVal}
    (hc : qpPmPropSubValid c) (h : qpPmPropApplyK c p = some c1) : qpPmPropSubValid c1 := by
  unfold qpPmPropApplyK at h
  split at h
  · cases h; exact hc
  · cases h; exact hc
  · cases h; exact hc
  · split at h
    · cases h
      refine ⟨?_, hc.2⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hc.1 s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hc.1, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc.2 x hx
    · exact qpPmBatchDecodeC_valid hd
  · cases h; exact hc

theorem qpPmPropFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpPmPropC),
    qpPmPropSubValid c → qpPmPropFold (some c) ks = some c' → qpPmPropSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpPmPropFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpPmPropFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpPmPropApplyK c p with
    | none =>
      rw [h1] at h
      have := qpPmPropFold_none ks
      simp only [qpPmPropFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpPmPropApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its string
elements are UTF-8. -/
theorem qpPmPropDecodeC_valid {bs : List w8} {c : QpPmPropC} (h : qpPmPropDecodeC bs = some c) :
    qpPmPropUfValid c ∧ ∀ s ∈ c.ids, utf8Valid s = true := by
  unfold qpPmPropDecodeC qpPmPropDecodeInto at h
  cases hd : Wire.decode qpPmPropSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpPmPropFold (some qpPmPropEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpPmPropFold_valid p.1 qpPmPropEmpty c'
        ⟨by intro s hs; simp [qpPmPropEmpty] at hs, by intro k hk; simp [qpPmPropEmpty] at hk⟩ hf
      refine ⟨⟨?_, hv.2⟩, hv.1⟩
      simpa [qpPmPropEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-zero scalar of `src`
overwrites `c`'s, `src`'s elements appended (each `ClientBatch` cloned), `src`'s unknown fields appended. -/
def qpPmPropMergeC (c src : QpPmPropC) : QpPmPropC :=
  ⟨if src.priority = 0 then c.priority else src.priority,
   if src.proposerId = 0 then c.proposerId else src.proposerId,
   if src.threadId = 0 then c.threadId else src.threadId, c.ids ++ src.ids, c.batches ++ src.batches,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `ProposerMessage_Proposal{}`) holds exactly `src`. -/
theorem qpPmPropMergeC_empty (src : QpPmPropC) : qpPmPropMergeC qpPmPropEmpty src = src := by
  rcases src with ⟨x, y, z, ks, bs, u⟩
  simp only [qpPmPropMergeC, qpPmPropEmpty, List.nil_append, qpIte0]

end QpxPb
end EtcdGrove
end Perennial
