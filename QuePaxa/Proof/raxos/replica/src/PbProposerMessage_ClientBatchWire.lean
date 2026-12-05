/-
**The wire format of a `raxos.replica.src.ProposerMessage_ClientBatch`** (#37 S4 QuePaxa, 2026-12-04,
pb37-h-qpx; `PbDecisionsWire.lean`'s repeated message field (its elements `SingleMessage`s,
`PbProposerMessage_ClientBatch_SingleMessageWire.lean`) between an `int64` (as `PbDecisions_DecidedSlotWire.lean`'s)
and a `string` (as `PbAuthRoleAddRequestWire.lean`'s)): `sender`, `messages`, `id`.

`replica/src/consensus.proto` (proto3), `ProposerMessage`'s nested
`message ClientBatch { int64 sender = 1; repeated SingleMessage messages = 2; string id = 3; }`
(`client.ClientBatch`'s fields, `PbClientBatchWire.lean`, in another message type).

A content marshals iff its `id` and every element's string are valid UTF-8 (protobuf-go's checks on both sides).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessageWire
public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlotWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb
open models_lab.pbcodec (utf8Valid)

/-- **A `ProposerMessage_ClientBatch`'s wire content**: `sender`, the elements' contents in order, `id`, and the
unknown fields' bytes. -/
structure QpPmBatchC where
  sender : w64
  msgs : List QpPmSingleC
  id : List w8
  uf : List w8

/-! ### A repeated `ProposerMessage_ClientBatch_SingleMessage` field (`qpPmSingleRep*`, as `LeaseLeasesResponse`'s `leaseStatusRep*`) -/

/-- A repeated `ProposerMessage_ClientBatch_SingleMessage` field numbered `num`: one record per element, in order. -/
def qpPmSingleRepF (num : Nat) (ks : List QpPmSingleC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (qpPmSingleEnc k))

/-- One element's record size. -/
def qpPmSingleRecSize (k : QpPmSingleC) : Nat := 1 + varintSize (qpPmSingleSize k) + qpPmSingleSize k

/-- A repeated `ProposerMessage_ClientBatch_SingleMessage` field's size (a small field number: a one-byte tag). -/
def qpPmSingleRepSize (ks : List QpPmSingleC) : Nat := (ks.map qpPmSingleRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def qpPmSingleRec (num : Nat) (k : QpPmSingleC) : List w8 := Wire.tag num 2 ++ (varintEnc (qpPmSingleSize k) ++ qpPmSingleEnc k)

theorem encFields_qpPmSingleRepF (num : Nat) (ks : List QpPmSingleC) :
    Wire.encFields (qpPmSingleRepF num ks) = ks.flatMap (qpPmSingleRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [qpPmSingleRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      qpPmSingleRec, qpPmSingleEnc_length]

theorem qpPmSingleRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : QpPmSingleC) : (qpPmSingleRec num k).length = qpPmSingleRecSize k := by
  simp [qpPmSingleRec, qpPmSingleRecSize, Wire.tag_length_small _ _ h, qpPmSingleEnc_length, varintSize]
  omega

theorem flatMap_qpPmSingleRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List QpPmSingleC) :
    (ks.flatMap (qpPmSingleRec num)).length = qpPmSingleRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, qpPmSingleRec_length num h, qpPmSingleRepSize, List.map_cons,
      List.sum_cons]

theorem qpPmSingleRepSize_take_succ (ks : List QpPmSingleC) (j : Nat) (k : QpPmSingleC) (hk : ks[j]? = some k) :
    qpPmSingleRepSize (ks.take (j + 1)) = qpPmSingleRepSize (ks.take j) + qpPmSingleRecSize k := by
  unfold qpPmSingleRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_qpPmSingleRec_take_succ (num : Nat) (ks : List QpPmSingleC) (j : Nat) (k : QpPmSingleC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (qpPmSingleRec num) = (ks.take j).flatMap (qpPmSingleRec num) ++ qpPmSingleRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `ProposerMessage_ClientBatch`.** -/
def qpPmBatchSize (c : QpPmBatchC) : Nat :=
  varSize c.sender + qpPmSingleRepSize c.msgs + EtcdPb.lenSize c.id + c.uf.length

def qpPmBatchRecs (c : QpPmBatchC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.sender) ++ qpPmSingleRepF 2 c.msgs ++ lenF 3 c.id

/-- **The bytes protobuf-go writes for a `ProposerMessage_ClientBatch` holding `c`.** -/
def qpPmBatchEnc (c : QpPmBatchC) : List w8 := Wire.encode (qpPmBatchRecs c) c.uf

theorem qpPmBatchEnc_length (c : QpPmBatchC) : (qpPmBatchEnc c).length = qpPmBatchSize c := by
  unfold qpPmBatchEnc qpPmBatchRecs qpPmBatchSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_qpPmSingleRepF,
    flatMap_qpPmSingleRec_length 2 (by decide)]
  rw [varF_length_w64 1 (by decide), lenF_length 3 (by decide)]

/-- **`qpPmBatchEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpPmBatchEnc_unfold (c : QpPmBatchC) :
    qpPmBatchEnc c =
      (if c.sender = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.sender)) ++
      c.msgs.flatMap (qpPmSingleRec 2) ++
      (if c.id = [] then [] else Wire.tag 3 2 ++ (varintEnc c.id.length ++ c.id)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 3 c.id) =
      (if c.id = [] then [] else Wire.tag 3 2 ++ (varintEnc c.id.length ++ c.id)) := by
    unfold lenF
    by_cases hd : c.id = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold qpPmBatchEnc qpPmBatchRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, encFields_varF_w64, encFields_qpPmSingleRepF, h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes decoded into
a new element, appended), or `none` where the element's bytes do not decode. -/
def qpPmBatchApplyK (c : QpPmBatchC) (p : Nat × Wire.FVal) : Option QpPmBatchC :=
  match p with
  | (1, .varint n) => some { c with sender := BitVec.ofNat 64 n }
  | (2, .len bs) => (qpPmSingleDecodeInto qpPmSingleEmpty bs).map fun k => { c with msgs := c.msgs ++ [k] }
  | (3, .len bs) => if utf8Valid bs then some { c with id := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpPmBatchFold (oc : Option QpPmBatchC) (ks : List (Nat × Wire.FVal)) : Option QpPmBatchC :=
  ks.foldl (fun oc p => oc.bind (qpPmBatchApplyK · p)) oc

/-- **`bs` decoded into a `ProposerMessage_ClientBatch` holding `c`** (merging), or `none` where it errs. -/
def qpPmBatchDecodeInto (c : QpPmBatchC) (bs : List w8) : Option QpPmBatchC :=
  (Wire.decode qpPmBatchSchema bs).bind fun p =>
    (qpPmBatchFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpPmBatchEmpty : QpPmBatchC := ⟨0, [], [], []⟩

/-- **`proto.Unmarshal` into a `ProposerMessage_ClientBatch`.** -/
def qpPmBatchDecodeC (bs : List w8) : Option QpPmBatchC := qpPmBatchDecodeInto qpPmBatchEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpPmBatchStep (c : QpPmBatchC) (num wt : Nat) (bs : List w8) : Option (QpPmBatchC × List w8) :=
  if Wire.known qpPmBatchSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpPmBatchApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpPmBatchFold_none (ks : List (Nat × Wire.FVal)) : qpPmBatchFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpPmBatchFold] using ih

theorem qpPmBatchApplyK_uf {c c' : QpPmBatchC} {p : Nat × Wire.FVal} (h : qpPmBatchApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold qpPmBatchApplyK at h
  split at h <;> (try split at h) <;>
    first | (cases h; rfl) | cases h | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem qpPmBatchApplyK_setuf (c : QpPmBatchC) (u : List w8) (p : Nat × Wire.FVal) :
    qpPmBatchApplyK { c with uf := u } p = (qpPmBatchApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpPmBatchApplyK
  split <;> (try split) <;> first | rfl | (cases qpPmSingleDecodeInto _ _ <;> rfl)

theorem qpPmBatchFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpPmBatchC) (u : List w8),
    qpPmBatchFold (some { c with uf := u }) ks = (qpPmBatchFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpPmBatchFold, List.foldl_cons, Option.bind_some]
    rw [qpPmBatchApplyK_setuf]
    cases h : qpPmBatchApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpPmBatchApplyK · p)) none ks = none := qpPmBatchFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpPmBatchFold] at this
      exact this

theorem qpPmBatchFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpPmBatchC),
    qpPmBatchFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [qpPmBatchFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [qpPmBatchFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpPmBatchApplyK c p with
    | none =>
      rw [h1] at h
      have := qpPmBatchFold_none ks
      simp only [qpPmBatchFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, qpPmBatchApplyK_uf h1]

theorem qpPmBatchDecodeInto_nil (c : QpPmBatchC) : qpPmBatchDecodeInto c [] = some c := by
  simp [qpPmBatchDecodeInto, Wire.decode_nil, qpPmBatchFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpPmBatchDecodeInto_step (c : QpPmBatchC) (bs : List w8) (hne : bs ≠ []) :
    qpPmBatchDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpPmBatchStep c num wt r with
          | none => none
          | some (c', r') => qpPmBatchDecodeInto c' r' := by
  unfold qpPmBatchDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpPmBatchStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpPmBatchApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpPmBatchSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmBatchFold, List.foldl_cons, ha]
            have := qpPmBatchFold_none p.1
            simp only [qpPmBatchFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpPmBatchSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpPmBatchFold, List.foldl_cons, ha]
            have hu := qpPmBatchApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpPmBatchApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpPmBatchSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpPmBatchFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpPmBatchFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpPmBatchUfValid (c : QpPmBatchC) : Prop :=
  ufWire qpPmBatchSchema c.uf ∧ (∀ k ∈ c.msgs, qpPmSingleUfValid k)

theorem qpPmSingleRepSize_mem_le (ks : List QpPmSingleC) (k : QpPmSingleC) (hk : k ∈ ks) : qpPmSingleRecSize k ≤ qpPmSingleRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [qpPmSingleRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem qpPmBatchRecs_ok (c : QpPmBatchC) (hs : qpPmBatchSize c < 2 ^ 63) :
    ∀ p ∈ qpPmBatchRecs c, Wire.RecOk qpPmBatchSchema p := by
  intro p hp
  rcases c with ⟨x, ks, e, u⟩
  simp only [qpPmBatchRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmBatchSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [qpPmSingleRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpPmBatchSchema, Wire.FVal.wt], ?_⟩
    show (qpPmSingleEnc k).length < 2 ^ 64
    rw [qpPmSingleEnc_length]
    have := qpPmSingleRepSize_mem_le ks k hk
    simp only [qpPmBatchSize] at hs
    unfold qpPmSingleRecSize at this
    omega
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [qpPmBatchSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, qpPmBatchSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem qpPmBatchFold_append (oc : Option QpPmBatchC) (a b : List (Nat × Wire.FVal)) :
    qpPmBatchFold oc (a ++ b) = qpPmBatchFold (qpPmBatchFold oc a) b := by
  simp [qpPmBatchFold, List.foldl_append]

theorem qpPmBatchFold_qpPmSingleRep (ks : List QpPmSingleC) (hk : ∀ k ∈ ks, qpPmSingleDecodeInto qpPmSingleEmpty (qpPmSingleEnc k) = some k) :
    ∀ c : QpPmBatchC, qpPmBatchFold (some c) (qpPmSingleRepF 2 ks) = some { c with msgs := c.msgs ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpPmBatchFold, qpPmSingleRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with msgs := c.msgs ++ [k] }
    simp only [qpPmBatchFold, qpPmSingleRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpPmBatchApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `ProposerMessage_ClientBatch`'s encoding back to it** (its strings valid UTF-8). -/
theorem qpPmBatchDecodeC_enc (c : QpPmBatchC) (hu : qpPmBatchUfValid c)
    (he : ∀ k ∈ c.msgs, utf8Valid k.name = true) (hi : utf8Valid c.id = true)
    (hs : qpPmBatchSize c < 2 ^ 63) :
    qpPmBatchDecodeC (qpPmBatchEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  rw [qpPmBatchDecodeC, qpPmBatchDecodeInto, qpPmBatchEnc,
    Wire.decode_encode (qpPmBatchRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.msgs, qpPmSingleDecodeInto qpPmSingleEmpty (qpPmSingleEnc k) = some k := by
    intro k hk
    have := qpPmSingleRepSize_mem_le c.msgs k hk
    simp only [qpPmBatchSize] at hs
    unfold qpPmSingleRecSize at this
    exact qpPmSingleDecodeC_enc k (hu2 k hk) (he k hk) (by omega)
  rcases c with ⟨x, ks, e, u⟩
  simp only at hi
  simp only [Option.bind_some, qpPmBatchRecs, qpPmBatchFold_append]
  have e1 : ∀ c0 : QpPmBatchC, qpPmBatchFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with sender := if x = 0 then c0.sender else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [qpPmBatchFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, qpPmBatchFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmBatchApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : QpPmBatchC, qpPmBatchFold (some c0) (lenF 3 e) =
      some { c0 with id := if e = [] then c0.id else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [qpPmBatchFold]
    · simp only [hd, ite_false, qpPmBatchFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpPmBatchApplyK, hi, ite_true]
  rw [e1, qpPmBatchFold_qpPmSingleRep ks hks, e3]
  simp only [Option.map_some, qpPmBatchEmpty, List.nil_append, qpIte0, qpIteNil]

theorem qpPmBatchStep_drop {c c' : QpPmBatchC} {num wt : Nat} {bs r : List w8}
    (h : qpPmBatchStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpPmBatchStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpPmBatchApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpPmBatch (num wt : Nat) :
    Wire.known qpPmBatchSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2) := by
  simp only [Wire.known, qpPmBatchSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpPmBatchStep_len (c : QpPmBatchC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    qpPmBatchStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpPmBatchApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpPmBatchStep
  have : Wire.known qpPmBatchSchema num 2 = true := (known_qpPmBatch num 2).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpPmBatchStep_var (c : QpPmBatchC) (num : Nat) (hn : num = 1) (bs : List w8) :
    qpPmBatchStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (qpPmBatchApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold qpPmBatchStep
  have : Wire.known qpPmBatchSchema num 0 = true := (known_qpPmBatch num 0).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpPmBatchStep_unknown (c : QpPmBatchC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2))) :
    qpPmBatchStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpPmBatchStep
  have : Wire.known qpPmBatchSchema num wt = false := by
    cases hk : Wire.known qpPmBatchSchema num wt
    · rfl
    · exact absurd ((known_qpPmBatch num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpPmSingleRepSize_append (ks : List QpPmSingleC) (k : QpPmSingleC) : qpPmSingleRepSize (ks ++ [k]) = qpPmSingleRepSize ks + qpPmSingleRecSize k := by
  simp [qpPmSingleRepSize]

theorem qpPmBatchStep_size {c c1 : QpPmBatchC} {num wt : Nat} {r r1 : List w8}
    (h : qpPmBatchStep c num wt r = some (c1, r1)) :
    qpPmBatchSize c1 + r1.length ≤ qpPmBatchSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [qpPmBatchStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        subst hn
        simp only [qpPmBatchApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [qpPmBatchSize]
        (repeat' split) <;> omega
    · rw [qpPmBatchStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [qpPmBatchApplyK] at h
          cases hd : qpPmSingleDecodeInto qpPmSingleEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpPmSingleDecodeInto_size (r0.take m).length (r0.take m) qpPmSingleEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : qpPmSingleSize qpPmSingleEmpty = 0 := by simp [qpPmSingleSize, qpPmSingleEmpty, EtcdPb.lenSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (qpPmSingleSize k') (by omega)
            simp only [qpPmBatchSize, qpPmSingleRepSize_append, qpPmSingleRecSize, List.length_drop]
            omega
        · simp only [qpPmBatchApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [qpPmBatchSize, List.length_drop]
            have := length_le_lenSize c.id
            omega
          · simp at h
  · rw [qpPmBatchStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpPmBatchSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpPmBatchDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpPmBatchC), bs.length ≤ n →
    qpPmBatchDecodeInto c bs = some c' → qpPmBatchSize c' ≤ qpPmBatchSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpPmBatchDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpPmBatchDecodeInto_nil] at h
      cases h; simp
    rw [qpPmBatchDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpPmBatchStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpPmBatchStep_size hst
        have hsuf := (qpPmBatchStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `ProposerMessage_ClientBatch` is no bigger than its bytes.** -/
theorem qpPmBatchDecodeC_size {bs : List w8} {c : QpPmBatchC} (h : qpPmBatchDecodeC bs = some c) :
    qpPmBatchSize c ≤ bs.length := by
  have := qpPmBatchDecodeInto_size bs.length bs qpPmBatchEmpty c (Nat.le_refl _) h
  simpa [qpPmBatchSize, qpPmBatchEmpty, qpPmSingleRepSize, varSize, EtcdPb.lenSize] using this

/-- The elements' unknown fields are valid. -/
def qpPmBatchSubValid (c : QpPmBatchC) : Prop := ∀ k ∈ c.msgs, qpPmSingleUfValid k

theorem qpPmBatchApplyK_valid {c c1 : QpPmBatchC} {p : Nat × Wire.FVal} (hc : qpPmBatchSubValid c)
    (h : qpPmBatchApplyK c p = some c1) : qpPmBatchSubValid c1 := by
  unfold qpPmBatchApplyK at h
  split at h
  · cases h; exact hc
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact (qpPmSingleDecodeC_valid hd).1
  · split at h
    · cases h; exact hc
    · cases h
  · cases h; exact hc

theorem qpPmBatchFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpPmBatchC), qpPmBatchSubValid c →
    qpPmBatchFold (some c) ks = some c' → qpPmBatchSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpPmBatchFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpPmBatchFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpPmBatchApplyK c p with
    | none =>
      rw [h1] at h
      have := qpPmBatchFold_none ks
      simp only [qpPmBatchFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpPmBatchApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem qpPmBatchDecodeC_valid {bs : List w8} {c : QpPmBatchC} (h : qpPmBatchDecodeC bs = some c) :
    qpPmBatchUfValid c := by
  unfold qpPmBatchDecodeC qpPmBatchDecodeInto at h
  cases hd : Wire.decode qpPmBatchSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpPmBatchFold (some qpPmBatchEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpPmBatchFold_valid p.1 qpPmBatchEmpty c' (by simp [qpPmBatchSubValid, qpPmBatchEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [qpPmBatchEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end QpxPb
end EtcdGrove
end Perennial
