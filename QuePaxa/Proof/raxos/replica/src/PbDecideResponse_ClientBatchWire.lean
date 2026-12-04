/-
**The wire format of a `raxos.replica.src.DecideResponse_ClientBatch`** (#37 S4 QuePaxa, 2026-12-04,
pb37-h-qpx; `PbDecisionsWire.lean`'s repeated message field (its elements `SingleMessage`s,
`PbDecideResponse_ClientBatch_SingleMessageWire.lean`) between an `int64` (as `PbDecisions_DecidedSlotWire.lean`'s)
and a `string` (as `PbAuthRoleAddRequestWire.lean`'s)): `sender`, `messages`, `id`.

`replica/src/consensus.proto` (proto3), `DecideResponse`'s nested
`message ClientBatch { int64 sender = 1; repeated SingleMessage messages = 2; string id = 3; }`
(`client.ClientBatch`'s fields, `PbClientBatchWire.lean`, in another message type).

A content marshals iff its `id` and every element's string are valid UTF-8 (protobuf-go's checks on both sides).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessageWire
public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlotWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb
open models_lab.pbcodec (utf8Valid)

/-- **A `DecideResponse_ClientBatch`'s wire content**: `sender`, the elements' contents in order, `id`, and the
unknown fields' bytes. -/
structure QpDrBatchC where
  sender : w64
  msgs : List QpDrSingleC
  id : List w8
  uf : List w8

/-! ### A repeated `DecideResponse_ClientBatch_SingleMessage` field (`qpDrSingleRep*`, as `LeaseLeasesResponse`'s `leaseStatusRep*`) -/

/-- A repeated `DecideResponse_ClientBatch_SingleMessage` field numbered `num`: one record per element, in order. -/
def qpDrSingleRepF (num : Nat) (ks : List QpDrSingleC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (qpDrSingleEnc k))

/-- One element's record size. -/
def qpDrSingleRecSize (k : QpDrSingleC) : Nat := 1 + varintSize (qpDrSingleSize k) + qpDrSingleSize k

/-- A repeated `DecideResponse_ClientBatch_SingleMessage` field's size (a small field number: a one-byte tag). -/
def qpDrSingleRepSize (ks : List QpDrSingleC) : Nat := (ks.map qpDrSingleRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def qpDrSingleRec (num : Nat) (k : QpDrSingleC) : List w8 := Wire.tag num 2 ++ (varintEnc (qpDrSingleSize k) ++ qpDrSingleEnc k)

theorem encFields_qpDrSingleRepF (num : Nat) (ks : List QpDrSingleC) :
    Wire.encFields (qpDrSingleRepF num ks) = ks.flatMap (qpDrSingleRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [qpDrSingleRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      qpDrSingleRec, qpDrSingleEnc_length]

theorem qpDrSingleRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : QpDrSingleC) : (qpDrSingleRec num k).length = qpDrSingleRecSize k := by
  simp [qpDrSingleRec, qpDrSingleRecSize, Wire.tag_length_small _ _ h, qpDrSingleEnc_length, varintSize]
  omega

theorem flatMap_qpDrSingleRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List QpDrSingleC) :
    (ks.flatMap (qpDrSingleRec num)).length = qpDrSingleRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, qpDrSingleRec_length num h, qpDrSingleRepSize, List.map_cons,
      List.sum_cons]

theorem qpDrSingleRepSize_take_succ (ks : List QpDrSingleC) (j : Nat) (k : QpDrSingleC) (hk : ks[j]? = some k) :
    qpDrSingleRepSize (ks.take (j + 1)) = qpDrSingleRepSize (ks.take j) + qpDrSingleRecSize k := by
  unfold qpDrSingleRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_qpDrSingleRec_take_succ (num : Nat) (ks : List QpDrSingleC) (j : Nat) (k : QpDrSingleC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (qpDrSingleRec num) = (ks.take j).flatMap (qpDrSingleRec num) ++ qpDrSingleRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `DecideResponse_ClientBatch`.** -/
def qpDrBatchSize (c : QpDrBatchC) : Nat :=
  varSize c.sender + qpDrSingleRepSize c.msgs + EtcdPb.lenSize c.id + c.uf.length

def qpDrBatchRecs (c : QpDrBatchC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.sender) ++ qpDrSingleRepF 2 c.msgs ++ lenF 3 c.id

/-- **The bytes protobuf-go writes for a `DecideResponse_ClientBatch` holding `c`.** -/
def qpDrBatchEnc (c : QpDrBatchC) : List w8 := Wire.encode (qpDrBatchRecs c) c.uf

theorem qpDrBatchEnc_length (c : QpDrBatchC) : (qpDrBatchEnc c).length = qpDrBatchSize c := by
  unfold qpDrBatchEnc qpDrBatchRecs qpDrBatchSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_qpDrSingleRepF,
    flatMap_qpDrSingleRec_length 2 (by decide)]
  rw [varF_length_w64 1 (by decide), lenF_length 3 (by decide)]

/-- **`qpDrBatchEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpDrBatchEnc_unfold (c : QpDrBatchC) :
    qpDrBatchEnc c =
      (if c.sender = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.sender)) ++
      c.msgs.flatMap (qpDrSingleRec 2) ++
      (if c.id = [] then [] else Wire.tag 3 2 ++ (varintEnc c.id.length ++ c.id)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 3 c.id) =
      (if c.id = [] then [] else Wire.tag 3 2 ++ (varintEnc c.id.length ++ c.id)) := by
    unfold lenF
    by_cases hd : c.id = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold qpDrBatchEnc qpDrBatchRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, encFields_varF_w64, encFields_qpDrSingleRepF, h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes decoded into
a new element, appended), or `none` where the element's bytes do not decode. -/
def qpDrBatchApplyK (c : QpDrBatchC) (p : Nat × Wire.FVal) : Option QpDrBatchC :=
  match p with
  | (1, .varint n) => some { c with sender := BitVec.ofNat 64 n }
  | (2, .len bs) => (qpDrSingleDecodeInto qpDrSingleEmpty bs).map fun k => { c with msgs := c.msgs ++ [k] }
  | (3, .len bs) => if utf8Valid bs then some { c with id := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpDrBatchFold (oc : Option QpDrBatchC) (ks : List (Nat × Wire.FVal)) : Option QpDrBatchC :=
  ks.foldl (fun oc p => oc.bind (qpDrBatchApplyK · p)) oc

/-- **`bs` decoded into a `DecideResponse_ClientBatch` holding `c`** (merging), or `none` where it errs. -/
def qpDrBatchDecodeInto (c : QpDrBatchC) (bs : List w8) : Option QpDrBatchC :=
  (Wire.decode qpDrBatchSchema bs).bind fun p =>
    (qpDrBatchFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpDrBatchEmpty : QpDrBatchC := ⟨0, [], [], []⟩

/-- **`proto.Unmarshal` into a `DecideResponse_ClientBatch`.** -/
def qpDrBatchDecodeC (bs : List w8) : Option QpDrBatchC := qpDrBatchDecodeInto qpDrBatchEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpDrBatchStep (c : QpDrBatchC) (num wt : Nat) (bs : List w8) : Option (QpDrBatchC × List w8) :=
  if Wire.known qpDrBatchSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpDrBatchApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpDrBatchFold_none (ks : List (Nat × Wire.FVal)) : qpDrBatchFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpDrBatchFold] using ih

theorem qpDrBatchApplyK_uf {c c' : QpDrBatchC} {p : Nat × Wire.FVal} (h : qpDrBatchApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold qpDrBatchApplyK at h
  split at h <;> (try split at h) <;>
    first | (cases h; rfl) | cases h | (simp at h; obtain ⟨a, -, rfl⟩ := h; rfl)

theorem qpDrBatchApplyK_setuf (c : QpDrBatchC) (u : List w8) (p : Nat × Wire.FVal) :
    qpDrBatchApplyK { c with uf := u } p = (qpDrBatchApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpDrBatchApplyK
  split <;> (try split) <;> first | rfl | (cases qpDrSingleDecodeInto _ _ <;> rfl)

theorem qpDrBatchFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpDrBatchC) (u : List w8),
    qpDrBatchFold (some { c with uf := u }) ks = (qpDrBatchFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpDrBatchFold, List.foldl_cons, Option.bind_some]
    rw [qpDrBatchApplyK_setuf]
    cases h : qpDrBatchApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpDrBatchApplyK · p)) none ks = none := qpDrBatchFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpDrBatchFold] at this
      exact this

theorem qpDrBatchFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDrBatchC),
    qpDrBatchFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [qpDrBatchFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [qpDrBatchFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDrBatchApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDrBatchFold_none ks
      simp only [qpDrBatchFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, qpDrBatchApplyK_uf h1]

theorem qpDrBatchDecodeInto_nil (c : QpDrBatchC) : qpDrBatchDecodeInto c [] = some c := by
  simp [qpDrBatchDecodeInto, Wire.decode_nil, qpDrBatchFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpDrBatchDecodeInto_step (c : QpDrBatchC) (bs : List w8) (hne : bs ≠ []) :
    qpDrBatchDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpDrBatchStep c num wt r with
          | none => none
          | some (c', r') => qpDrBatchDecodeInto c' r' := by
  unfold qpDrBatchDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpDrBatchStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpDrBatchApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpDrBatchSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDrBatchFold, List.foldl_cons, ha]
            have := qpDrBatchFold_none p.1
            simp only [qpDrBatchFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpDrBatchSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDrBatchFold, List.foldl_cons, ha]
            have hu := qpDrBatchApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpDrBatchApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpDrBatchSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpDrBatchFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpDrBatchFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpDrBatchUfValid (c : QpDrBatchC) : Prop :=
  ufWire qpDrBatchSchema c.uf ∧ (∀ k ∈ c.msgs, qpDrSingleUfValid k)

theorem qpDrSingleRepSize_mem_le (ks : List QpDrSingleC) (k : QpDrSingleC) (hk : k ∈ ks) : qpDrSingleRecSize k ≤ qpDrSingleRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [qpDrSingleRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem qpDrBatchRecs_ok (c : QpDrBatchC) (hs : qpDrBatchSize c < 2 ^ 63) :
    ∀ p ∈ qpDrBatchRecs c, Wire.RecOk qpDrBatchSchema p := by
  intro p hp
  rcases c with ⟨x, ks, e, u⟩
  simp only [qpDrBatchRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, qpDrBatchSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [qpDrSingleRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, qpDrBatchSchema, Wire.FVal.wt], ?_⟩
    show (qpDrSingleEnc k).length < 2 ^ 64
    rw [qpDrSingleEnc_length]
    have := qpDrSingleRepSize_mem_le ks k hk
    simp only [qpDrBatchSize] at hs
    unfold qpDrSingleRecSize at this
    omega
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [qpDrBatchSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, qpDrBatchSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem qpDrBatchFold_append (oc : Option QpDrBatchC) (a b : List (Nat × Wire.FVal)) :
    qpDrBatchFold oc (a ++ b) = qpDrBatchFold (qpDrBatchFold oc a) b := by
  simp [qpDrBatchFold, List.foldl_append]

theorem qpDrBatchFold_qpDrSingleRep (ks : List QpDrSingleC) (hk : ∀ k ∈ ks, qpDrSingleDecodeInto qpDrSingleEmpty (qpDrSingleEnc k) = some k) :
    ∀ c : QpDrBatchC, qpDrBatchFold (some c) (qpDrSingleRepF 2 ks) = some { c with msgs := c.msgs ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpDrBatchFold, qpDrSingleRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with msgs := c.msgs ++ [k] }
    simp only [qpDrBatchFold, qpDrSingleRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpDrBatchApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `DecideResponse_ClientBatch`'s encoding back to it** (its strings valid UTF-8). -/
theorem qpDrBatchDecodeC_enc (c : QpDrBatchC) (hu : qpDrBatchUfValid c)
    (he : ∀ k ∈ c.msgs, utf8Valid k.name = true) (hi : utf8Valid c.id = true)
    (hs : qpDrBatchSize c < 2 ^ 63) :
    qpDrBatchDecodeC (qpDrBatchEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  rw [qpDrBatchDecodeC, qpDrBatchDecodeInto, qpDrBatchEnc,
    Wire.decode_encode (qpDrBatchRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.msgs, qpDrSingleDecodeInto qpDrSingleEmpty (qpDrSingleEnc k) = some k := by
    intro k hk
    have := qpDrSingleRepSize_mem_le c.msgs k hk
    simp only [qpDrBatchSize] at hs
    unfold qpDrSingleRecSize at this
    exact qpDrSingleDecodeC_enc k (hu2 k hk) (he k hk) (by omega)
  rcases c with ⟨x, ks, e, u⟩
  simp only at hi
  simp only [Option.bind_some, qpDrBatchRecs, qpDrBatchFold_append]
  have e1 : ∀ c0 : QpDrBatchC, qpDrBatchFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with sender := if x = 0 then c0.sender else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [qpDrBatchFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, qpDrBatchFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpDrBatchApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : QpDrBatchC, qpDrBatchFold (some c0) (lenF 3 e) =
      some { c0 with id := if e = [] then c0.id else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [qpDrBatchFold]
    · simp only [hd, ite_false, qpDrBatchFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        qpDrBatchApplyK, hi, ite_true]
  rw [e1, qpDrBatchFold_qpDrSingleRep ks hks, e3]
  simp only [Option.map_some, qpDrBatchEmpty, List.nil_append, qpIte0, qpIteNil]

theorem qpDrBatchStep_drop {c c' : QpDrBatchC} {num wt : Nat} {bs r : List w8}
    (h : qpDrBatchStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpDrBatchStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpDrBatchApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpDrBatch (num wt : Nat) :
    Wire.known qpDrBatchSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2) := by
  simp only [Wire.known, qpDrBatchSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpDrBatchStep_len (c : QpDrBatchC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    qpDrBatchStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpDrBatchApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpDrBatchStep
  have : Wire.known qpDrBatchSchema num 2 = true := (known_qpDrBatch num 2).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpDrBatchStep_var (c : QpDrBatchC) (num : Nat) (hn : num = 1) (bs : List w8) :
    qpDrBatchStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (qpDrBatchApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold qpDrBatchStep
  have : Wire.known qpDrBatchSchema num 0 = true := (known_qpDrBatch num 0).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem qpDrBatchStep_unknown (c : QpDrBatchC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2))) :
    qpDrBatchStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpDrBatchStep
  have : Wire.known qpDrBatchSchema num wt = false := by
    cases hk : Wire.known qpDrBatchSchema num wt
    · rfl
    · exact absurd ((known_qpDrBatch num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpDrSingleRepSize_append (ks : List QpDrSingleC) (k : QpDrSingleC) : qpDrSingleRepSize (ks ++ [k]) = qpDrSingleRepSize ks + qpDrSingleRecSize k := by
  simp [qpDrSingleRepSize]

theorem qpDrBatchStep_size {c c1 : QpDrBatchC} {num wt : Nat} {r r1 : List w8}
    (h : qpDrBatchStep c num wt r = some (c1, r1)) :
    qpDrBatchSize c1 + r1.length ≤ qpDrBatchSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [qpDrBatchStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        subst hn
        simp only [qpDrBatchApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [qpDrBatchSize]
        (repeat' split) <;> omega
    · rw [qpDrBatchStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [qpDrBatchApplyK] at h
          cases hd : qpDrSingleDecodeInto qpDrSingleEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := qpDrSingleDecodeInto_size (r0.take m).length (r0.take m) qpDrSingleEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : qpDrSingleSize qpDrSingleEmpty = 0 := by simp [qpDrSingleSize, qpDrSingleEmpty, EtcdPb.lenSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (qpDrSingleSize k') (by omega)
            simp only [qpDrBatchSize, qpDrSingleRepSize_append, qpDrSingleRecSize, List.length_drop]
            omega
        · simp only [qpDrBatchApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [qpDrBatchSize, List.length_drop]
            have := length_le_lenSize c.id
            omega
          · simp at h
  · rw [qpDrBatchStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpDrBatchSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpDrBatchDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpDrBatchC), bs.length ≤ n →
    qpDrBatchDecodeInto c bs = some c' → qpDrBatchSize c' ≤ qpDrBatchSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpDrBatchDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpDrBatchDecodeInto_nil] at h
      cases h; simp
    rw [qpDrBatchDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpDrBatchStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpDrBatchStep_size hst
        have hsuf := (qpDrBatchStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DecideResponse_ClientBatch` is no bigger than its bytes.** -/
theorem qpDrBatchDecodeC_size {bs : List w8} {c : QpDrBatchC} (h : qpDrBatchDecodeC bs = some c) :
    qpDrBatchSize c ≤ bs.length := by
  have := qpDrBatchDecodeInto_size bs.length bs qpDrBatchEmpty c (Nat.le_refl _) h
  simpa [qpDrBatchSize, qpDrBatchEmpty, qpDrSingleRepSize, varSize, EtcdPb.lenSize] using this

/-- The elements' unknown fields are valid. -/
def qpDrBatchSubValid (c : QpDrBatchC) : Prop := ∀ k ∈ c.msgs, qpDrSingleUfValid k

theorem qpDrBatchApplyK_valid {c c1 : QpDrBatchC} {p : Nat × Wire.FVal} (hc : qpDrBatchSubValid c)
    (h : qpDrBatchApplyK c p = some c1) : qpDrBatchSubValid c1 := by
  unfold qpDrBatchApplyK at h
  split at h
  · cases h; exact hc
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact (qpDrSingleDecodeC_valid hd).1
  · split at h
    · cases h; exact hc
    · cases h
  · cases h; exact hc

theorem qpDrBatchFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDrBatchC), qpDrBatchSubValid c →
    qpDrBatchFold (some c) ks = some c' → qpDrBatchSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpDrBatchFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpDrBatchFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDrBatchApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDrBatchFold_none ks
      simp only [qpDrBatchFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpDrBatchApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem qpDrBatchDecodeC_valid {bs : List w8} {c : QpDrBatchC} (h : qpDrBatchDecodeC bs = some c) :
    qpDrBatchUfValid c := by
  unfold qpDrBatchDecodeC qpDrBatchDecodeInto at h
  cases hd : Wire.decode qpDrBatchSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpDrBatchFold (some qpDrBatchEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpDrBatchFold_valid p.1 qpDrBatchEmpty c' (by simp [qpDrBatchSubValid, qpDrBatchEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [qpDrBatchEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end QpxPb
end EtcdGrove
end Perennial
