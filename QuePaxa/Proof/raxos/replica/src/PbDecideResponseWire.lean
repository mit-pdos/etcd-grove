/-
**The wire format of a `raxos.replica.src.DecideResponse`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2; from
`Decisions`' files (`PbDecisionsWire.lean`), the repeated message field's elements
`DecideResponse_ClientBatch`s, `PbDecideResponse_ClientBatchWire.lean`): `client_batches`.

`replica/src/consensus.proto` (proto3): `repeated ClientBatch client_batches = 1;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone). The content
holds the elements' contents in order (`batches`). A content marshals iff every element does (its `Id` and its messages UTF-8).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatchWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

/-- **A `DecideResponse`'s wire content**: the elements' contents in order, and the unknown fields' bytes. -/
structure QpDecRespC where
  batches : List QpDrBatchC
  uf : List w8

/-! ### A repeated `DecideResponse_ClientBatch` field (`qpDrBatchRep*`, as `Decisions`' `qpDecSlotRep*`) -/

/-- A repeated `DecideResponse_ClientBatch` field numbered `num`: one record per element, in order. -/
def qpDrBatchRepF (num : Nat) (ks : List QpDrBatchC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (qpDrBatchEnc k))

/-- One element's record size. -/
def qpDrBatchRecSize (k : QpDrBatchC) : Nat := 1 + varintSize (qpDrBatchSize k) + qpDrBatchSize k

/-- A repeated `DecideResponse_ClientBatch` field's size (a small field number: a one-byte tag). -/
def qpDrBatchRepSize (ks : List QpDrBatchC) : Nat := (ks.map qpDrBatchRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def qpDrBatchRec (num : Nat) (k : QpDrBatchC) : List w8 := Wire.tag num 2 ++ (varintEnc (qpDrBatchSize k) ++ qpDrBatchEnc k)

theorem encFields_qpDrBatchRepF (num : Nat) (ks : List QpDrBatchC) :
    Wire.encFields (qpDrBatchRepF num ks) = ks.flatMap (qpDrBatchRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [qpDrBatchRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      qpDrBatchRec, qpDrBatchEnc_length]

theorem qpDrBatchRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : QpDrBatchC) : (qpDrBatchRec num k).length = qpDrBatchRecSize k := by
  simp [qpDrBatchRec, qpDrBatchRecSize, Wire.tag_length_small _ _ h, qpDrBatchEnc_length, varintSize]
  omega

theorem flatMap_qpDrBatchRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List QpDrBatchC) :
    (ks.flatMap (qpDrBatchRec num)).length = qpDrBatchRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, qpDrBatchRec_length num h, qpDrBatchRepSize, List.map_cons,
      List.sum_cons]

theorem qpDrBatchRepSize_take_succ (ks : List QpDrBatchC) (j : Nat) (k : QpDrBatchC) (hk : ks[j]? = some k) :
    qpDrBatchRepSize (ks.take (j + 1)) = qpDrBatchRepSize (ks.take j) + qpDrBatchRecSize k := by
  unfold qpDrBatchRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_qpDrBatchRec_take_succ (num : Nat) (ks : List QpDrBatchC) (j : Nat) (k : QpDrBatchC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (qpDrBatchRec num) = (ks.take j).flatMap (qpDrBatchRec num) ++ qpDrBatchRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `DecideResponse`.** -/
def qpDecRespSize (c : QpDecRespC) : Nat := qpDrBatchRepSize c.batches + c.uf.length

def qpDecRespRecs (c : QpDecRespC) : List (Nat × Wire.FVal) := qpDrBatchRepF 1 c.batches

/-- **The bytes protobuf-go writes for a `DecideResponse` holding `c`.** -/
def qpDecRespEnc (c : QpDecRespC) : List w8 := Wire.encode (qpDecRespRecs c) c.uf

theorem qpDecRespEnc_length (c : QpDecRespC) : (qpDecRespEnc c).length = qpDecRespSize c := by
  unfold qpDecRespEnc qpDecRespRecs qpDecRespSize
  simp only [Wire.encode_length, List.length_append, encFields_qpDrBatchRepF,
    flatMap_qpDrBatchRec_length 1 (by decide)]

/-- **`qpDecRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpDecRespEnc_unfold (c : QpDecRespC) :
    qpDecRespEnc c = c.batches.flatMap (qpDrBatchRec 1) ++ c.uf := by
  unfold qpDecRespEnc qpDecRespRecs Wire.encode
  rw [encFields_qpDrBatchRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes decoded into
a new element, appended), or `none` where the element's bytes do not decode. -/
def qpDecRespApplyK (c : QpDecRespC) (p : Nat × Wire.FVal) : Option QpDecRespC :=
  match p with
  | (1, .len bs) => (qpDrBatchDecodeInto qpDrBatchEmpty bs).map fun k => { c with batches := c.batches ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpDecRespFold (oc : Option QpDecRespC) (ks : List (Nat × Wire.FVal)) : Option QpDecRespC :=
  ks.foldl (fun oc p => oc.bind (qpDecRespApplyK · p)) oc

/-- **`bs` decoded into a `DecideResponse` holding `c`** (merging), or `none` where it errs. -/
def qpDecRespDecodeInto (c : QpDecRespC) (bs : List w8) : Option QpDecRespC :=
  (Wire.decode qpDecRespSchema bs).bind fun p =>
    (qpDecRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpDecRespEmpty : QpDecRespC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `DecideResponse`.** -/
def qpDecRespDecodeC (bs : List w8) : Option QpDecRespC := qpDecRespDecodeInto qpDecRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpDecRespStep (c : QpDecRespC) (num wt : Nat) (bs : List w8) : Option (QpDecRespC × List w8) :=
  if Wire.known qpDecRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpDecRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpDecRespFold_none (ks : List (Nat × Wire.FVal)) : qpDecRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpDecRespFold] using ih

theorem qpDecRespApplyK_uf {c c' : QpDecRespC} {p : Nat × Wire.FVal} (h : qpDecRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold qpDecRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem qpDecRespApplyK_setuf (c : QpDecRespC) (u : List w8) (p : Nat × Wire.FVal) :
    qpDecRespApplyK { c with uf := u } p = (qpDecRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpDecRespApplyK
  split
  · cases qpDrBatchDecodeInto _ _ <;> rfl
  · rfl

theorem qpDecRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpDecRespC) (u : List w8),
    qpDecRespFold (some { c with uf := u }) ks = (qpDecRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpDecRespFold, List.foldl_cons, Option.bind_some]
    rw [qpDecRespApplyK_setuf]
    cases h : qpDecRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpDecRespApplyK · p)) none ks = none := qpDecRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpDecRespFold] at this
      exact this

theorem qpDecRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDecRespC),
    qpDecRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [qpDecRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [qpDecRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDecRespApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDecRespFold_none ks
      simp only [qpDecRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, qpDecRespApplyK_uf h1]

theorem qpDecRespDecodeInto_nil (c : QpDecRespC) : qpDecRespDecodeInto c [] = some c := by
  simp [qpDecRespDecodeInto, Wire.decode_nil, qpDecRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpDecRespDecodeInto_step (c : QpDecRespC) (bs : List w8) (hne : bs ≠ []) :
    qpDecRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpDecRespStep c num wt r with
          | none => none
          | some (c', r') => qpDecRespDecodeInto c' r' := by
  unfold qpDecRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpDecRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpDecRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpDecRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDecRespFold, List.foldl_cons, ha]
            have := qpDecRespFold_none p.1
            simp only [qpDecRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpDecRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDecRespFold, List.foldl_cons, ha]
            have hu := qpDecRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpDecRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpDecRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpDecRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpDecRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpDecRespUfValid (c : QpDecRespC) : Prop :=
  ufWire qpDecRespSchema c.uf ∧ (∀ k ∈ c.batches, qpDrBatchUfValid k)

theorem qpDrBatchRepSize_mem_le (ks : List QpDrBatchC) (k : QpDrBatchC) (hk : k ∈ ks) : qpDrBatchRecSize k ≤ qpDrBatchRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [qpDrBatchRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem qpDecRespRecs_ok (c : QpDecRespC) (hs : qpDecRespSize c < 2 ^ 63) :
    ∀ p ∈ qpDecRespRecs c, Wire.RecOk qpDecRespSchema p := by
  intro p hp
  rcases c with ⟨ks, u⟩
  simp only [qpDecRespRecs, qpDrBatchRepF, List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  refine ⟨by simp, by simp, by simp [Wire.known, qpDecRespSchema, Wire.FVal.wt], ?_⟩
  show (qpDrBatchEnc k).length < 2 ^ 64
  rw [qpDrBatchEnc_length]
  have := qpDrBatchRepSize_mem_le ks k hk
  simp only [qpDecRespSize] at hs
  unfold qpDrBatchRecSize at this
  omega

theorem qpDecRespFold_append (oc : Option QpDecRespC) (a b : List (Nat × Wire.FVal)) :
    qpDecRespFold oc (a ++ b) = qpDecRespFold (qpDecRespFold oc a) b := by
  simp [qpDecRespFold, List.foldl_append]

theorem qpDecRespFold_qpDrBatchRep (ks : List QpDrBatchC) (hk : ∀ k ∈ ks, qpDrBatchDecodeInto qpDrBatchEmpty (qpDrBatchEnc k) = some k) :
    ∀ c : QpDecRespC, qpDecRespFold (some c) (qpDrBatchRepF 1 ks) = some { c with batches := c.batches ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpDecRespFold, qpDrBatchRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with batches := c.batches ++ [k] }
    simp only [qpDecRespFold, qpDrBatchRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpDecRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `DecideResponse`'s encoding back to it** (every element's `Id` and messages valid UTF-8). -/
theorem qpDecRespDecodeC_enc (c : QpDecRespC) (hu : qpDecRespUfValid c)
    (he : ∀ k ∈ c.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
      ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true) (hs : qpDecRespSize c < 2 ^ 63) :
    qpDecRespDecodeC (qpDecRespEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  rw [qpDecRespDecodeC, qpDecRespDecodeInto, qpDecRespEnc,
    Wire.decode_encode (qpDecRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.batches, qpDrBatchDecodeInto qpDrBatchEmpty (qpDrBatchEnc k) = some k := by
    intro k hk
    have := qpDrBatchRepSize_mem_le c.batches k hk
    simp only [qpDecRespSize] at hs
    unfold qpDrBatchRecSize at this
    exact qpDrBatchDecodeC_enc k (hu2 k hk) (he k hk).2 (he k hk).1 (by omega)
  rcases c with ⟨ks, u⟩
  simp only [Option.bind_some, qpDecRespRecs]
  rw [qpDecRespFold_qpDrBatchRep ks hks]
  simp only [Option.map_some, Option.some.injEq, qpDecRespEmpty, List.nil_append]

theorem qpDecRespStep_drop {c c' : QpDecRespC} {num wt : Nat} {bs r : List w8}
    (h : qpDecRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpDecRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpDecRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpDecResp (num wt : Nat) :
    Wire.known qpDecRespSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, qpDecRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpDecRespStep_len (c : QpDecRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    qpDecRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpDecRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpDecRespStep
  have : Wire.known qpDecRespSchema num 2 = true := (known_qpDecResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpDecRespStep_unknown (c : QpDecRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    qpDecRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpDecRespStep
  have : Wire.known qpDecRespSchema num wt = false := by
    cases hk : Wire.known qpDecRespSchema num wt
    · rfl
    · exact absurd ((known_qpDecResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpDrBatchRepSize_append (ks : List QpDrBatchC) (k : QpDrBatchC) : qpDrBatchRepSize (ks ++ [k]) = qpDrBatchRepSize ks + qpDrBatchRecSize k := by
  simp [qpDrBatchRepSize]

theorem qpDecRespStep_size {c c1 : QpDecRespC} {num wt : Nat} {r r1 : List w8}
    (h : qpDecRespStep c num wt r = some (c1, r1)) :
    qpDecRespSize c1 + r1.length ≤ qpDecRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [qpDecRespStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [qpDecRespApplyK] at h
      cases hd : qpDrBatchDecodeInto qpDrBatchEmpty (r0.take m) with
      | none => simp [hd] at h
      | some k' =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := qpDrBatchDecodeInto_size (r0.take m).length (r0.take m) qpDrBatchEmpty k' (Nat.le_refl _) hd
        rw [hbl] at h1
        have hE : qpDrBatchSize qpDrBatchEmpty = 0 := by simp [qpDrBatchSize, qpDrBatchEmpty, varSize, qpDrSingleRepSize, EtcdPb.lenSize]
        rw [hE] at h1
        have h2 := varintSize_mono m (qpDrBatchSize k') (by omega)
        simp only [qpDecRespSize, qpDrBatchRepSize_append, qpDrBatchRecSize, List.length_drop]
        omega
  · rw [qpDecRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpDecRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpDecRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpDecRespC), bs.length ≤ n →
    qpDecRespDecodeInto c bs = some c' → qpDecRespSize c' ≤ qpDecRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpDecRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpDecRespDecodeInto_nil] at h
      cases h; simp
    rw [qpDecRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpDecRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpDecRespStep_size hst
        have hsuf := (qpDecRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DecideResponse` is no bigger than its bytes.** -/
theorem qpDecRespDecodeC_size {bs : List w8} {c : QpDecRespC} (h : qpDecRespDecodeC bs = some c) :
    qpDecRespSize c ≤ bs.length := by
  have := qpDecRespDecodeInto_size bs.length bs qpDecRespEmpty c (Nat.le_refl _) h
  simpa [qpDecRespSize, qpDecRespEmpty, qpDrBatchRepSize] using this

/-- The elements' unknown fields are valid. -/
def qpDecRespSubValid (c : QpDecRespC) : Prop := ∀ k ∈ c.batches, qpDrBatchUfValid k

theorem qpDecRespApplyK_valid {c c1 : QpDecRespC} {p : Nat × Wire.FVal} (hc : qpDecRespSubValid c)
    (h : qpDecRespApplyK c p = some c1) : qpDecRespSubValid c1 := by
  unfold qpDecRespApplyK at h
  split at h
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact qpDrBatchDecodeC_valid hd
  · cases h; exact hc

theorem qpDecRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDecRespC), qpDecRespSubValid c →
    qpDecRespFold (some c) ks = some c' → qpDecRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpDecRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpDecRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDecRespApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDecRespFold_none ks
      simp only [qpDecRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpDecRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem qpDecRespDecodeC_valid {bs : List w8} {c : QpDecRespC} (h : qpDecRespDecodeC bs = some c) :
    qpDecRespUfValid c := by
  unfold qpDecRespDecodeC qpDecRespDecodeInto at h
  cases hd : Wire.decode qpDecRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpDecRespFold (some qpDecRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpDecRespFold_valid p.1 qpDecRespEmpty c' (by simp [qpDecRespSubValid, qpDecRespEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [qpDecRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end QpxPb
end EtcdGrove
end Perennial
