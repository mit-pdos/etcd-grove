/-
**The wire format of a `raxos.replica.src.Decisions`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx; from
`etcdserverpb.LeaseLeasesResponse`'s files without its `Header`, the repeated message field's elements
`Decisions_DecidedSlot`s, `PbDecisions_DecidedSlotWire.lean`): `decidedSlots`.

`replica/src/consensus.proto` (proto3): `repeated DecidedSlot decidedSlots = 5;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone). The content
holds the elements' contents in order (`slots`). A content marshals iff every element does (its `ids` UTF-8).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlotWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace QpxPb
open EtcdPb QpxPb

/-- **A `Decisions`'s wire content**: the elements' contents in order, and the unknown fields' bytes. -/
structure QpDecsC where
  slots : List QpDecSlotC
  uf : List w8

/-! ### A repeated `Decisions_DecidedSlot` field (`qpDecSlotRep*`, as `LeaseLeasesResponse`'s `leaseStatusRep*`) -/

/-- A repeated `Decisions_DecidedSlot` field numbered `num`: one record per element, in order. -/
def qpDecSlotRepF (num : Nat) (ks : List QpDecSlotC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (qpDecSlotEnc k))

/-- One element's record size. -/
def qpDecSlotRecSize (k : QpDecSlotC) : Nat := 1 + varintSize (qpDecSlotSize k) + qpDecSlotSize k

/-- A repeated `Decisions_DecidedSlot` field's size (a small field number: a one-byte tag). -/
def qpDecSlotRepSize (ks : List QpDecSlotC) : Nat := (ks.map qpDecSlotRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def qpDecSlotRec (num : Nat) (k : QpDecSlotC) : List w8 := Wire.tag num 2 ++ (varintEnc (qpDecSlotSize k) ++ qpDecSlotEnc k)

theorem encFields_qpDecSlotRepF (num : Nat) (ks : List QpDecSlotC) :
    Wire.encFields (qpDecSlotRepF num ks) = ks.flatMap (qpDecSlotRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [qpDecSlotRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      qpDecSlotRec, qpDecSlotEnc_length]

theorem qpDecSlotRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : QpDecSlotC) : (qpDecSlotRec num k).length = qpDecSlotRecSize k := by
  simp [qpDecSlotRec, qpDecSlotRecSize, Wire.tag_length_small _ _ h, qpDecSlotEnc_length, varintSize]
  omega

theorem flatMap_qpDecSlotRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List QpDecSlotC) :
    (ks.flatMap (qpDecSlotRec num)).length = qpDecSlotRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, qpDecSlotRec_length num h, qpDecSlotRepSize, List.map_cons,
      List.sum_cons]

theorem qpDecSlotRepSize_take_succ (ks : List QpDecSlotC) (j : Nat) (k : QpDecSlotC) (hk : ks[j]? = some k) :
    qpDecSlotRepSize (ks.take (j + 1)) = qpDecSlotRepSize (ks.take j) + qpDecSlotRecSize k := by
  unfold qpDecSlotRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_qpDecSlotRec_take_succ (num : Nat) (ks : List QpDecSlotC) (j : Nat) (k : QpDecSlotC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (qpDecSlotRec num) = (ks.take j).flatMap (qpDecSlotRec num) ++ qpDecSlotRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `Decisions`.** -/
def qpDecsSize (c : QpDecsC) : Nat := qpDecSlotRepSize c.slots + c.uf.length

def qpDecsRecs (c : QpDecsC) : List (Nat × Wire.FVal) := qpDecSlotRepF 5 c.slots

/-- **The bytes protobuf-go writes for a `Decisions` holding `c`.** -/
def qpDecsEnc (c : QpDecsC) : List w8 := Wire.encode (qpDecsRecs c) c.uf

theorem qpDecsEnc_length (c : QpDecsC) : (qpDecsEnc c).length = qpDecsSize c := by
  unfold qpDecsEnc qpDecsRecs qpDecsSize
  simp only [Wire.encode_length, List.length_append, encFields_qpDecSlotRepF,
    flatMap_qpDecSlotRec_length 5 (by decide)]

/-- **`qpDecsEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpDecsEnc_unfold (c : QpDecsC) :
    qpDecsEnc c = c.slots.flatMap (qpDecSlotRec 5) ++ c.uf := by
  unfold qpDecsEnc qpDecsRecs Wire.encode
  rw [encFields_qpDecSlotRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes decoded into
a new element, appended), or `none` where the element's bytes do not decode. -/
def qpDecsApplyK (c : QpDecsC) (p : Nat × Wire.FVal) : Option QpDecsC :=
  match p with
  | (5, .len bs) => (qpDecSlotDecodeInto qpDecSlotEmpty bs).map fun k => { c with slots := c.slots ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpDecsFold (oc : Option QpDecsC) (ks : List (Nat × Wire.FVal)) : Option QpDecsC :=
  ks.foldl (fun oc p => oc.bind (qpDecsApplyK · p)) oc

/-- **`bs` decoded into a `Decisions` holding `c`** (merging), or `none` where it errs. -/
def qpDecsDecodeInto (c : QpDecsC) (bs : List w8) : Option QpDecsC :=
  (Wire.decode qpDecsSchema bs).bind fun p =>
    (qpDecsFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpDecsEmpty : QpDecsC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `Decisions`.** -/
def qpDecsDecodeC (bs : List w8) : Option QpDecsC := qpDecsDecodeInto qpDecsEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpDecsStep (c : QpDecsC) (num wt : Nat) (bs : List w8) : Option (QpDecsC × List w8) :=
  if Wire.known qpDecsSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpDecsApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpDecsFold_none (ks : List (Nat × Wire.FVal)) : qpDecsFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpDecsFold] using ih

theorem qpDecsApplyK_uf {c c' : QpDecsC} {p : Nat × Wire.FVal} (h : qpDecsApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold qpDecsApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem qpDecsApplyK_setuf (c : QpDecsC) (u : List w8) (p : Nat × Wire.FVal) :
    qpDecsApplyK { c with uf := u } p = (qpDecsApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpDecsApplyK
  split
  · cases qpDecSlotDecodeInto _ _ <;> rfl
  · rfl

theorem qpDecsFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpDecsC) (u : List w8),
    qpDecsFold (some { c with uf := u }) ks = (qpDecsFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpDecsFold, List.foldl_cons, Option.bind_some]
    rw [qpDecsApplyK_setuf]
    cases h : qpDecsApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpDecsApplyK · p)) none ks = none := qpDecsFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpDecsFold] at this
      exact this

theorem qpDecsFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDecsC),
    qpDecsFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [qpDecsFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [qpDecsFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDecsApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDecsFold_none ks
      simp only [qpDecsFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, qpDecsApplyK_uf h1]

theorem qpDecsDecodeInto_nil (c : QpDecsC) : qpDecsDecodeInto c [] = some c := by
  simp [qpDecsDecodeInto, Wire.decode_nil, qpDecsFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpDecsDecodeInto_step (c : QpDecsC) (bs : List w8) (hne : bs ≠ []) :
    qpDecsDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpDecsStep c num wt r with
          | none => none
          | some (c', r') => qpDecsDecodeInto c' r' := by
  unfold qpDecsDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpDecsStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpDecsApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpDecsSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDecsFold, List.foldl_cons, ha]
            have := qpDecsFold_none p.1
            simp only [qpDecsFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpDecsSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDecsFold, List.foldl_cons, ha]
            have hu := qpDecsApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpDecsApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpDecsSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpDecsFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpDecsFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpDecsUfValid (c : QpDecsC) : Prop :=
  ufWire qpDecsSchema c.uf ∧ (∀ k ∈ c.slots, qpDecSlotUfValid k)

theorem qpDecSlotRepSize_mem_le (ks : List QpDecSlotC) (k : QpDecSlotC) (hk : k ∈ ks) : qpDecSlotRecSize k ≤ qpDecSlotRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [qpDecSlotRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem qpDecsRecs_ok (c : QpDecsC) (hs : qpDecsSize c < 2 ^ 63) :
    ∀ p ∈ qpDecsRecs c, Wire.RecOk qpDecsSchema p := by
  intro p hp
  rcases c with ⟨ks, u⟩
  simp only [qpDecsRecs, qpDecSlotRepF, List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  refine ⟨by simp, by simp, by simp [Wire.known, qpDecsSchema, Wire.FVal.wt], ?_⟩
  show (qpDecSlotEnc k).length < 2 ^ 64
  rw [qpDecSlotEnc_length]
  have := qpDecSlotRepSize_mem_le ks k hk
  simp only [qpDecsSize] at hs
  unfold qpDecSlotRecSize at this
  omega

theorem qpDecsFold_append (oc : Option QpDecsC) (a b : List (Nat × Wire.FVal)) :
    qpDecsFold oc (a ++ b) = qpDecsFold (qpDecsFold oc a) b := by
  simp [qpDecsFold, List.foldl_append]

theorem qpDecsFold_qpDecSlotRep (ks : List QpDecSlotC) (hk : ∀ k ∈ ks, qpDecSlotDecodeInto qpDecSlotEmpty (qpDecSlotEnc k) = some k) :
    ∀ c : QpDecsC, qpDecsFold (some c) (qpDecSlotRepF 5 ks) = some { c with slots := c.slots ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpDecsFold, qpDecSlotRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with slots := c.slots ++ [k] }
    simp only [qpDecsFold, qpDecSlotRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpDecsApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `Decisions`'s encoding back to it** (every element's `ids` valid UTF-8). -/
theorem qpDecsDecodeC_enc (c : QpDecsC) (hu : qpDecsUfValid c)
    (he : ∀ k ∈ c.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true) (hs : qpDecsSize c < 2 ^ 63) :
    qpDecsDecodeC (qpDecsEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  rw [qpDecsDecodeC, qpDecsDecodeInto, qpDecsEnc,
    Wire.decode_encode (qpDecsRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.slots, qpDecSlotDecodeInto qpDecSlotEmpty (qpDecSlotEnc k) = some k := by
    intro k hk
    have := qpDecSlotRepSize_mem_le c.slots k hk
    simp only [qpDecsSize] at hs
    unfold qpDecSlotRecSize at this
    exact qpDecSlotDecodeC_enc k (hu2 k hk) (he k hk) (by omega)
  rcases c with ⟨ks, u⟩
  simp only [Option.bind_some, qpDecsRecs]
  rw [qpDecsFold_qpDecSlotRep ks hks]
  simp only [Option.map_some, Option.some.injEq, qpDecsEmpty, List.nil_append]

theorem qpDecsStep_drop {c c' : QpDecsC} {num wt : Nat} {bs r : List w8}
    (h : qpDecsStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpDecsStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpDecsApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpDecs (num wt : Nat) :
    Wire.known qpDecsSchema num wt = true ↔ num = 5 ∧ wt = 2 := by
  simp only [Wire.known, qpDecsSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpDecsStep_len (c : QpDecsC) (num : Nat) (hn : num = 5) (bs : List w8) :
    qpDecsStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpDecsApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpDecsStep
  have : Wire.known qpDecsSchema num 2 = true := (known_qpDecs num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpDecsStep_unknown (c : QpDecsC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 5 ∧ wt = 2)) :
    qpDecsStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpDecsStep
  have : Wire.known qpDecsSchema num wt = false := by
    cases hk : Wire.known qpDecsSchema num wt
    · rfl
    · exact absurd ((known_qpDecs num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpDecSlotRepSize_append (ks : List QpDecSlotC) (k : QpDecSlotC) : qpDecSlotRepSize (ks ++ [k]) = qpDecSlotRepSize ks + qpDecSlotRecSize k := by
  simp [qpDecSlotRepSize]

theorem qpDecsStep_size {c c1 : QpDecsC} {num wt : Nat} {r r1 : List w8}
    (h : qpDecsStep c num wt r = some (c1, r1)) :
    qpDecsSize c1 + r1.length ≤ qpDecsSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 5 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [qpDecsStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [qpDecsApplyK] at h
      cases hd : qpDecSlotDecodeInto qpDecSlotEmpty (r0.take m) with
      | none => simp [hd] at h
      | some k' =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := qpDecSlotDecodeInto_size (r0.take m).length (r0.take m) qpDecSlotEmpty k' (Nat.le_refl _) hd
        rw [hbl] at h1
        have hE : qpDecSlotSize qpDecSlotEmpty = 0 := by simp [qpDecSlotSize, qpDecSlotEmpty, varSize, bytesRepSize]
        rw [hE] at h1
        have h2 := varintSize_mono m (qpDecSlotSize k') (by omega)
        simp only [qpDecsSize, qpDecSlotRepSize_append, qpDecSlotRecSize, List.length_drop]
        omega
  · rw [qpDecsStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpDecsSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpDecsDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpDecsC), bs.length ≤ n →
    qpDecsDecodeInto c bs = some c' → qpDecsSize c' ≤ qpDecsSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpDecsDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpDecsDecodeInto_nil] at h
      cases h; simp
    rw [qpDecsDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpDecsStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpDecsStep_size hst
        have hsuf := (qpDecsStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `Decisions` is no bigger than its bytes.** -/
theorem qpDecsDecodeC_size {bs : List w8} {c : QpDecsC} (h : qpDecsDecodeC bs = some c) :
    qpDecsSize c ≤ bs.length := by
  have := qpDecsDecodeInto_size bs.length bs qpDecsEmpty c (Nat.le_refl _) h
  simpa [qpDecsSize, qpDecsEmpty, qpDecSlotRepSize] using this

/-- The elements' unknown fields are valid. -/
def qpDecsSubValid (c : QpDecsC) : Prop := ∀ k ∈ c.slots, qpDecSlotUfValid k

theorem qpDecsApplyK_valid {c c1 : QpDecsC} {p : Nat × Wire.FVal} (hc : qpDecsSubValid c)
    (h : qpDecsApplyK c p = some c1) : qpDecsSubValid c1 := by
  unfold qpDecsApplyK at h
  split at h
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact (qpDecSlotDecodeC_valid hd).1
  · cases h; exact hc

theorem qpDecsFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDecsC), qpDecsSubValid c →
    qpDecsFold (some c) ks = some c' → qpDecsSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpDecsFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpDecsFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDecsApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDecsFold_none ks
      simp only [qpDecsFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpDecsApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem qpDecsDecodeC_valid {bs : List w8} {c : QpDecsC} (h : qpDecsDecodeC bs = some c) :
    qpDecsUfValid c := by
  unfold qpDecsDecodeC qpDecsDecodeInto at h
  cases hd : Wire.decode qpDecsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpDecsFold (some qpDecsEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpDecsFold_valid p.1 qpDecsEmpty c' (by simp [qpDecsSubValid, qpDecsEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [qpDecsEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end QpxPb
end EtcdGrove
end Perennial
