/-
**The wire format of a `raxos.replica.src.DecideRequest`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx; from
`etcdserverpb.AuthRoleAddRequest`'s files, its `string` made a `repeated string`, the elements as
`PbLeaseTimeToLiveResponseWire.lean`'s repeated `bytes` (`bytesRep*`)): `ids`.

`replica/src/consensus.proto` (proto3): `repeated string ids = 1;`

A repeated `string` field is written element by element, in order, each as its own record (its tag, its
length, its bytes), an empty element included (no proto3 emptiness test per element); protobuf-go checks each
element is valid UTF-8 on both sides (the encoder appends it and then fails; the decoder fails:
`qpDecReqApplyK`'s `none`), else the decoder appends it. So a content marshals iff every element is valid
UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `qpDecReqDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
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

/-- **A `DecideRequest`'s wire content**: the elements' bytes in order and the unknown fields' bytes. -/
structure QpDecReqC where
  ids : List (List w8)
  uf : List w8

/-- **protobuf's size of a `DecideRequest`.** -/
def qpDecReqSize (c : QpDecReqC) : Nat :=
  bytesRepSize c.ids + c.uf.length

def qpDecReqRecs (c : QpDecReqC) : List (Nat × Wire.FVal) :=
  bytesRepF 1 c.ids

/-- **The bytes protobuf-go writes for a `DecideRequest` holding `c`** (its elements valid UTF-8). -/
def qpDecReqEnc (c : QpDecReqC) : List w8 := Wire.encode (qpDecReqRecs c) c.uf

theorem qpDecReqEnc_length (c : QpDecReqC) : (qpDecReqEnc c).length = qpDecReqSize c := by
  unfold qpDecReqEnc qpDecReqRecs qpDecReqSize
  simp only [Wire.encode_length, List.length_append, encFields_bytesRepF, flatMap_bytesRec_length 1 (by decide)]

/-- **`qpDecReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem qpDecReqEnc_unfold (c : QpDecReqC) :
    qpDecReqEnc c = c.ids.flatMap (bytesRec 1) ++ c.uf := by
  unfold qpDecReqEnc qpDecReqRecs Wire.encode
  rw [encFields_bytesRepF]

theorem qpStrRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- A proto3 scalar's copy (a non-zero value overwrites the zero one): the value itself. -/
theorem qpIte0 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  split
  · rename_i h; exact h.symm
  · rfl

/-- A proto3 string's copy (a non-empty value overwrites the empty one): the value itself. -/
theorem qpIteNil (e : List w8) : (if e = [] then ([] : List w8) else e) = e := by
  split
  · rename_i h; exact h.symm
  · rfl

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the element appended if
valid UTF-8), or `none` where it is not UTF-8. -/
def qpDecReqApplyK (c : QpDecReqC) (p : Nat × Wire.FVal) : Option QpDecReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with ids := c.ids ++ [bs] } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def qpDecReqFold (oc : Option QpDecReqC) (ks : List (Nat × Wire.FVal)) : Option QpDecReqC :=
  ks.foldl (fun oc p => oc.bind (qpDecReqApplyK · p)) oc

/-- **`bs` decoded into a `DecideRequest` holding `c`** (merging), or `none` where it errs. -/
def qpDecReqDecodeInto (c : QpDecReqC) (bs : List w8) : Option QpDecReqC :=
  (Wire.decode qpDecReqSchema bs).bind fun p =>
    (qpDecReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def qpDecReqEmpty : QpDecReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `DecideRequest`.** -/
def qpDecReqDecodeC (bs : List w8) : Option QpDecReqC := qpDecReqDecodeInto qpDecReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def qpDecReqStep (c : QpDecReqC) (num wt : Nat) (bs : List w8) : Option (QpDecReqC × List w8) :=
  if Wire.known qpDecReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (qpDecReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem qpDecReqFold_none (ks : List (Nat × Wire.FVal)) : qpDecReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [qpDecReqFold] using ih

theorem qpDecReqApplyK_uf {c c' : QpDecReqC} {p : Nat × Wire.FVal}
    (h : qpDecReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold qpDecReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem qpDecReqApplyK_setuf (c : QpDecReqC) (u : List w8) (p : Nat × Wire.FVal) :
    qpDecReqApplyK { c with uf := u } p =
      (qpDecReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold qpDecReqApplyK
  split
  · split <;> rfl
  · rfl

theorem qpDecReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : QpDecReqC) (u : List w8),
    qpDecReqFold (some { c with uf := u }) ks =
      (qpDecReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [qpDecReqFold, List.foldl_cons, Option.bind_some]
    rw [qpDecReqApplyK_setuf]
    cases h : qpDecReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (qpDecReqApplyK · p)) none ks = none :=
        qpDecReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [qpDecReqFold] at this
      exact this

theorem qpDecReqDecodeInto_nil (c : QpDecReqC) : qpDecReqDecodeInto c [] = some c := by
  simp [qpDecReqDecodeInto, Wire.decode_nil, qpDecReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem qpDecReqDecodeInto_step (c : QpDecReqC) (bs : List w8) (hne : bs ≠ []) :
    qpDecReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match qpDecReqStep c num wt r with
          | none => none
          | some (c', r') => qpDecReqDecodeInto c' r' := by
  unfold qpDecReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold qpDecReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : qpDecReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode qpDecReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDecReqFold, List.foldl_cons, ha]
            have := qpDecReqFold_none p.1
            simp only [qpDecReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode qpDecReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, qpDecReqFold, List.foldl_cons, ha]
            have hu := qpDecReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (qpDecReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode qpDecReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [qpDecReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : qpDecReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def qpDecReqUfValid (c : QpDecReqC) : Prop :=
  ufWire qpDecReqSchema c.uf

theorem qpDecReqRecs_ok (c : QpDecReqC) (hs : qpDecReqSize c < 2 ^ 63) :
    ∀ p ∈ qpDecReqRecs c, Wire.RecOk qpDecReqSchema p := by
  intro p hp
  rcases c with ⟨ks, u⟩
  simp only [qpDecReqRecs, bytesRepF, List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  refine ⟨by simp, by simp, by simp [Wire.known, qpDecReqSchema, Wire.FVal.wt], ?_⟩
  show k.length < 2 ^ 64
  have := bytesRepSize_mem_le ks k hk
  simp only [qpDecReqSize] at hs
  unfold bytesRecSize at this
  omega

theorem qpDecReqFold_append (oc : Option QpDecReqC) (a b : List (Nat × Wire.FVal)) :
    qpDecReqFold oc (a ++ b) = qpDecReqFold (qpDecReqFold oc a) b := by
  simp [qpDecReqFold, List.foldl_append]

/-- The elements' records, each valid UTF-8, appended in order. -/
theorem qpDecReqFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : QpDecReqC, qpDecReqFold (some c) (bytesRepF 1 ks) = some { c with ids := c.ids ++ ks } := by
  induction ks with
  | nil => intro c; simp [qpDecReqFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with ids := c.ids ++ [k] }
    simp only [qpDecReqFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      qpDecReqApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `DecideRequest`'s encoding back to it**, its elements valid UTF-8. -/
theorem qpDecReqDecodeC_enc (c : QpDecReqC) (hu : qpDecReqUfValid c)
    (he : ∀ s ∈ c.ids, utf8Valid s = true) (hs : qpDecReqSize c < 2 ^ 63) :
    qpDecReqDecodeC (qpDecReqEnc c) = some c := by
  have hu0 := hu
  rw [qpDecReqDecodeC, qpDecReqDecodeInto, qpDecReqEnc,
    Wire.decode_encode (qpDecReqRecs_ok c hs) hu0]
  rcases c with ⟨ks, u⟩
  simp only at he
  simp only [Option.bind_some, qpDecReqRecs]
  rw [qpDecReqFold_bytesRep ks he]
  simp [qpDecReqEmpty]

theorem qpDecReqStep_drop {c c' : QpDecReqC} {num wt : Nat} {bs r : List w8}
    (h : qpDecReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold qpDecReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : qpDecReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_qpDecReq (num wt : Nat) :
    Wire.known qpDecReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, qpDecReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem qpDecReqStep_len (c : QpDecReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    qpDecReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (qpDecReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold qpDecReqStep
  have : Wire.known qpDecReqSchema num 2 = true := (known_qpDecReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem qpDecReqStep_unknown (c : QpDecReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    qpDecReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold qpDecReqStep
  have : Wire.known qpDecReqSchema num wt = false := by
    cases hk : Wire.known qpDecReqSchema num wt
    · rfl
    · exact absurd ((known_qpDecReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem qpDecReqStep_size {c c1 : QpDecReqC} {num wt : Nat} {r r1 : List w8}
    (h : qpDecReqStep c num wt r = some (c1, r1)) :
    qpDecReqSize c1 + r1.length ≤ qpDecReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [qpDecReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [qpDecReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [qpDecReqSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
            omega
          · simp at h
  · rw [qpDecReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [qpDecReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem qpDecReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : QpDecReqC), bs.length ≤ n →
    qpDecReqDecodeInto c bs = some c' → qpDecReqSize c' ≤ qpDecReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [qpDecReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [qpDecReqDecodeInto_nil] at h
      cases h; simp
    rw [qpDecReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : qpDecReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := qpDecReqStep_size hst
        have hsuf := (qpDecReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DecideRequest` is no bigger than its bytes.** -/
theorem qpDecReqDecodeC_size {bs : List w8} {c : QpDecReqC} (h : qpDecReqDecodeC bs = some c) :
    qpDecReqSize c ≤ bs.length := by
  have := qpDecReqDecodeInto_size bs.length bs qpDecReqEmpty c (Nat.le_refl _) h
  simpa [qpDecReqSize, qpDecReqEmpty, bytesRepSize] using this

/-- Every element is UTF-8. -/
def qpDecReqSubValid (c : QpDecReqC) : Prop := ∀ s ∈ c.ids, utf8Valid s = true

theorem qpDecReqApplyK_valid {c c1 : QpDecReqC} {p : Nat × Wire.FVal}
    (hc : qpDecReqSubValid c) (h : qpDecReqApplyK c p = some c1) : qpDecReqSubValid c1 := by
  unfold qpDecReqApplyK at h
  split at h
  · split at h
    · cases h
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hc s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact hc

theorem qpDecReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : QpDecReqC),
    qpDecReqSubValid c → qpDecReqFold (some c) ks = some c' → qpDecReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [qpDecReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [qpDecReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : qpDecReqApplyK c p with
    | none =>
      rw [h1] at h
      have := qpDecReqFold_none ks
      simp only [qpDecReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (qpDecReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its elements are UTF-8. -/
theorem qpDecReqDecodeC_valid {bs : List w8} {c : QpDecReqC} (h : qpDecReqDecodeC bs = some c) :
    qpDecReqUfValid c ∧ ∀ s ∈ c.ids, utf8Valid s = true := by
  unfold qpDecReqDecodeC qpDecReqDecodeInto at h
  cases hd : Wire.decode qpDecReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : qpDecReqFold (some qpDecReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := qpDecReqFold_valid p.1 qpDecReqEmpty c'
        (by intro s hs; simp [qpDecReqEmpty] at hs) hf
      refine ⟨?_, hv⟩
      simpa [qpDecReqEmpty, qpDecReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): `src`'s elements appended
(`if src.Ids != nil`: appending none changes nothing), `src`'s unknown fields appended. -/
def qpDecReqMergeC (c src : QpDecReqC) : QpDecReqC :=
  ⟨c.ids ++ src.ids, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DecideRequest{}`) holds exactly `src`. -/
theorem qpDecReqMergeC_empty (src : QpDecReqC) : qpDecReqMergeC qpDecReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  simp [qpDecReqMergeC, qpDecReqEmpty]

end QpxPb
end EtcdGrove
end Perennial
