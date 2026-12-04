/-
**The wire format of a `leasepb.LeaseInternalRequest`** (#37 S4.3 batch F, 2026-12-04; by the S4.1 recipe,
`AuthUserAddResponse`'s files with its `Header` the `LeaseTimeToLiveRequest`): a message with one message field,
`ttlReq` (an `etcdserverpb.LeaseTimeToLiveRequest`, `PbLeaseTimeToLiveRequestWire.lean`).

`server/lease/leasepb/lease.proto` (proto3): `etcdserverpb.LeaseTimeToLiveRequest LeaseTimeToLiveRequest = 1;`

A message field is written iff its pointer is non-nil (an empty message included: its tag and a zero
length), as its tag, its size as a varint and its encoding (`codec_field.go`'s `appendMessageInfo`). The
decoder decodes every occurrence of a message field into the same sub-message, allocated at the first
(`consumeMessageInfo`: the occurrences merge), and keeps every other record in the unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ### `LeaseTimeToLiveRequest` as a sub-message (as `ResponseHeader`'s `hdrDecodeInto_*`) -/

theorem leaseTTLReqDecodeInto_uf {bs : List w8} {c c' : LeaseTTLReqC} (hc : ufWire leaseTTLReqSchema c.uf)
    (h : leaseTTLReqDecodeInto c bs = some c') : ufWire leaseTTLReqSchema c'.uf := by
  unfold leaseTTLReqDecodeInto at h
  cases hd : Wire.decode leaseTTLReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [leaseTTLReqMerge]
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem leaseTTLReqDecodeInto_size' {c c' : LeaseTTLReqC} {bs : List w8} (h : leaseTTLReqDecodeInto c bs = some c') :
    leaseTTLReqSize c' ≤ leaseTTLReqSize c + bs.length :=
  leaseTTLReqDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem leaseTTLReqDecodeInto_enc (c : LeaseTTLReqC) (hu : ufWire leaseTTLReqSchema c.uf) :
    leaseTTLReqDecodeInto leaseTTLReqEmpty (leaseTTLReqEnc c) = some c :=
  leaseTTLReqDecodeC_enc c hu

/-- **A `LeaseInternalRequest`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure LeaseIntReqC where
  ttlReq : Option LeaseTTLReqC
  uf : List w8

/-- **protobuf's size of a `LeaseInternalRequest`.** -/
def leaseIntReqSize (c : LeaseIntReqC) : Nat :=
  optLenSize (c.ttlReq.map leaseTTLReqSize) + c.uf.length

def leaseIntReqRecs (c : LeaseIntReqC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (leaseTTLReqEnc h)) c.ttlReq

/-- **The bytes protobuf-go writes for a `LeaseInternalRequest` holding `c`.** -/
def leaseIntReqEnc (c : LeaseIntReqC) : List w8 := Wire.encode (leaseIntReqRecs c) c.uf

theorem leaseIntReqEnc_length (c : LeaseIntReqC) : (leaseIntReqEnc c).length = leaseIntReqSize c := by
  rcases c with ⟨h, u⟩
  unfold leaseIntReqEnc leaseIntReqRecs leaseIntReqSize
  cases h <;>
    simp [Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, leaseTTLReqEnc_length, varintSize] <;> omega

/-- **`leaseIntReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseIntReqEnc_unfold (c : LeaseIntReqC) :
    leaseIntReqEnc c =
      (match c.ttlReq with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (leaseTTLReqSize h) ++ leaseTTLReqEnc h)) ++ c.uf := by
  rcases c with ⟨h, u⟩
  cases h <;>
    simp [leaseIntReqEnc, leaseIntReqRecs, Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, leaseTTLReqEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def leaseIntReqApplyK (c : LeaseIntReqC) (p : Nat × Wire.FVal) : Option LeaseIntReqC :=
  match p with
  | (1, .len bs) => (leaseTTLReqDecodeInto (c.ttlReq.getD leaseTTLReqEmpty) bs).map fun h => { c with ttlReq := some h }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseIntReqFold (oc : Option LeaseIntReqC) (ks : List (Nat × Wire.FVal)) : Option LeaseIntReqC :=
  ks.foldl (fun oc p => oc.bind (leaseIntReqApplyK · p)) oc

/-- **`bs` decoded into a `LeaseInternalRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseIntReqDecodeInto (c : LeaseIntReqC) (bs : List w8) : Option LeaseIntReqC :=
  (Wire.decode leaseInternalReqSchema bs).bind fun p =>
    (leaseIntReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseIntReqEmpty : LeaseIntReqC := ⟨none, []⟩

/-- **`proto.Unmarshal` into a `LeaseInternalRequest`.** -/
def leaseIntReqDecodeC (bs : List w8) : Option LeaseIntReqC := leaseIntReqDecodeInto leaseIntReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseIntReqStep (c : LeaseIntReqC) (num wt : Nat) (bs : List w8) : Option (LeaseIntReqC × List w8) :=
  if Wire.known leaseInternalReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseIntReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseIntReqFold_none (ks : List (Nat × Wire.FVal)) : leaseIntReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseIntReqFold] using ih

theorem leaseIntReqApplyK_uf {c c' : LeaseIntReqC} {p : Nat × Wire.FVal} (h : leaseIntReqApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold leaseIntReqApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem leaseIntReqApplyK_setuf (c : LeaseIntReqC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseIntReqApplyK { c with uf := u } p = (leaseIntReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseIntReqApplyK
  split
  · cases leaseTTLReqDecodeInto _ _ <;> rfl
  · rfl

theorem leaseIntReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseIntReqC) (u : List w8),
    leaseIntReqFold (some { c with uf := u }) ks = (leaseIntReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseIntReqFold, List.foldl_cons, Option.bind_some]
    rw [leaseIntReqApplyK_setuf]
    cases h : leaseIntReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseIntReqApplyK · p)) none ks = none := leaseIntReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseIntReqFold] at this
      exact this

theorem leaseIntReqFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseIntReqC),
    leaseIntReqFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [leaseIntReqFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [leaseIntReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseIntReqApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseIntReqFold_none ks
      simp only [leaseIntReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, leaseIntReqApplyK_uf h1]

theorem leaseIntReqDecodeInto_nil (c : LeaseIntReqC) : leaseIntReqDecodeInto c [] = some c := by
  simp [leaseIntReqDecodeInto, Wire.decode_nil, leaseIntReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseIntReqDecodeInto_step (c : LeaseIntReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseIntReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseIntReqStep c num wt r with
          | none => none
          | some (c', r') => leaseIntReqDecodeInto c' r' := by
  unfold leaseIntReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseIntReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseIntReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseInternalReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseIntReqFold, List.foldl_cons, ha]
            have := leaseIntReqFold_none p.1
            simp only [leaseIntReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseInternalReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseIntReqFold, List.foldl_cons, ha]
            have hu := leaseIntReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseIntReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseInternalReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseIntReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseIntReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseIntReqUfValid (c : LeaseIntReqC) : Prop :=
  ufWire leaseInternalReqSchema c.uf ∧ (∀ h, c.ttlReq = some h → ufWire leaseTTLReqSchema h.uf)

theorem leaseIntReqRecs_ok (c : LeaseIntReqC) (hs : leaseIntReqSize c < 2 ^ 63) :
    ∀ p ∈ leaseIntReqRecs c, Wire.RecOk leaseInternalReqSchema p := by
  intro p hp
  rcases c with ⟨h, u⟩
  simp only [leaseIntReqRecs, Wire.optF] at hp
  cases h with
  | none => simp at hp
  | some h =>
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, by simp, by simp [Wire.known, leaseInternalReqSchema, Wire.FVal.wt], ?_⟩
    show (leaseTTLReqEnc h).length < 2 ^ 64
    rw [leaseTTLReqEnc_length]
    simp only [leaseIntReqSize, Option.map_some, optLenSize] at hs
    omega

/-- **`proto.Unmarshal` decodes a `LeaseInternalRequest`'s encoding back to it.** -/
theorem leaseIntReqDecodeC_enc (c : LeaseIntReqC) (hu : leaseIntReqUfValid c) (hs : leaseIntReqSize c < 2 ^ 63) :
    leaseIntReqDecodeC (leaseIntReqEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [leaseIntReqDecodeC, leaseIntReqDecodeInto, leaseIntReqEnc, Wire.decode_encode (leaseIntReqRecs_ok c hs) hu0]
  rcases c with ⟨h, u⟩
  simp only [Option.bind_some]
  cases h <;> simp only [leaseIntReqRecs, Wire.optF, List.nil_append, List.append_nil]
  · simp [leaseIntReqFold, leaseIntReqEmpty]
  · rename_i h
    have := leaseTTLReqDecodeInto_enc h (hu1 h rfl)
    simp [leaseIntReqFold, leaseIntReqApplyK, leaseIntReqEmpty, this]

theorem leaseIntReqStep_drop {c c' : LeaseIntReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseIntReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseIntReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseIntReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseIntReq (num wt : Nat) :
    Wire.known leaseInternalReqSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, leaseInternalReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseIntReqStep_len (c : LeaseIntReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    leaseIntReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseIntReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseIntReqStep
  have : Wire.known leaseInternalReqSchema num 2 = true := (known_leaseIntReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseIntReqStep_unknown (c : LeaseIntReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    leaseIntReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseIntReqStep
  have : Wire.known leaseInternalReqSchema num wt = false := by
    cases hk : Wire.known leaseInternalReqSchema num wt
    · rfl
    · exact absurd ((known_leaseIntReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseIntReqStep_size {c c1 : LeaseIntReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseIntReqStep c num wt r = some (c1, r1)) :
    leaseIntReqSize c1 + r1.length ≤ leaseIntReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [leaseIntReqStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [leaseIntReqApplyK] at h
      cases hd : leaseTTLReqDecodeInto (c.ttlReq.getD leaseTTLReqEmpty) (r0.take m) with
      | none => simp [hd] at h
      | some h' =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := leaseTTLReqDecodeInto_size' hd
        rw [hbl] at h1
        have hE : leaseTTLReqSize leaseTTLReqEmpty = 0 := by simp [leaseTTLReqSize, leaseTTLReqEmpty, varSize]
        have h1' : leaseTTLReqSize h' ≤ (c.ttlReq.map leaseTTLReqSize).getD 0 + m := by
          cases hh : c.ttlReq with
          | none =>
            rw [hh] at h1; simp only [Option.getD_none, hE] at h1
            simp only [Option.map_none, Option.getD_none]; omega
          | some h0 =>
            rw [hh] at h1; simp only [Option.getD_some] at h1
            simp only [Option.map_some, Option.getD_some]; omega
        have h2 := optLenSize_le _ _ m h1'
        simp only [leaseIntReqSize, Option.map_some, List.length_drop]
        omega
  · rw [leaseIntReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseIntReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseIntReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseIntReqC), bs.length ≤ n →
    leaseIntReqDecodeInto c bs = some c' → leaseIntReqSize c' ≤ leaseIntReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseIntReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseIntReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseIntReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseIntReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseIntReqStep_size hst
        have hsuf := (leaseIntReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseInternalRequest` is no bigger than its bytes.** -/
theorem leaseIntReqDecodeC_size {bs : List w8} {c : LeaseIntReqC} (h : leaseIntReqDecodeC bs = some c) :
    leaseIntReqSize c ≤ bs.length := by
  have := leaseIntReqDecodeInto_size bs.length bs leaseIntReqEmpty c (Nat.le_refl _) h
  simpa [leaseIntReqSize, leaseIntReqEmpty, optLenSize] using this

/-- The sub-messages' unknown fields are valid. -/
def leaseIntReqSubValid (c : LeaseIntReqC) : Prop :=
  ∀ h, c.ttlReq = some h → ufWire leaseTTLReqSchema h.uf

theorem leaseIntReqApplyK_valid {c c1 : LeaseIntReqC} {p : Nat × Wire.FVal} (hc : leaseIntReqSubValid c)
    (h : leaseIntReqApplyK c p = some c1) : leaseIntReqSubValid c1 := by
  unfold leaseIntReqApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine leaseTTLReqDecodeInto_uf ?_ hd
    cases hh : c.ttlReq with
    | none => exact .nil
    | some h0 => exact hc h0 hh
  · cases h; exact hc

theorem leaseIntReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseIntReqC), leaseIntReqSubValid c →
    leaseIntReqFold (some c) ks = some c' → leaseIntReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseIntReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseIntReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseIntReqApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseIntReqFold_none ks
      simp only [leaseIntReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseIntReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem leaseIntReqDecodeC_valid {bs : List w8} {c : LeaseIntReqC} (h : leaseIntReqDecodeC bs = some c) :
    leaseIntReqUfValid c := by
  unfold leaseIntReqDecodeC leaseIntReqDecodeInto at h
  cases hd : Wire.decode leaseInternalReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseIntReqFold (some leaseIntReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseIntReqFold_valid p.1 leaseIntReqEmpty c' (by simp [leaseIntReqSubValid, leaseIntReqEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [leaseIntReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
