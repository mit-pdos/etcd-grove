/-
**The wire format of a `leasepb.LeaseInternalResponse`** (#37 S4.3 batch F, 2026-12-04; by the S4.1 recipe,
`AuthUserAddResponse`'s files with its `Header` the `LeaseTimeToLiveResponse`): a message with one message field,
`ttlResp` (an `etcdserverpb.LeaseTimeToLiveResponse`, `PbLeaseTimeToLiveResponseWire.lean`).

`server/lease/leasepb/lease.proto` (proto3): `etcdserverpb.LeaseTimeToLiveResponse LeaseTimeToLiveResponse = 1;`

A message field is written iff its pointer is non-nil (an empty message included: its tag and a zero
length), as its tag, its size as a varint and its encoding (`codec_field.go`'s `appendMessageInfo`). The
decoder decodes every occurrence of a message field into the same sub-message, allocated at the first
(`consumeMessageInfo`: the occurrences merge), and keeps every other record in the unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ### `LeaseTimeToLiveResponse` as a sub-message (as `ResponseHeader`'s `hdrDecodeInto_*`) -/

theorem leaseTTLRespDecodeInto_valid {bs : List w8} {c c' : LeaseTTLRespC} (hc : leaseTTLRespUfValid c)
    (h : leaseTTLRespDecodeInto c bs = some c') : leaseTTLRespUfValid c' := by
  obtain ⟨hc0, hc1⟩ := hc
  unfold leaseTTLRespDecodeInto at h
  cases hd : Wire.decode leaseTTLRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseTTLRespFold (some c) p.1 with
    | none => simp [hf] at h
    | some c'' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨ufWire_append hc0 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])),
        leaseTTLRespFold_valid p.1 c c'' hc1 hf⟩

theorem leaseTTLRespDecodeInto_size' {c c' : LeaseTTLRespC} {bs : List w8} (h : leaseTTLRespDecodeInto c bs = some c') :
    leaseTTLRespSize c' ≤ leaseTTLRespSize c + bs.length :=
  leaseTTLRespDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem leaseTTLRespDecodeInto_enc (c : LeaseTTLRespC) (hu : leaseTTLRespUfValid c) (hs : leaseTTLRespSize c < 2 ^ 63) :
    leaseTTLRespDecodeInto leaseTTLRespEmpty (leaseTTLRespEnc c) = some c :=
  leaseTTLRespDecodeC_enc c hu hs

/-- **A `LeaseInternalResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure LeaseIntRespC where
  ttlResp : Option LeaseTTLRespC
  uf : List w8

/-- **protobuf's size of a `LeaseInternalResponse`.** -/
def leaseIntRespSize (c : LeaseIntRespC) : Nat :=
  optLenSize (c.ttlResp.map leaseTTLRespSize) + c.uf.length

def leaseIntRespRecs (c : LeaseIntRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (leaseTTLRespEnc h)) c.ttlResp

/-- **The bytes protobuf-go writes for a `LeaseInternalResponse` holding `c`.** -/
def leaseIntRespEnc (c : LeaseIntRespC) : List w8 := Wire.encode (leaseIntRespRecs c) c.uf

theorem leaseIntRespEnc_length (c : LeaseIntRespC) : (leaseIntRespEnc c).length = leaseIntRespSize c := by
  rcases c with ⟨h, u⟩
  unfold leaseIntRespEnc leaseIntRespRecs leaseIntRespSize
  cases h <;>
    simp [Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, leaseTTLRespEnc_length, varintSize] <;> omega

/-- **`leaseIntRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseIntRespEnc_unfold (c : LeaseIntRespC) :
    leaseIntRespEnc c =
      (match c.ttlResp with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (leaseTTLRespSize h) ++ leaseTTLRespEnc h)) ++ c.uf := by
  rcases c with ⟨h, u⟩
  cases h <;>
    simp [leaseIntRespEnc, leaseIntRespRecs, Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, leaseTTLRespEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def leaseIntRespApplyK (c : LeaseIntRespC) (p : Nat × Wire.FVal) : Option LeaseIntRespC :=
  match p with
  | (1, .len bs) => (leaseTTLRespDecodeInto (c.ttlResp.getD leaseTTLRespEmpty) bs).map fun h => { c with ttlResp := some h }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseIntRespFold (oc : Option LeaseIntRespC) (ks : List (Nat × Wire.FVal)) : Option LeaseIntRespC :=
  ks.foldl (fun oc p => oc.bind (leaseIntRespApplyK · p)) oc

/-- **`bs` decoded into a `LeaseInternalResponse` holding `c`** (merging), or `none` where it errs. -/
def leaseIntRespDecodeInto (c : LeaseIntRespC) (bs : List w8) : Option LeaseIntRespC :=
  (Wire.decode leaseInternalRespSchema bs).bind fun p =>
    (leaseIntRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseIntRespEmpty : LeaseIntRespC := ⟨none, []⟩

/-- **`proto.Unmarshal` into a `LeaseInternalResponse`.** -/
def leaseIntRespDecodeC (bs : List w8) : Option LeaseIntRespC := leaseIntRespDecodeInto leaseIntRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseIntRespStep (c : LeaseIntRespC) (num wt : Nat) (bs : List w8) : Option (LeaseIntRespC × List w8) :=
  if Wire.known leaseInternalRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseIntRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseIntRespFold_none (ks : List (Nat × Wire.FVal)) : leaseIntRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseIntRespFold] using ih

theorem leaseIntRespApplyK_uf {c c' : LeaseIntRespC} {p : Nat × Wire.FVal} (h : leaseIntRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold leaseIntRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem leaseIntRespApplyK_setuf (c : LeaseIntRespC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseIntRespApplyK { c with uf := u } p = (leaseIntRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseIntRespApplyK
  split
  · cases leaseTTLRespDecodeInto _ _ <;> rfl
  · rfl

theorem leaseIntRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseIntRespC) (u : List w8),
    leaseIntRespFold (some { c with uf := u }) ks = (leaseIntRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseIntRespFold, List.foldl_cons, Option.bind_some]
    rw [leaseIntRespApplyK_setuf]
    cases h : leaseIntRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseIntRespApplyK · p)) none ks = none := leaseIntRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseIntRespFold] at this
      exact this

theorem leaseIntRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseIntRespC),
    leaseIntRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [leaseIntRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [leaseIntRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseIntRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseIntRespFold_none ks
      simp only [leaseIntRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, leaseIntRespApplyK_uf h1]

theorem leaseIntRespDecodeInto_nil (c : LeaseIntRespC) : leaseIntRespDecodeInto c [] = some c := by
  simp [leaseIntRespDecodeInto, Wire.decode_nil, leaseIntRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseIntRespDecodeInto_step (c : LeaseIntRespC) (bs : List w8) (hne : bs ≠ []) :
    leaseIntRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseIntRespStep c num wt r with
          | none => none
          | some (c', r') => leaseIntRespDecodeInto c' r' := by
  unfold leaseIntRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseIntRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseIntRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseInternalRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseIntRespFold, List.foldl_cons, ha]
            have := leaseIntRespFold_none p.1
            simp only [leaseIntRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseInternalRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseIntRespFold, List.foldl_cons, ha]
            have hu := leaseIntRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseIntRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseInternalRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseIntRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseIntRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseIntRespUfValid (c : LeaseIntRespC) : Prop :=
  ufWire leaseInternalRespSchema c.uf ∧ (∀ h, c.ttlResp = some h → leaseTTLRespUfValid h)

theorem leaseIntRespRecs_ok (c : LeaseIntRespC) (hs : leaseIntRespSize c < 2 ^ 63) :
    ∀ p ∈ leaseIntRespRecs c, Wire.RecOk leaseInternalRespSchema p := by
  intro p hp
  rcases c with ⟨h, u⟩
  simp only [leaseIntRespRecs, Wire.optF] at hp
  cases h with
  | none => simp at hp
  | some h =>
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, by simp, by simp [Wire.known, leaseInternalRespSchema, Wire.FVal.wt], ?_⟩
    show (leaseTTLRespEnc h).length < 2 ^ 64
    rw [leaseTTLRespEnc_length]
    simp only [leaseIntRespSize, Option.map_some, optLenSize] at hs
    omega

/-- **`proto.Unmarshal` decodes a `LeaseInternalResponse`'s encoding back to it.** -/
theorem leaseIntRespDecodeC_enc (c : LeaseIntRespC) (hu : leaseIntRespUfValid c) (hs : leaseIntRespSize c < 2 ^ 63) :
    leaseIntRespDecodeC (leaseIntRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [leaseIntRespDecodeC, leaseIntRespDecodeInto, leaseIntRespEnc, Wire.decode_encode (leaseIntRespRecs_ok c hs) hu0]
  rcases c with ⟨h, u⟩
  simp only [Option.bind_some]
  cases h <;> simp only [leaseIntRespRecs, Wire.optF, List.nil_append, List.append_nil]
  · simp [leaseIntRespFold, leaseIntRespEmpty]
  · rename_i h
    have := leaseTTLRespDecodeInto_enc h (hu1 h rfl)
      (by simp only [leaseIntRespSize, Option.map_some, optLenSize] at hs; omega)
    simp [leaseIntRespFold, leaseIntRespApplyK, leaseIntRespEmpty, this]

theorem leaseIntRespStep_drop {c c' : LeaseIntRespC} {num wt : Nat} {bs r : List w8}
    (h : leaseIntRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseIntRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseIntRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseIntResp (num wt : Nat) :
    Wire.known leaseInternalRespSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, leaseInternalRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseIntRespStep_len (c : LeaseIntRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    leaseIntRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseIntRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseIntRespStep
  have : Wire.known leaseInternalRespSchema num 2 = true := (known_leaseIntResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseIntRespStep_unknown (c : LeaseIntRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    leaseIntRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseIntRespStep
  have : Wire.known leaseInternalRespSchema num wt = false := by
    cases hk : Wire.known leaseInternalRespSchema num wt
    · rfl
    · exact absurd ((known_leaseIntResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseIntRespStep_size {c c1 : LeaseIntRespC} {num wt : Nat} {r r1 : List w8}
    (h : leaseIntRespStep c num wt r = some (c1, r1)) :
    leaseIntRespSize c1 + r1.length ≤ leaseIntRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [leaseIntRespStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [leaseIntRespApplyK] at h
      cases hd : leaseTTLRespDecodeInto (c.ttlResp.getD leaseTTLRespEmpty) (r0.take m) with
      | none => simp [hd] at h
      | some h' =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := leaseTTLRespDecodeInto_size' hd
        rw [hbl] at h1
        have hE : leaseTTLRespSize leaseTTLRespEmpty = 0 := by simp [leaseTTLRespSize, leaseTTLRespEmpty, varSize, optLenSize, bytesRepSize]
        have h1' : leaseTTLRespSize h' ≤ (c.ttlResp.map leaseTTLRespSize).getD 0 + m := by
          cases hh : c.ttlResp with
          | none =>
            rw [hh] at h1; simp only [Option.getD_none, hE] at h1
            simp only [Option.map_none, Option.getD_none]; omega
          | some h0 =>
            rw [hh] at h1; simp only [Option.getD_some] at h1
            simp only [Option.map_some, Option.getD_some]; omega
        have h2 := optLenSize_le _ _ m h1'
        simp only [leaseIntRespSize, Option.map_some, List.length_drop]
        omega
  · rw [leaseIntRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseIntRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseIntRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseIntRespC), bs.length ≤ n →
    leaseIntRespDecodeInto c bs = some c' → leaseIntRespSize c' ≤ leaseIntRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseIntRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseIntRespDecodeInto_nil] at h
      cases h; simp
    rw [leaseIntRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseIntRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseIntRespStep_size hst
        have hsuf := (leaseIntRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseInternalResponse` is no bigger than its bytes.** -/
theorem leaseIntRespDecodeC_size {bs : List w8} {c : LeaseIntRespC} (h : leaseIntRespDecodeC bs = some c) :
    leaseIntRespSize c ≤ bs.length := by
  have := leaseIntRespDecodeInto_size bs.length bs leaseIntRespEmpty c (Nat.le_refl _) h
  simpa [leaseIntRespSize, leaseIntRespEmpty, optLenSize] using this

/-- The sub-messages' unknown fields are valid. -/
def leaseIntRespSubValid (c : LeaseIntRespC) : Prop :=
  ∀ h, c.ttlResp = some h → leaseTTLRespUfValid h

theorem leaseIntRespApplyK_valid {c c1 : LeaseIntRespC} {p : Nat × Wire.FVal} (hc : leaseIntRespSubValid c)
    (h : leaseIntRespApplyK c p = some c1) : leaseIntRespSubValid c1 := by
  unfold leaseIntRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine leaseTTLRespDecodeInto_valid ?_ hd
    cases hh : c.ttlResp with
    | none => exact ⟨.nil, by intro h e; simp [leaseTTLRespEmpty] at e⟩
    | some h0 => exact hc h0 hh
  · cases h; exact hc

theorem leaseIntRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseIntRespC), leaseIntRespSubValid c →
    leaseIntRespFold (some c) ks = some c' → leaseIntRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseIntRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseIntRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseIntRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseIntRespFold_none ks
      simp only [leaseIntRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseIntRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem leaseIntRespDecodeC_valid {bs : List w8} {c : LeaseIntRespC} (h : leaseIntRespDecodeC bs = some c) :
    leaseIntRespUfValid c := by
  unfold leaseIntRespDecodeC leaseIntRespDecodeInto at h
  cases hd : Wire.decode leaseInternalRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseIntRespFold (some leaseIntRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseIntRespFold_valid p.1 leaseIntRespEmpty c' (by simp [leaseIntRespSubValid, leaseIntRespEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [leaseIntRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
