/-
**The wire format of an `etcdserverpb.RangeStreamResponse`** (#101 item 7, 2026-12-21; by the S4.1 recipe,
`PbCompactionResponseWire.lean` with its `header` replaced): a message with one message field,
`range_response` (a `RangeResponse`, `PbRangeResponseWire.lean`), the streamed range's reply
(`KV/RangeStream`). Invariant: I-N (an RPC reply's wire content).

`api/etcdserverpb/rpc.proto` (proto3): `RangeResponse range_response = 1;`

A message field is written iff its pointer is non-nil (an empty message included: its tag and a zero
length), as its tag, its size as a varint and its encoding (`codec_field.go`'s `appendMessageInfo`). The
decoder decodes every occurrence of a message field into the same sub-message, allocated at the first
(`consumeMessageInfo`: the occurrences merge), and keeps every other record in the unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `RangeStreamResponse`'s wire content** (I-N: the streamed range's reply chunk): its `RangeResponse`'s presence and content, and the unknown
fields' bytes. -/
structure RangeStreamRespC where
  resp : Option RangeRespC
  uf : List w8

/-- **protobuf's size of a `RangeStreamResponse`.** -/
def rangeStreamRespSize (c : RangeStreamRespC) : Nat :=
  optLenSize (c.resp.map rangeRespSize) + c.uf.length

def rangeStreamRespRecs (c : RangeStreamRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (rangeRespEnc h)) c.resp

/-- **The bytes protobuf-go writes for a `RangeStreamResponse` holding `c`.** -/
def rangeStreamRespEnc (c : RangeStreamRespC) : List w8 := Wire.encode (rangeStreamRespRecs c) c.uf

theorem rangeStreamRespEnc_length (c : RangeStreamRespC) : (rangeStreamRespEnc c).length = rangeStreamRespSize c := by
  rcases c with ⟨h, u⟩
  unfold rangeStreamRespEnc rangeStreamRespRecs rangeStreamRespSize
  cases h <;>
    simp [Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, rangeRespEnc_length, varintSize] <;> omega

/-- **`rangeStreamRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem rangeStreamRespEnc_unfold (c : RangeStreamRespC) :
    rangeStreamRespEnc c =
      (match c.resp with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (rangeRespSize h) ++ rangeRespEnc h)) ++ c.uf := by
  rcases c with ⟨h, u⟩
  cases h <;>
    simp [rangeStreamRespEnc, rangeStreamRespRecs, Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, rangeRespEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def rangeStreamRespApplyK (c : RangeStreamRespC) (p : Nat × Wire.FVal) : Option RangeStreamRespC :=
  match p with
  | (1, .len bs) => (rangeRespDecodeInto (c.resp.getD rangeRespEmpty) bs).map fun h => { c with resp := some h }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def rangeStreamRespFold (oc : Option RangeStreamRespC) (ks : List (Nat × Wire.FVal)) : Option RangeStreamRespC :=
  ks.foldl (fun oc p => oc.bind (rangeStreamRespApplyK · p)) oc

/-- **`bs` decoded into a `RangeStreamResponse` holding `c`** (merging), or `none` where it errs. -/
def rangeStreamRespDecodeInto (c : RangeStreamRespC) (bs : List w8) : Option RangeStreamRespC :=
  (Wire.decode rangeStreamRespSchema bs).bind fun p =>
    (rangeStreamRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def rangeStreamRespEmpty : RangeStreamRespC := ⟨none, []⟩

/-- **`proto.Unmarshal` into a `RangeStreamResponse`.** -/
def rangeStreamRespDecodeC (bs : List w8) : Option RangeStreamRespC := rangeStreamRespDecodeInto rangeStreamRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def rangeStreamRespStep (c : RangeStreamRespC) (num wt : Nat) (bs : List w8) : Option (RangeStreamRespC × List w8) :=
  if Wire.known rangeStreamRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (rangeStreamRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem rangeStreamRespFold_none (ks : List (Nat × Wire.FVal)) : rangeStreamRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [rangeStreamRespFold] using ih

theorem rangeStreamRespApplyK_uf {c c' : RangeStreamRespC} {p : Nat × Wire.FVal} (h : rangeStreamRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold rangeStreamRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem rangeStreamRespApplyK_setuf (c : RangeStreamRespC) (u : List w8) (p : Nat × Wire.FVal) :
    rangeStreamRespApplyK { c with uf := u } p = (rangeStreamRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold rangeStreamRespApplyK
  split
  · cases rangeRespDecodeInto _ _ <;> rfl
  · rfl

theorem rangeStreamRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : RangeStreamRespC) (u : List w8),
    rangeStreamRespFold (some { c with uf := u }) ks = (rangeStreamRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [rangeStreamRespFold, List.foldl_cons, Option.bind_some]
    rw [rangeStreamRespApplyK_setuf]
    cases h : rangeStreamRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (rangeStreamRespApplyK · p)) none ks = none := rangeStreamRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [rangeStreamRespFold] at this
      exact this

theorem rangeStreamRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : RangeStreamRespC),
    rangeStreamRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [rangeStreamRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [rangeStreamRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : rangeStreamRespApplyK c p with
    | none =>
      rw [h1] at h
      have := rangeStreamRespFold_none ks
      simp only [rangeStreamRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, rangeStreamRespApplyK_uf h1]

theorem rangeStreamRespDecodeInto_nil (c : RangeStreamRespC) : rangeStreamRespDecodeInto c [] = some c := by
  simp [rangeStreamRespDecodeInto, Wire.decode_nil, rangeStreamRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem rangeStreamRespDecodeInto_step (c : RangeStreamRespC) (bs : List w8) (hne : bs ≠ []) :
    rangeStreamRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match rangeStreamRespStep c num wt r with
          | none => none
          | some (c', r') => rangeStreamRespDecodeInto c' r' := by
  unfold rangeStreamRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold rangeStreamRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : rangeStreamRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode rangeStreamRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, rangeStreamRespFold, List.foldl_cons, ha]
            have := rangeStreamRespFold_none p.1
            simp only [rangeStreamRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode rangeStreamRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, rangeStreamRespFold, List.foldl_cons, ha]
            have hu := rangeStreamRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (rangeStreamRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode rangeStreamRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [rangeStreamRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : rangeStreamRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def rangeStreamRespUfValid (c : RangeStreamRespC) : Prop :=
  ufWire rangeStreamRespSchema c.uf ∧ (∀ h, c.resp = some h → rangeRespUfValid h)

theorem rangeStreamRespRecs_ok (c : RangeStreamRespC) (hs : rangeStreamRespSize c < 2 ^ 63) :
    ∀ p ∈ rangeStreamRespRecs c, Wire.RecOk rangeStreamRespSchema p := by
  intro p hp
  rcases c with ⟨h, u⟩
  simp only [rangeStreamRespRecs, Wire.optF] at hp
  cases h with
  | none => simp at hp
  | some h =>
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, by simp, by simp [Wire.known, rangeStreamRespSchema, Wire.FVal.wt], ?_⟩
    show (rangeRespEnc h).length < 2 ^ 64
    rw [rangeRespEnc_length]
    simp only [rangeStreamRespSize, Option.map_some, optLenSize] at hs
    omega

/-- **`proto.Unmarshal` decodes a `RangeStreamResponse`'s encoding back to it.** -/
theorem rangeStreamRespDecodeC_enc (c : RangeStreamRespC) (hu : rangeStreamRespUfValid c) (hs : rangeStreamRespSize c < 2 ^ 63) :
    rangeStreamRespDecodeC (rangeStreamRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [rangeStreamRespDecodeC, rangeStreamRespDecodeInto, rangeStreamRespEnc, Wire.decode_encode (rangeStreamRespRecs_ok c hs) hu0]
  rcases c with ⟨h, u⟩
  simp only [Option.bind_some]
  cases h <;> simp only [rangeStreamRespRecs, Wire.optF, List.nil_append, List.append_nil]
  · simp [rangeStreamRespFold, rangeStreamRespEmpty]
  · rename_i h
    have hs' : rangeRespSize h < 2 ^ 63 := by
      simp only [rangeStreamRespSize, Option.map_some, optLenSize] at hs; omega
    have := rangeRespDecodeC_enc h (hu1 h rfl) hs'
    unfold rangeRespDecodeC at this
    simp [rangeStreamRespFold, rangeStreamRespApplyK, rangeStreamRespEmpty, this]

theorem rangeStreamRespStep_drop {c c' : RangeStreamRespC} {num wt : Nat} {bs r : List w8}
    (h : rangeStreamRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold rangeStreamRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : rangeStreamRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_rangeStreamResp (num wt : Nat) :
    Wire.known rangeStreamRespSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, rangeStreamRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem rangeStreamRespStep_len (c : RangeStreamRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    rangeStreamRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (rangeStreamRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold rangeStreamRespStep
  have : Wire.known rangeStreamRespSchema num 2 = true := (known_rangeStreamResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem rangeStreamRespStep_unknown (c : RangeStreamRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    rangeStreamRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold rangeStreamRespStep
  have : Wire.known rangeStreamRespSchema num wt = false := by
    cases hk : Wire.known rangeStreamRespSchema num wt
    · rfl
    · exact absurd ((known_rangeStreamResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem rangeStreamRespStep_size {c c1 : RangeStreamRespC} {num wt : Nat} {r r1 : List w8}
    (h : rangeStreamRespStep c num wt r = some (c1, r1)) :
    rangeStreamRespSize c1 + r1.length ≤ rangeStreamRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [rangeStreamRespStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [rangeStreamRespApplyK] at h
      cases hd : rangeRespDecodeInto (c.resp.getD rangeRespEmpty) (r0.take m) with
      | none => simp [hd] at h
      | some h' =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := rangeRespDecodeInto_size _ _ _ _ (Nat.le_refl _) hd
        rw [hbl] at h1
        have hE : rangeRespSize rangeRespEmpty = 0 := by
          simp [rangeRespSize, rangeRespEmpty, varSize, optLenSize, kvRepSize]
        have h1' : rangeRespSize h' ≤ (c.resp.map rangeRespSize).getD 0 + m := by
          cases hh : c.resp with
          | none =>
            rw [hh] at h1; simp only [Option.getD_none, hE] at h1
            simp only [Option.map_none, Option.getD_none]; omega
          | some h0 =>
            rw [hh] at h1; simp only [Option.getD_some] at h1
            simp only [Option.map_some, Option.getD_some]; omega
        have h2 := optLenSize_le _ _ m h1'
        simp only [rangeStreamRespSize, Option.map_some, List.length_drop]
        omega
  · rw [rangeStreamRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [rangeStreamRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem rangeStreamRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : RangeStreamRespC), bs.length ≤ n →
    rangeStreamRespDecodeInto c bs = some c' → rangeStreamRespSize c' ≤ rangeStreamRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [rangeStreamRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [rangeStreamRespDecodeInto_nil] at h
      cases h; simp
    rw [rangeStreamRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : rangeStreamRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := rangeStreamRespStep_size hst
        have hsuf := (rangeStreamRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `RangeStreamResponse` is no bigger than its bytes.** -/
theorem rangeStreamRespDecodeC_size {bs : List w8} {c : RangeStreamRespC} (h : rangeStreamRespDecodeC bs = some c) :
    rangeStreamRespSize c ≤ bs.length := by
  have := rangeStreamRespDecodeInto_size bs.length bs rangeStreamRespEmpty c (Nat.le_refl _) h
  simpa [rangeStreamRespSize, rangeStreamRespEmpty, optLenSize] using this

/-- The sub-messages' unknown fields are valid. -/
def rangeStreamRespSubValid (c : RangeStreamRespC) : Prop :=
  ∀ h, c.resp = some h → rangeRespUfValid h

theorem rangeStreamRespApplyK_valid {c c1 : RangeStreamRespC} {p : Nat × Wire.FVal} (hc : rangeStreamRespSubValid c)
    (h : rangeStreamRespApplyK c p = some c1) : rangeStreamRespSubValid c1 := by
  unfold rangeStreamRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine rangeRespDecodeInto_valid ?_ hd
    cases hh : c.resp with
    | none =>
      simp only [Option.getD_none]
      exact ⟨.nil, by simp [rangeRespEmpty], by simp [rangeRespEmpty]⟩
    | some h0 => exact hc h0 hh
  · cases h; exact hc

theorem rangeStreamRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : RangeStreamRespC), rangeStreamRespSubValid c →
    rangeStreamRespFold (some c) ks = some c' → rangeStreamRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [rangeStreamRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [rangeStreamRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : rangeStreamRespApplyK c p with
    | none =>
      rw [h1] at h
      have := rangeStreamRespFold_none ks
      simp only [rangeStreamRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (rangeStreamRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem rangeStreamRespDecodeC_valid {bs : List w8} {c : RangeStreamRespC} (h : rangeStreamRespDecodeC bs = some c) :
    rangeStreamRespUfValid c := by
  unfold rangeStreamRespDecodeC rangeStreamRespDecodeInto at h
  cases hd : Wire.decode rangeStreamRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : rangeStreamRespFold (some rangeStreamRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := rangeStreamRespFold_valid p.1 rangeStreamRespEmpty c' (by simp [rangeStreamRespSubValid, rangeStreamRespEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [rangeStreamRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
