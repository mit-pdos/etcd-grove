/-
**The wire format of an `etcdserverpb.AuthEnableResponse`** (#37 S4.3, 2026-12-03; by the S4.1 recipe,
from `PbPutResponseWire.lean` with its `prev_kv` removed): a message with one message field, `header` (a
`ResponseHeader`, `PbRespHeaderWire.lean`).

`api/etcdserverpb/rpc.proto` (proto3): `ResponseHeader header = 1;`

A message field is written iff its pointer is non-nil (an empty message included: its tag and a zero
length), as its tag, its size as a varint and its encoding (`codec_field.go`'s `appendMessageInfo`). The
decoder decodes every occurrence of a message field into the same sub-message, allocated at the first
(`consumeMessageInfo`: the occurrences merge), and keeps every other record in the unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `AuthEnableResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure AuthEnableRespC where
  header : Option HdrC
  uf : List w8

/-- **protobuf's size of a `AuthEnableResponse`.** -/
def authEnableRespSize (c : AuthEnableRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + c.uf.length

def authEnableRespRecs (c : AuthEnableRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header

/-- **The bytes protobuf-go writes for a `AuthEnableResponse` holding `c`.** -/
def authEnableRespEnc (c : AuthEnableRespC) : List w8 := Wire.encode (authEnableRespRecs c) c.uf

theorem authEnableRespEnc_length (c : AuthEnableRespC) : (authEnableRespEnc c).length = authEnableRespSize c := by
  rcases c with ⟨h, u⟩
  unfold authEnableRespEnc authEnableRespRecs authEnableRespSize
  cases h <;>
    simp [Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega

/-- **`authEnableRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authEnableRespEnc_unfold (c : AuthEnableRespC) :
    authEnableRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++ c.uf := by
  rcases c with ⟨h, u⟩
  cases h <;>
    simp [authEnableRespEnc, authEnableRespRecs, Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, hdrEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def authEnableRespApplyK (c : AuthEnableRespC) (p : Nat × Wire.FVal) : Option AuthEnableRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authEnableRespFold (oc : Option AuthEnableRespC) (ks : List (Nat × Wire.FVal)) : Option AuthEnableRespC :=
  ks.foldl (fun oc p => oc.bind (authEnableRespApplyK · p)) oc

/-- **`bs` decoded into a `AuthEnableResponse` holding `c`** (merging), or `none` where it errs. -/
def authEnableRespDecodeInto (c : AuthEnableRespC) (bs : List w8) : Option AuthEnableRespC :=
  (Wire.decode authEnableRespSchema bs).bind fun p =>
    (authEnableRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authEnableRespEmpty : AuthEnableRespC := ⟨none, []⟩

/-- **`proto.Unmarshal` into a `AuthEnableResponse`.** -/
def authEnableRespDecodeC (bs : List w8) : Option AuthEnableRespC := authEnableRespDecodeInto authEnableRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authEnableRespStep (c : AuthEnableRespC) (num wt : Nat) (bs : List w8) : Option (AuthEnableRespC × List w8) :=
  if Wire.known authEnableRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authEnableRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authEnableRespFold_none (ks : List (Nat × Wire.FVal)) : authEnableRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authEnableRespFold] using ih

theorem authEnableRespApplyK_uf {c c' : AuthEnableRespC} {p : Nat × Wire.FVal} (h : authEnableRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold authEnableRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem authEnableRespApplyK_setuf (c : AuthEnableRespC) (u : List w8) (p : Nat × Wire.FVal) :
    authEnableRespApplyK { c with uf := u } p = (authEnableRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authEnableRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl

theorem authEnableRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthEnableRespC) (u : List w8),
    authEnableRespFold (some { c with uf := u }) ks = (authEnableRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authEnableRespFold, List.foldl_cons, Option.bind_some]
    rw [authEnableRespApplyK_setuf]
    cases h : authEnableRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authEnableRespApplyK · p)) none ks = none := authEnableRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authEnableRespFold] at this
      exact this

theorem authEnableRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthEnableRespC),
    authEnableRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [authEnableRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [authEnableRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authEnableRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authEnableRespFold_none ks
      simp only [authEnableRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, authEnableRespApplyK_uf h1]

theorem authEnableRespDecodeInto_nil (c : AuthEnableRespC) : authEnableRespDecodeInto c [] = some c := by
  simp [authEnableRespDecodeInto, Wire.decode_nil, authEnableRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authEnableRespDecodeInto_step (c : AuthEnableRespC) (bs : List w8) (hne : bs ≠ []) :
    authEnableRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authEnableRespStep c num wt r with
          | none => none
          | some (c', r') => authEnableRespDecodeInto c' r' := by
  unfold authEnableRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authEnableRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authEnableRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authEnableRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authEnableRespFold, List.foldl_cons, ha]
            have := authEnableRespFold_none p.1
            simp only [authEnableRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authEnableRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authEnableRespFold, List.foldl_cons, ha]
            have hu := authEnableRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authEnableRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authEnableRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authEnableRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authEnableRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authEnableRespUfValid (c : AuthEnableRespC) : Prop :=
  ufWire authEnableRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem authEnableRespRecs_ok (c : AuthEnableRespC) (hs : authEnableRespSize c < 2 ^ 63) :
    ∀ p ∈ authEnableRespRecs c, Wire.RecOk authEnableRespSchema p := by
  intro p hp
  rcases c with ⟨h, u⟩
  simp only [authEnableRespRecs, Wire.optF] at hp
  cases h with
  | none => simp at hp
  | some h =>
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, by simp, by simp [Wire.known, authEnableRespSchema, Wire.FVal.wt], ?_⟩
    show (hdrEnc h).length < 2 ^ 64
    rw [hdrEnc_length]
    simp only [authEnableRespSize, Option.map_some, optLenSize] at hs
    omega

/-- **`proto.Unmarshal` decodes a `AuthEnableResponse`'s encoding back to it.** -/
theorem authEnableRespDecodeC_enc (c : AuthEnableRespC) (hu : authEnableRespUfValid c) (hs : authEnableRespSize c < 2 ^ 63) :
    authEnableRespDecodeC (authEnableRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [authEnableRespDecodeC, authEnableRespDecodeInto, authEnableRespEnc, Wire.decode_encode (authEnableRespRecs_ok c hs) hu0]
  rcases c with ⟨h, u⟩
  simp only [Option.bind_some]
  cases h <;> simp only [authEnableRespRecs, Wire.optF, List.nil_append, List.append_nil]
  · simp [authEnableRespFold, authEnableRespEmpty]
  · rename_i h
    have := hdrDecodeInto_enc h (hu1 h rfl)
    simp [authEnableRespFold, authEnableRespApplyK, authEnableRespEmpty, this]

theorem authEnableRespStep_drop {c c' : AuthEnableRespC} {num wt : Nat} {bs r : List w8}
    (h : authEnableRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authEnableRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authEnableRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authEnableResp (num wt : Nat) :
    Wire.known authEnableRespSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, authEnableRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authEnableRespStep_len (c : AuthEnableRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authEnableRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authEnableRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authEnableRespStep
  have : Wire.known authEnableRespSchema num 2 = true := (known_authEnableResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authEnableRespStep_unknown (c : AuthEnableRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    authEnableRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authEnableRespStep
  have : Wire.known authEnableRespSchema num wt = false := by
    cases hk : Wire.known authEnableRespSchema num wt
    · rfl
    · exact absurd ((known_authEnableResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authEnableRespStep_size {c c1 : AuthEnableRespC} {num wt : Nat} {r r1 : List w8}
    (h : authEnableRespStep c num wt r = some (c1, r1)) :
    authEnableRespSize c1 + r1.length ≤ authEnableRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [authEnableRespStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [authEnableRespApplyK] at h
      cases hd : hdrDecodeInto (c.header.getD hdrEmpty) (r0.take m) with
      | none => simp [hd] at h
      | some h' =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := hdrDecodeInto_size' hd
        rw [hbl] at h1
        have hE : hdrSize hdrEmpty = 0 := by simp [hdrSize, hdrEmpty, varSize]
        have h1' : hdrSize h' ≤ (c.header.map hdrSize).getD 0 + m := by
          cases hh : c.header with
          | none =>
            rw [hh] at h1; simp only [Option.getD_none, hE] at h1
            simp only [Option.map_none, Option.getD_none]; omega
          | some h0 =>
            rw [hh] at h1; simp only [Option.getD_some] at h1
            simp only [Option.map_some, Option.getD_some]; omega
        have h2 := optLenSize_le _ _ m h1'
        simp only [authEnableRespSize, Option.map_some, List.length_drop]
        omega
  · rw [authEnableRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authEnableRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authEnableRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthEnableRespC), bs.length ≤ n →
    authEnableRespDecodeInto c bs = some c' → authEnableRespSize c' ≤ authEnableRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authEnableRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authEnableRespDecodeInto_nil] at h
      cases h; simp
    rw [authEnableRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authEnableRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authEnableRespStep_size hst
        have hsuf := (authEnableRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthEnableResponse` is no bigger than its bytes.** -/
theorem authEnableRespDecodeC_size {bs : List w8} {c : AuthEnableRespC} (h : authEnableRespDecodeC bs = some c) :
    authEnableRespSize c ≤ bs.length := by
  have := authEnableRespDecodeInto_size bs.length bs authEnableRespEmpty c (Nat.le_refl _) h
  simpa [authEnableRespSize, authEnableRespEmpty, optLenSize] using this

/-- The sub-messages' unknown fields are valid. -/
def authEnableRespSubValid (c : AuthEnableRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem authEnableRespApplyK_valid {c c1 : AuthEnableRespC} {p : Nat × Wire.FVal} (hc : authEnableRespSubValid c)
    (h : authEnableRespApplyK c p = some c1) : authEnableRespSubValid c1 := by
  unfold authEnableRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hc h0 hh
  · cases h; exact hc

theorem authEnableRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthEnableRespC), authEnableRespSubValid c →
    authEnableRespFold (some c) ks = some c' → authEnableRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authEnableRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authEnableRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authEnableRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authEnableRespFold_none ks
      simp only [authEnableRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authEnableRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem authEnableRespDecodeC_valid {bs : List w8} {c : AuthEnableRespC} (h : authEnableRespDecodeC bs = some c) :
    authEnableRespUfValid c := by
  unfold authEnableRespDecodeC authEnableRespDecodeInto at h
  cases hd : Wire.decode authEnableRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authEnableRespFold (some authEnableRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authEnableRespFold_valid p.1 authEnableRespEmpty c' (by simp [authEnableRespSubValid, authEnableRespEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [authEnableRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
