/-
**The wire format of an `etcdserverpb.AuthRoleRevokePermissionResponse`** (#37 S4.3, 2026-12-03; by the S4.1 recipe,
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

/-- **A `AuthRoleRevokePermissionResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure AuthRoleRevokePermissionRespC where
  header : Option HdrC
  uf : List w8

/-- **protobuf's size of a `AuthRoleRevokePermissionResponse`.** -/
def authRoleRevokePermissionRespSize (c : AuthRoleRevokePermissionRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + c.uf.length

def authRoleRevokePermissionRespRecs (c : AuthRoleRevokePermissionRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header

/-- **The bytes protobuf-go writes for a `AuthRoleRevokePermissionResponse` holding `c`.** -/
def authRoleRevokePermissionRespEnc (c : AuthRoleRevokePermissionRespC) : List w8 := Wire.encode (authRoleRevokePermissionRespRecs c) c.uf

theorem authRoleRevokePermissionRespEnc_length (c : AuthRoleRevokePermissionRespC) : (authRoleRevokePermissionRespEnc c).length = authRoleRevokePermissionRespSize c := by
  rcases c with ⟨h, u⟩
  unfold authRoleRevokePermissionRespEnc authRoleRevokePermissionRespRecs authRoleRevokePermissionRespSize
  cases h <;>
    simp [Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega

/-- **`authRoleRevokePermissionRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleRevokePermissionRespEnc_unfold (c : AuthRoleRevokePermissionRespC) :
    authRoleRevokePermissionRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++ c.uf := by
  rcases c with ⟨h, u⟩
  cases h <;>
    simp [authRoleRevokePermissionRespEnc, authRoleRevokePermissionRespRecs, Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, hdrEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def authRoleRevokePermissionRespApplyK (c : AuthRoleRevokePermissionRespC) (p : Nat × Wire.FVal) : Option AuthRoleRevokePermissionRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleRevokePermissionRespFold (oc : Option AuthRoleRevokePermissionRespC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleRevokePermissionRespC :=
  ks.foldl (fun oc p => oc.bind (authRoleRevokePermissionRespApplyK · p)) oc

/-- **`bs` decoded into a `AuthRoleRevokePermissionResponse` holding `c`** (merging), or `none` where it errs. -/
def authRoleRevokePermissionRespDecodeInto (c : AuthRoleRevokePermissionRespC) (bs : List w8) : Option AuthRoleRevokePermissionRespC :=
  (Wire.decode authRoleRevokePermissionRespSchema bs).bind fun p =>
    (authRoleRevokePermissionRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleRevokePermissionRespEmpty : AuthRoleRevokePermissionRespC := ⟨none, []⟩

/-- **`proto.Unmarshal` into a `AuthRoleRevokePermissionResponse`.** -/
def authRoleRevokePermissionRespDecodeC (bs : List w8) : Option AuthRoleRevokePermissionRespC := authRoleRevokePermissionRespDecodeInto authRoleRevokePermissionRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleRevokePermissionRespStep (c : AuthRoleRevokePermissionRespC) (num wt : Nat) (bs : List w8) : Option (AuthRoleRevokePermissionRespC × List w8) :=
  if Wire.known authRoleRevokePermissionRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleRevokePermissionRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleRevokePermissionRespFold_none (ks : List (Nat × Wire.FVal)) : authRoleRevokePermissionRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleRevokePermissionRespFold] using ih

theorem authRoleRevokePermissionRespApplyK_uf {c c' : AuthRoleRevokePermissionRespC} {p : Nat × Wire.FVal} (h : authRoleRevokePermissionRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold authRoleRevokePermissionRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem authRoleRevokePermissionRespApplyK_setuf (c : AuthRoleRevokePermissionRespC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleRevokePermissionRespApplyK { c with uf := u } p = (authRoleRevokePermissionRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleRevokePermissionRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl

theorem authRoleRevokePermissionRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleRevokePermissionRespC) (u : List w8),
    authRoleRevokePermissionRespFold (some { c with uf := u }) ks = (authRoleRevokePermissionRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleRevokePermissionRespFold, List.foldl_cons, Option.bind_some]
    rw [authRoleRevokePermissionRespApplyK_setuf]
    cases h : authRoleRevokePermissionRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleRevokePermissionRespApplyK · p)) none ks = none := authRoleRevokePermissionRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleRevokePermissionRespFold] at this
      exact this

theorem authRoleRevokePermissionRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleRevokePermissionRespC),
    authRoleRevokePermissionRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [authRoleRevokePermissionRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [authRoleRevokePermissionRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleRevokePermissionRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleRevokePermissionRespFold_none ks
      simp only [authRoleRevokePermissionRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, authRoleRevokePermissionRespApplyK_uf h1]

theorem authRoleRevokePermissionRespDecodeInto_nil (c : AuthRoleRevokePermissionRespC) : authRoleRevokePermissionRespDecodeInto c [] = some c := by
  simp [authRoleRevokePermissionRespDecodeInto, Wire.decode_nil, authRoleRevokePermissionRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleRevokePermissionRespDecodeInto_step (c : AuthRoleRevokePermissionRespC) (bs : List w8) (hne : bs ≠ []) :
    authRoleRevokePermissionRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleRevokePermissionRespStep c num wt r with
          | none => none
          | some (c', r') => authRoleRevokePermissionRespDecodeInto c' r' := by
  unfold authRoleRevokePermissionRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleRevokePermissionRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleRevokePermissionRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleRevokePermissionRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleRevokePermissionRespFold, List.foldl_cons, ha]
            have := authRoleRevokePermissionRespFold_none p.1
            simp only [authRoleRevokePermissionRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleRevokePermissionRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleRevokePermissionRespFold, List.foldl_cons, ha]
            have hu := authRoleRevokePermissionRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleRevokePermissionRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleRevokePermissionRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleRevokePermissionRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleRevokePermissionRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleRevokePermissionRespUfValid (c : AuthRoleRevokePermissionRespC) : Prop :=
  ufWire authRoleRevokePermissionRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem authRoleRevokePermissionRespRecs_ok (c : AuthRoleRevokePermissionRespC) (hs : authRoleRevokePermissionRespSize c < 2 ^ 63) :
    ∀ p ∈ authRoleRevokePermissionRespRecs c, Wire.RecOk authRoleRevokePermissionRespSchema p := by
  intro p hp
  rcases c with ⟨h, u⟩
  simp only [authRoleRevokePermissionRespRecs, Wire.optF] at hp
  cases h with
  | none => simp at hp
  | some h =>
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, by simp, by simp [Wire.known, authRoleRevokePermissionRespSchema, Wire.FVal.wt], ?_⟩
    show (hdrEnc h).length < 2 ^ 64
    rw [hdrEnc_length]
    simp only [authRoleRevokePermissionRespSize, Option.map_some, optLenSize] at hs
    omega

/-- **`proto.Unmarshal` decodes a `AuthRoleRevokePermissionResponse`'s encoding back to it.** -/
theorem authRoleRevokePermissionRespDecodeC_enc (c : AuthRoleRevokePermissionRespC) (hu : authRoleRevokePermissionRespUfValid c) (hs : authRoleRevokePermissionRespSize c < 2 ^ 63) :
    authRoleRevokePermissionRespDecodeC (authRoleRevokePermissionRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [authRoleRevokePermissionRespDecodeC, authRoleRevokePermissionRespDecodeInto, authRoleRevokePermissionRespEnc, Wire.decode_encode (authRoleRevokePermissionRespRecs_ok c hs) hu0]
  rcases c with ⟨h, u⟩
  simp only [Option.bind_some]
  cases h <;> simp only [authRoleRevokePermissionRespRecs, Wire.optF, List.nil_append, List.append_nil]
  · simp [authRoleRevokePermissionRespFold, authRoleRevokePermissionRespEmpty]
  · rename_i h
    have := hdrDecodeInto_enc h (hu1 h rfl)
    simp [authRoleRevokePermissionRespFold, authRoleRevokePermissionRespApplyK, authRoleRevokePermissionRespEmpty, this]

theorem authRoleRevokePermissionRespStep_drop {c c' : AuthRoleRevokePermissionRespC} {num wt : Nat} {bs r : List w8}
    (h : authRoleRevokePermissionRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleRevokePermissionRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleRevokePermissionRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleRevokePermissionResp (num wt : Nat) :
    Wire.known authRoleRevokePermissionRespSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, authRoleRevokePermissionRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleRevokePermissionRespStep_len (c : AuthRoleRevokePermissionRespC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authRoleRevokePermissionRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleRevokePermissionRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleRevokePermissionRespStep
  have : Wire.known authRoleRevokePermissionRespSchema num 2 = true := (known_authRoleRevokePermissionResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleRevokePermissionRespStep_unknown (c : AuthRoleRevokePermissionRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    authRoleRevokePermissionRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleRevokePermissionRespStep
  have : Wire.known authRoleRevokePermissionRespSchema num wt = false := by
    cases hk : Wire.known authRoleRevokePermissionRespSchema num wt
    · rfl
    · exact absurd ((known_authRoleRevokePermissionResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authRoleRevokePermissionRespStep_size {c c1 : AuthRoleRevokePermissionRespC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleRevokePermissionRespStep c num wt r = some (c1, r1)) :
    authRoleRevokePermissionRespSize c1 + r1.length ≤ authRoleRevokePermissionRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [authRoleRevokePermissionRespStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      subst hn
      simp only [authRoleRevokePermissionRespApplyK] at h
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
        simp only [authRoleRevokePermissionRespSize, Option.map_some, List.length_drop]
        omega
  · rw [authRoleRevokePermissionRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleRevokePermissionRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleRevokePermissionRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleRevokePermissionRespC), bs.length ≤ n →
    authRoleRevokePermissionRespDecodeInto c bs = some c' → authRoleRevokePermissionRespSize c' ≤ authRoleRevokePermissionRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleRevokePermissionRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleRevokePermissionRespDecodeInto_nil] at h
      cases h; simp
    rw [authRoleRevokePermissionRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleRevokePermissionRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleRevokePermissionRespStep_size hst
        have hsuf := (authRoleRevokePermissionRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleRevokePermissionResponse` is no bigger than its bytes.** -/
theorem authRoleRevokePermissionRespDecodeC_size {bs : List w8} {c : AuthRoleRevokePermissionRespC} (h : authRoleRevokePermissionRespDecodeC bs = some c) :
    authRoleRevokePermissionRespSize c ≤ bs.length := by
  have := authRoleRevokePermissionRespDecodeInto_size bs.length bs authRoleRevokePermissionRespEmpty c (Nat.le_refl _) h
  simpa [authRoleRevokePermissionRespSize, authRoleRevokePermissionRespEmpty, optLenSize] using this

/-- The sub-messages' unknown fields are valid. -/
def authRoleRevokePermissionRespSubValid (c : AuthRoleRevokePermissionRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem authRoleRevokePermissionRespApplyK_valid {c c1 : AuthRoleRevokePermissionRespC} {p : Nat × Wire.FVal} (hc : authRoleRevokePermissionRespSubValid c)
    (h : authRoleRevokePermissionRespApplyK c p = some c1) : authRoleRevokePermissionRespSubValid c1 := by
  unfold authRoleRevokePermissionRespApplyK at h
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

theorem authRoleRevokePermissionRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleRevokePermissionRespC), authRoleRevokePermissionRespSubValid c →
    authRoleRevokePermissionRespFold (some c) ks = some c' → authRoleRevokePermissionRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleRevokePermissionRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleRevokePermissionRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleRevokePermissionRespApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleRevokePermissionRespFold_none ks
      simp only [authRoleRevokePermissionRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleRevokePermissionRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem authRoleRevokePermissionRespDecodeC_valid {bs : List w8} {c : AuthRoleRevokePermissionRespC} (h : authRoleRevokePermissionRespDecodeC bs = some c) :
    authRoleRevokePermissionRespUfValid c := by
  unfold authRoleRevokePermissionRespDecodeC authRoleRevokePermissionRespDecodeInto at h
  cases hd : Wire.decode authRoleRevokePermissionRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleRevokePermissionRespFold (some authRoleRevokePermissionRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleRevokePermissionRespFold_valid p.1 authRoleRevokePermissionRespEmpty c' (by simp [authRoleRevokePermissionRespSubValid, authRoleRevokePermissionRespEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [authRoleRevokePermissionRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
