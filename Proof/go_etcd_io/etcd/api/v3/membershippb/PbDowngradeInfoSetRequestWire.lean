/-
**The wire format of a `membershippb.DowngradeInfoSetRequest`** (#37 IRR step 1, 2026-12-04: `etcdserverpb.DowngradeInfo`'s
files renamed, pb37-h-s43q's batch I, themselves `PbDowngradeRequestWire.lean` with its enum a `bool`, as
`AuthStatusResponse`'s `enabled`): `enabled` (`bool`), `ver` (a proto3 `string`).

`api/membershippb/membership.proto` (proto3):
`bool enabled = 1;  string ver = 2;`

The bool is written as the varint `1` if set (`boolF`), read back as `v != 0`. The string, as `AuthenticateRequest`'s:
written as a `bytes` field (iff non-empty), checked valid UTF-8 on both sides (the encoder appends it and then fails,
the decoder fails: `downgradeInfoSetReqApplyK`'s `none`). So a content marshals iff its string is valid UTF-8
(`downgradeInfoSetReqStrOk`), and the round trip `downgradeInfoSetReqDecodeC_enc` takes it; the decoded size is at most the bytes.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **A `DowngradeInfoSetRequest`'s wire content**: the bool, the string's bytes and the unknown fields' bytes. -/
structure DowngradeInfoSetReqC where
  enabled : Bool
  ver : List w8
  uf : List w8

/-- The string is UTF-8 (what a content needs to marshal). -/
def downgradeInfoSetReqStrOk (c : DowngradeInfoSetReqC) : Prop :=
  utf8Valid c.ver = true

/-- **protobuf's size of a `DowngradeInfoSetRequest`.** -/
def downgradeInfoSetReqSize (c : DowngradeInfoSetReqC) : Nat :=
  (if c.enabled then 2 else 0) + EtcdPb.lenSize c.ver + c.uf.length

def downgradeInfoSetReqRecs (c : DowngradeInfoSetReqC) : List (Nat × Wire.FVal) :=
  boolF 1 c.enabled ++ lenF 2 c.ver

/-- **The bytes protobuf-go writes for a `DowngradeInfoSetRequest` holding `c`** (for a valid string). -/
def downgradeInfoSetReqEnc (c : DowngradeInfoSetReqC) : List w8 := Wire.encode (downgradeInfoSetReqRecs c) c.uf

theorem downgradeInfoSetReqEnc_length (c : DowngradeInfoSetReqC) : (downgradeInfoSetReqEnc c).length = downgradeInfoSetReqSize c := by
  unfold downgradeInfoSetReqEnc downgradeInfoSetReqRecs downgradeInfoSetReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [boolF_length 1 (by decide), lenF_length 2 (by decide)]

/-- **`downgradeInfoSetReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem downgradeInfoSetReqEnc_unfold (c : DowngradeInfoSetReqC) :
    downgradeInfoSetReqEnc c =
      (if c.enabled then Wire.tag 1 0 ++ varintEnc 1 else []) ++
      (if c.ver = [] then [] else Wire.tag 2 2 ++ (varintEnc c.ver.length ++ c.ver)) ++ c.uf := by
  unfold downgradeInfoSetReqEnc downgradeInfoSetReqRecs Wire.encode
  simp only [Wire.encFields_append, alarmMem_encFields_lenF, alarmMem_encFields_boolF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the bool `v != 0`; the
string overwritten if valid UTF-8), or `none` where it is not UTF-8. -/
def downgradeInfoSetReqApplyK (c : DowngradeInfoSetReqC) (p : Nat × Wire.FVal) : Option DowngradeInfoSetReqC :=
  match p with
  | (1, .varint n) => some { c with enabled := decide (n ≠ 0) }
  | (2, .len bs) => if utf8Valid bs then some { c with ver := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def downgradeInfoSetReqFold (oc : Option DowngradeInfoSetReqC) (ks : List (Nat × Wire.FVal)) : Option DowngradeInfoSetReqC :=
  ks.foldl (fun oc p => oc.bind (downgradeInfoSetReqApplyK · p)) oc

/-- **`bs` decoded into a `DowngradeInfoSetRequest` holding `c`** (merging), or `none` where it errs. -/
def downgradeInfoSetReqDecodeInto (c : DowngradeInfoSetReqC) (bs : List w8) : Option DowngradeInfoSetReqC :=
  (Wire.decode downgradeInfoSetReqSchema bs).bind fun p =>
    (downgradeInfoSetReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def downgradeInfoSetReqEmpty : DowngradeInfoSetReqC := ⟨false, [], []⟩

/-- **`proto.Unmarshal` into a `DowngradeInfoSetRequest`.** -/
def downgradeInfoSetReqDecodeC (bs : List w8) : Option DowngradeInfoSetReqC := downgradeInfoSetReqDecodeInto downgradeInfoSetReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def downgradeInfoSetReqStep (c : DowngradeInfoSetReqC) (num wt : Nat) (bs : List w8) : Option (DowngradeInfoSetReqC × List w8) :=
  if Wire.known downgradeInfoSetReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (downgradeInfoSetReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem downgradeInfoSetReqFold_none (ks : List (Nat × Wire.FVal)) : downgradeInfoSetReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [downgradeInfoSetReqFold] using ih

theorem downgradeInfoSetReqApplyK_uf {c c' : DowngradeInfoSetReqC} {p : Nat × Wire.FVal}
    (h : downgradeInfoSetReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold downgradeInfoSetReqApplyK at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem downgradeInfoSetReqApplyK_setuf (c : DowngradeInfoSetReqC) (u : List w8) (p : Nat × Wire.FVal) :
    downgradeInfoSetReqApplyK { c with uf := u } p =
      (downgradeInfoSetReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold downgradeInfoSetReqApplyK
  split
  · rfl
  · split <;> rfl
  · rfl

theorem downgradeInfoSetReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : DowngradeInfoSetReqC) (u : List w8),
    downgradeInfoSetReqFold (some { c with uf := u }) ks =
      (downgradeInfoSetReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [downgradeInfoSetReqFold, List.foldl_cons, Option.bind_some]
    rw [downgradeInfoSetReqApplyK_setuf]
    cases h : downgradeInfoSetReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (downgradeInfoSetReqApplyK · p)) none ks = none :=
        downgradeInfoSetReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [downgradeInfoSetReqFold] at this
      exact this

theorem downgradeInfoSetReqDecodeInto_nil (c : DowngradeInfoSetReqC) : downgradeInfoSetReqDecodeInto c [] = some c := by
  simp [downgradeInfoSetReqDecodeInto, Wire.decode_nil, downgradeInfoSetReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem downgradeInfoSetReqDecodeInto_step (c : DowngradeInfoSetReqC) (bs : List w8) (hne : bs ≠ []) :
    downgradeInfoSetReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match downgradeInfoSetReqStep c num wt r with
          | none => none
          | some (c', r') => downgradeInfoSetReqDecodeInto c' r' := by
  unfold downgradeInfoSetReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold downgradeInfoSetReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : downgradeInfoSetReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode downgradeInfoSetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeInfoSetReqFold, List.foldl_cons, ha]
            have := downgradeInfoSetReqFold_none p.1
            simp only [downgradeInfoSetReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode downgradeInfoSetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeInfoSetReqFold, List.foldl_cons, ha]
            have hu := downgradeInfoSetReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (downgradeInfoSetReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode downgradeInfoSetReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [downgradeInfoSetReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : downgradeInfoSetReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def downgradeInfoSetReqUfValid (c : DowngradeInfoSetReqC) : Prop :=
  ufWire downgradeInfoSetReqSchema c.uf

theorem downgradeInfoSetReqRecs_ok (c : DowngradeInfoSetReqC) (hs : downgradeInfoSetReqSize c < 2 ^ 63) :
    ∀ p ∈ downgradeInfoSetReqRecs c, Wire.RecOk downgradeInfoSetReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, u⟩
  simp only [downgradeInfoSetReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeInfoSetReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [downgradeInfoSetReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeInfoSetReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem downgradeInfoSetReqFold_append (oc : Option DowngradeInfoSetReqC) (a b : List (Nat × Wire.FVal)) :
    downgradeInfoSetReqFold oc (a ++ b) = downgradeInfoSetReqFold (downgradeInfoSetReqFold oc a) b := by
  simp [downgradeInfoSetReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `DowngradeInfoSetRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem downgradeInfoSetReqDecodeC_enc (c : DowngradeInfoSetReqC) (hu : downgradeInfoSetReqUfValid c)
    (he : downgradeInfoSetReqStrOk c) (hs : downgradeInfoSetReqSize c < 2 ^ 63) :
    downgradeInfoSetReqDecodeC (downgradeInfoSetReqEnc c) = some c := by
  have hu0 := hu
  rw [downgradeInfoSetReqDecodeC, downgradeInfoSetReqDecodeInto, downgradeInfoSetReqEnc,
    Wire.decode_encode (downgradeInfoSetReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, u⟩
  have hw : utf8Valid w = true := he
  simp only [Option.bind_some, downgradeInfoSetReqRecs, downgradeInfoSetReqFold_append]
  have e4 : ∀ c0 : DowngradeInfoSetReqC, downgradeInfoSetReqFold (some c0) (boolF 1 e) =
      some { c0 with enabled := if e then true else c0.enabled } := by
    intro c0
    unfold boolF
    cases e <;> simp [downgradeInfoSetReqFold, downgradeInfoSetReqApplyK]
  have e5 : ∀ c0 : DowngradeInfoSetReqC, downgradeInfoSetReqFold (some c0) (lenF 2 w) =
      some { c0 with ver := if w = [] then c0.ver else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [downgradeInfoSetReqFold]
    · simp only [hd, ite_false, downgradeInfoSetReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        downgradeInfoSetReqApplyK, hw, ite_true]
  rw [e4, e5]
  simp only [Option.map_some, Option.some.injEq, downgradeInfoSetReqEmpty, List.nil_append]
  congr 1
  · cases e <;> rfl
  · exact alarmMem_ite_nil w

theorem downgradeInfoSetReqStep_drop {c c' : DowngradeInfoSetReqC} {num wt : Nat} {bs r : List w8}
    (h : downgradeInfoSetReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold downgradeInfoSetReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : downgradeInfoSetReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_downgradeInfoSetReq (num wt : Nat) :
    Wire.known downgradeInfoSetReqSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) := by
  simp only [Wire.known, downgradeInfoSetReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem downgradeInfoSetReqStep_var (c : DowngradeInfoSetReqC) (bs : List w8) :
    downgradeInfoSetReqStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with enabled := decide (p.1 ≠ 0) }, p.2) := by
  unfold downgradeInfoSetReqStep
  have : Wire.known downgradeInfoSetReqSchema 1 0 = true := (known_downgradeInfoSetReq 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem downgradeInfoSetReqStep_len (c : DowngradeInfoSetReqC) (bs : List w8) :
    downgradeInfoSetReqStep c 2 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (downgradeInfoSetReqApplyK c (2, .len body)).map fun c' => (c', r) := by
  unfold downgradeInfoSetReqStep
  have : Wire.known downgradeInfoSetReqSchema 2 2 = true := (known_downgradeInfoSetReq 2 2).2 (Or.inr ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem downgradeInfoSetReqStep_unknown (c : DowngradeInfoSetReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2))) :
    downgradeInfoSetReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold downgradeInfoSetReqStep
  have : Wire.known downgradeInfoSetReqSchema num wt = false := by
    cases hk : Wire.known downgradeInfoSetReqSchema num wt
    · rfl
    · exact absurd ((known_downgradeInfoSetReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem downgradeInfoSetReqStep_size {c c1 : DowngradeInfoSetReqC} {num wt : Nat} {r r1 : List w8}
    (h : downgradeInfoSetReqStep c num wt r = some (c1, r1)) :
    downgradeInfoSetReqSize c1 + r1.length ≤ downgradeInfoSetReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [downgradeInfoSetReqStep_var c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hpx := varintSize_pos1 x
        have hb1 : (if decide (x ≠ 0) = true then 2 else 0) ≤ 2 := by split <;> omega
        have hb2 : 0 ≤ (if c.enabled = true then 2 else 0) := Nat.zero_le _
        simp only [downgradeInfoSetReqSize]
        omega
    · rw [downgradeInfoSetReqStep_len c] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        simp only [downgradeInfoSetReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lenSize_le (r0.take m)
          rw [hbl] at hb
          simp only [downgradeInfoSetReqSize, List.length_drop]
          omega
        · simp at h
  · rw [downgradeInfoSetReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [downgradeInfoSetReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem downgradeInfoSetReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DowngradeInfoSetReqC), bs.length ≤ n →
    downgradeInfoSetReqDecodeInto c bs = some c' → downgradeInfoSetReqSize c' ≤ downgradeInfoSetReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [downgradeInfoSetReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [downgradeInfoSetReqDecodeInto_nil] at h
      cases h; simp
    rw [downgradeInfoSetReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : downgradeInfoSetReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := downgradeInfoSetReqStep_size hst
        have hsuf := (downgradeInfoSetReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem downgradeInfoSetReqSize_empty : downgradeInfoSetReqSize downgradeInfoSetReqEmpty = 0 := by
  simp [downgradeInfoSetReqSize, downgradeInfoSetReqEmpty, EtcdPb.lenSize, varSize]

/-- **`proto.Unmarshal`'s `DowngradeInfoSetRequest` is no bigger than its bytes.** -/
theorem downgradeInfoSetReqDecodeC_size {bs : List w8} {c : DowngradeInfoSetReqC} (h : downgradeInfoSetReqDecodeC bs = some c) :
    downgradeInfoSetReqSize c ≤ bs.length := by
  have := downgradeInfoSetReqDecodeInto_size bs.length bs downgradeInfoSetReqEmpty c (Nat.le_refl _) h
  rw [downgradeInfoSetReqSize_empty] at this
  omega

/-- The string is UTF-8. -/
def downgradeInfoSetReqSubValid (c : DowngradeInfoSetReqC) : Prop := downgradeInfoSetReqStrOk c

theorem downgradeInfoSetReqApplyK_valid {c c1 : DowngradeInfoSetReqC} {p : Nat × Wire.FVal}
    (hc : downgradeInfoSetReqSubValid c) (h : downgradeInfoSetReqApplyK c p = some c1) : downgradeInfoSetReqSubValid c1 := by
  unfold downgradeInfoSetReqApplyK at h
  unfold downgradeInfoSetReqSubValid downgradeInfoSetReqStrOk at hc ⊢
  split at h
  · cases h; exact hc
  · split at h
    · cases h; assumption
    · cases h
  · cases h; exact hc

theorem downgradeInfoSetReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DowngradeInfoSetReqC),
    downgradeInfoSetReqSubValid c → downgradeInfoSetReqFold (some c) ks = some c' → downgradeInfoSetReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [downgradeInfoSetReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [downgradeInfoSetReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : downgradeInfoSetReqApplyK c p with
    | none =>
      rw [h1] at h
      have := downgradeInfoSetReqFold_none ks
      simp only [downgradeInfoSetReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (downgradeInfoSetReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its string is UTF-8. -/
theorem downgradeInfoSetReqDecodeC_valid {bs : List w8} {c : DowngradeInfoSetReqC} (h : downgradeInfoSetReqDecodeC bs = some c) :
    downgradeInfoSetReqUfValid c ∧ downgradeInfoSetReqStrOk c := by
  unfold downgradeInfoSetReqDecodeC downgradeInfoSetReqDecodeInto at h
  cases hd : Wire.decode downgradeInfoSetReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeInfoSetReqFold (some downgradeInfoSetReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := downgradeInfoSetReqFold_valid p.1 downgradeInfoSetReqEmpty c'
        (by simp [downgradeInfoSetReqSubValid, downgradeInfoSetReqStrOk, downgradeInfoSetReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [downgradeInfoSetReqEmpty, downgradeInfoSetReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a set bool and a non-empty
string of `src` overwrite `c`'s, `src`'s unknown fields appended. -/
def downgradeInfoSetReqMergeC (c src : DowngradeInfoSetReqC) : DowngradeInfoSetReqC :=
  ⟨if src.enabled then true else c.enabled, if src.ver = [] then c.ver else src.ver,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DowngradeInfoSetRequest{}`) holds exactly `src`. -/
theorem downgradeInfoSetReqMergeC_empty (src : DowngradeInfoSetReqC) : downgradeInfoSetReqMergeC downgradeInfoSetReqEmpty src = src := by
  rcases src with ⟨e, w, u⟩
  simp only [downgradeInfoSetReqMergeC, downgradeInfoSetReqEmpty, List.nil_append]
  congr 1
  · cases e <;> rfl
  · exact alarmMem_ite_nil w

end EtcdPb
end EtcdGrove
end Perennial
