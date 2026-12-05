/-
**The wire format of an `etcdserverpb.DowngradeInfo`** (#37 S4.3 batch I, 2026-12-04; `PbDowngradeRequestWire.lean`
with its enum a `bool`, as `AuthStatusResponse`'s `enabled`): `enabled` (`bool`), `targetVersion` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`bool enabled = 1;  string targetVersion = 2;`

The bool is written as the varint `1` if set (`boolF`), read back as `v != 0`. The string, as `AuthenticateRequest`'s:
written as a `bytes` field (iff non-empty), checked valid UTF-8 on both sides (the encoder appends it and then fails,
the decoder fails: `downgradeInfoApplyK`'s `none`). So a content marshals iff its string is valid UTF-8
(`downgradeInfoStrOk`), and the round trip `downgradeInfoDecodeC_enc` takes it; the decoded size is at most the bytes.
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

/-- **A `DowngradeInfo`'s wire content**: the bool, the string's bytes and the unknown fields' bytes. -/
structure DowngradeInfoC where
  enabled : Bool
  targetVersion : List w8
  uf : List w8

/-- The string is UTF-8 (what a content needs to marshal). -/
def downgradeInfoStrOk (c : DowngradeInfoC) : Prop :=
  utf8Valid c.targetVersion = true

/-- **protobuf's size of a `DowngradeInfo`.** -/
def downgradeInfoSize (c : DowngradeInfoC) : Nat :=
  (if c.enabled then 2 else 0) + EtcdPb.lenSize c.targetVersion + c.uf.length

def downgradeInfoRecs (c : DowngradeInfoC) : List (Nat × Wire.FVal) :=
  boolF 1 c.enabled ++ lenF 2 c.targetVersion

/-- **The bytes protobuf-go writes for a `DowngradeInfo` holding `c`** (for a valid string). -/
def downgradeInfoEnc (c : DowngradeInfoC) : List w8 := Wire.encode (downgradeInfoRecs c) c.uf

theorem downgradeInfoEnc_length (c : DowngradeInfoC) : (downgradeInfoEnc c).length = downgradeInfoSize c := by
  unfold downgradeInfoEnc downgradeInfoRecs downgradeInfoSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [boolF_length 1 (by decide), lenF_length 2 (by decide)]

/-- **`downgradeInfoEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem downgradeInfoEnc_unfold (c : DowngradeInfoC) :
    downgradeInfoEnc c =
      (if c.enabled then Wire.tag 1 0 ++ varintEnc 1 else []) ++
      (if c.targetVersion = [] then [] else Wire.tag 2 2 ++ (varintEnc c.targetVersion.length ++ c.targetVersion)) ++ c.uf := by
  unfold downgradeInfoEnc downgradeInfoRecs Wire.encode
  simp only [Wire.encFields_append, alarmMem_encFields_lenF, alarmMem_encFields_boolF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the bool `v != 0`; the
string overwritten if valid UTF-8), or `none` where it is not UTF-8. -/
def downgradeInfoApplyK (c : DowngradeInfoC) (p : Nat × Wire.FVal) : Option DowngradeInfoC :=
  match p with
  | (1, .varint n) => some { c with enabled := decide (n ≠ 0) }
  | (2, .len bs) => if utf8Valid bs then some { c with targetVersion := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def downgradeInfoFold (oc : Option DowngradeInfoC) (ks : List (Nat × Wire.FVal)) : Option DowngradeInfoC :=
  ks.foldl (fun oc p => oc.bind (downgradeInfoApplyK · p)) oc

/-- **`bs` decoded into a `DowngradeInfo` holding `c`** (merging), or `none` where it errs. -/
def downgradeInfoDecodeInto (c : DowngradeInfoC) (bs : List w8) : Option DowngradeInfoC :=
  (Wire.decode downgradeInfoSchema bs).bind fun p =>
    (downgradeInfoFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def downgradeInfoEmpty : DowngradeInfoC := ⟨false, [], []⟩

/-- **`proto.Unmarshal` into a `DowngradeInfo`.** -/
def downgradeInfoDecodeC (bs : List w8) : Option DowngradeInfoC := downgradeInfoDecodeInto downgradeInfoEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def downgradeInfoStep (c : DowngradeInfoC) (num wt : Nat) (bs : List w8) : Option (DowngradeInfoC × List w8) :=
  if Wire.known downgradeInfoSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (downgradeInfoApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem downgradeInfoFold_none (ks : List (Nat × Wire.FVal)) : downgradeInfoFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [downgradeInfoFold] using ih

theorem downgradeInfoApplyK_uf {c c' : DowngradeInfoC} {p : Nat × Wire.FVal}
    (h : downgradeInfoApplyK c p = some c') : c'.uf = c.uf := by
  unfold downgradeInfoApplyK at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem downgradeInfoApplyK_setuf (c : DowngradeInfoC) (u : List w8) (p : Nat × Wire.FVal) :
    downgradeInfoApplyK { c with uf := u } p =
      (downgradeInfoApplyK c p).map fun c' => { c' with uf := u } := by
  unfold downgradeInfoApplyK
  split
  · rfl
  · split <;> rfl
  · rfl

theorem downgradeInfoFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : DowngradeInfoC) (u : List w8),
    downgradeInfoFold (some { c with uf := u }) ks =
      (downgradeInfoFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [downgradeInfoFold, List.foldl_cons, Option.bind_some]
    rw [downgradeInfoApplyK_setuf]
    cases h : downgradeInfoApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (downgradeInfoApplyK · p)) none ks = none :=
        downgradeInfoFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [downgradeInfoFold] at this
      exact this

theorem downgradeInfoDecodeInto_nil (c : DowngradeInfoC) : downgradeInfoDecodeInto c [] = some c := by
  simp [downgradeInfoDecodeInto, Wire.decode_nil, downgradeInfoFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem downgradeInfoDecodeInto_step (c : DowngradeInfoC) (bs : List w8) (hne : bs ≠ []) :
    downgradeInfoDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match downgradeInfoStep c num wt r with
          | none => none
          | some (c', r') => downgradeInfoDecodeInto c' r' := by
  unfold downgradeInfoDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold downgradeInfoStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : downgradeInfoApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode downgradeInfoSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeInfoFold, List.foldl_cons, ha]
            have := downgradeInfoFold_none p.1
            simp only [downgradeInfoFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode downgradeInfoSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeInfoFold, List.foldl_cons, ha]
            have hu := downgradeInfoApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (downgradeInfoApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode downgradeInfoSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [downgradeInfoFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : downgradeInfoFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def downgradeInfoUfValid (c : DowngradeInfoC) : Prop :=
  ufWire downgradeInfoSchema c.uf

theorem downgradeInfoRecs_ok (c : DowngradeInfoC) (hs : downgradeInfoSize c < 2 ^ 63) :
    ∀ p ∈ downgradeInfoRecs c, Wire.RecOk downgradeInfoSchema p := by
  intro p hp
  rcases c with ⟨e, w, u⟩
  simp only [downgradeInfoRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeInfoSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [downgradeInfoSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeInfoSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem downgradeInfoFold_append (oc : Option DowngradeInfoC) (a b : List (Nat × Wire.FVal)) :
    downgradeInfoFold oc (a ++ b) = downgradeInfoFold (downgradeInfoFold oc a) b := by
  simp [downgradeInfoFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `DowngradeInfo`'s encoding back to it**, its string valid UTF-8. -/
theorem downgradeInfoDecodeC_enc (c : DowngradeInfoC) (hu : downgradeInfoUfValid c)
    (he : downgradeInfoStrOk c) (hs : downgradeInfoSize c < 2 ^ 63) :
    downgradeInfoDecodeC (downgradeInfoEnc c) = some c := by
  have hu0 := hu
  rw [downgradeInfoDecodeC, downgradeInfoDecodeInto, downgradeInfoEnc,
    Wire.decode_encode (downgradeInfoRecs_ok c hs) hu0]
  rcases c with ⟨e, w, u⟩
  have hw : utf8Valid w = true := he
  simp only [Option.bind_some, downgradeInfoRecs, downgradeInfoFold_append]
  have e4 : ∀ c0 : DowngradeInfoC, downgradeInfoFold (some c0) (boolF 1 e) =
      some { c0 with enabled := if e then true else c0.enabled } := by
    intro c0
    unfold boolF
    cases e <;> simp [downgradeInfoFold, downgradeInfoApplyK]
  have e5 : ∀ c0 : DowngradeInfoC, downgradeInfoFold (some c0) (lenF 2 w) =
      some { c0 with targetVersion := if w = [] then c0.targetVersion else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [downgradeInfoFold]
    · simp only [hd, ite_false, downgradeInfoFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        downgradeInfoApplyK, hw, ite_true]
  rw [e4, e5]
  simp only [Option.map_some, Option.some.injEq, downgradeInfoEmpty, List.nil_append]
  congr 1
  · cases e <;> rfl
  · exact alarmMem_ite_nil w

theorem downgradeInfoStep_drop {c c' : DowngradeInfoC} {num wt : Nat} {bs r : List w8}
    (h : downgradeInfoStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold downgradeInfoStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : downgradeInfoApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_downgradeInfo (num wt : Nat) :
    Wire.known downgradeInfoSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) := by
  simp only [Wire.known, downgradeInfoSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem downgradeInfoStep_var (c : DowngradeInfoC) (bs : List w8) :
    downgradeInfoStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with enabled := decide (p.1 ≠ 0) }, p.2) := by
  unfold downgradeInfoStep
  have : Wire.known downgradeInfoSchema 1 0 = true := (known_downgradeInfo 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem downgradeInfoStep_len (c : DowngradeInfoC) (bs : List w8) :
    downgradeInfoStep c 2 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (downgradeInfoApplyK c (2, .len body)).map fun c' => (c', r) := by
  unfold downgradeInfoStep
  have : Wire.known downgradeInfoSchema 2 2 = true := (known_downgradeInfo 2 2).2 (Or.inr ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem downgradeInfoStep_unknown (c : DowngradeInfoC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2))) :
    downgradeInfoStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold downgradeInfoStep
  have : Wire.known downgradeInfoSchema num wt = false := by
    cases hk : Wire.known downgradeInfoSchema num wt
    · rfl
    · exact absurd ((known_downgradeInfo num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem downgradeInfoStep_size {c c1 : DowngradeInfoC} {num wt : Nat} {r r1 : List w8}
    (h : downgradeInfoStep c num wt r = some (c1, r1)) :
    downgradeInfoSize c1 + r1.length ≤ downgradeInfoSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [downgradeInfoStep_var c] at h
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
        simp only [downgradeInfoSize]
        omega
    · rw [downgradeInfoStep_len c] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        simp only [downgradeInfoApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lenSize_le (r0.take m)
          rw [hbl] at hb
          simp only [downgradeInfoSize, List.length_drop]
          omega
        · simp at h
  · rw [downgradeInfoStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [downgradeInfoSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem downgradeInfoDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DowngradeInfoC), bs.length ≤ n →
    downgradeInfoDecodeInto c bs = some c' → downgradeInfoSize c' ≤ downgradeInfoSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [downgradeInfoDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [downgradeInfoDecodeInto_nil] at h
      cases h; simp
    rw [downgradeInfoDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : downgradeInfoStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := downgradeInfoStep_size hst
        have hsuf := (downgradeInfoStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem downgradeInfoSize_empty : downgradeInfoSize downgradeInfoEmpty = 0 := by
  simp [downgradeInfoSize, downgradeInfoEmpty, EtcdPb.lenSize, varSize]

/-- **`proto.Unmarshal`'s `DowngradeInfo` is no bigger than its bytes.** -/
theorem downgradeInfoDecodeC_size {bs : List w8} {c : DowngradeInfoC} (h : downgradeInfoDecodeC bs = some c) :
    downgradeInfoSize c ≤ bs.length := by
  have := downgradeInfoDecodeInto_size bs.length bs downgradeInfoEmpty c (Nat.le_refl _) h
  rw [downgradeInfoSize_empty] at this
  omega

/-- The string is UTF-8. -/
def downgradeInfoSubValid (c : DowngradeInfoC) : Prop := downgradeInfoStrOk c

theorem downgradeInfoApplyK_valid {c c1 : DowngradeInfoC} {p : Nat × Wire.FVal}
    (hc : downgradeInfoSubValid c) (h : downgradeInfoApplyK c p = some c1) : downgradeInfoSubValid c1 := by
  unfold downgradeInfoApplyK at h
  unfold downgradeInfoSubValid downgradeInfoStrOk at hc ⊢
  split at h
  · cases h; exact hc
  · split at h
    · cases h; assumption
    · cases h
  · cases h; exact hc

theorem downgradeInfoFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DowngradeInfoC),
    downgradeInfoSubValid c → downgradeInfoFold (some c) ks = some c' → downgradeInfoSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [downgradeInfoFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [downgradeInfoFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : downgradeInfoApplyK c p with
    | none =>
      rw [h1] at h
      have := downgradeInfoFold_none ks
      simp only [downgradeInfoFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (downgradeInfoApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its string is UTF-8. -/
theorem downgradeInfoDecodeC_valid {bs : List w8} {c : DowngradeInfoC} (h : downgradeInfoDecodeC bs = some c) :
    downgradeInfoUfValid c ∧ downgradeInfoStrOk c := by
  unfold downgradeInfoDecodeC downgradeInfoDecodeInto at h
  cases hd : Wire.decode downgradeInfoSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeInfoFold (some downgradeInfoEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := downgradeInfoFold_valid p.1 downgradeInfoEmpty c'
        (by simp [downgradeInfoSubValid, downgradeInfoStrOk, downgradeInfoEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [downgradeInfoEmpty, downgradeInfoUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## A singular `DowngradeInfo` field decoded into (`StatusResponse`'s `downgradeInfo`, as `PbMemberWire.lean`'s
`Member`) -/

/-- **Bytes decoded into a `DowngradeInfo` keep its unknown fields valid.** -/
theorem downgradeInfoDecodeInto_uf {bs : List w8} {c c' : DowngradeInfoC} (hc : ufWire downgradeInfoSchema c.uf)
    (h : downgradeInfoDecodeInto c bs = some c') : ufWire downgradeInfoSchema c'.uf := by
  unfold downgradeInfoDecodeInto at h
  cases hd : Wire.decode downgradeInfoSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeInfoFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

/-- **Bytes decoded into a `DowngradeInfo` keep its string valid UTF-8.** -/
theorem downgradeInfoDecodeInto_valid {bs : List w8} {c c' : DowngradeInfoC} (hc : downgradeInfoStrOk c)
    (h : downgradeInfoDecodeInto c bs = some c') : downgradeInfoStrOk c' := by
  unfold downgradeInfoDecodeInto at h
  cases hd : Wire.decode downgradeInfoSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeInfoFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact downgradeInfoFold_valid p.1 c c1 hc hf

theorem downgradeInfoDecodeInto_size' {c c' : DowngradeInfoC} {bs : List w8}
    (h : downgradeInfoDecodeInto c bs = some c') :
    downgradeInfoSize c' ≤ downgradeInfoSize c + bs.length :=
  downgradeInfoDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem downgradeInfoStrOk_empty : downgradeInfoStrOk downgradeInfoEmpty := by
  simp [downgradeInfoStrOk, downgradeInfoEmpty, utf8Valid]

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a set bool and a non-empty
string of `src` overwrite `c`'s, `src`'s unknown fields appended. -/
def downgradeInfoMergeC (c src : DowngradeInfoC) : DowngradeInfoC :=
  ⟨if src.enabled then true else c.enabled, if src.targetVersion = [] then c.targetVersion else src.targetVersion,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DowngradeInfo{}`) holds exactly `src`. -/
theorem downgradeInfoMergeC_empty (src : DowngradeInfoC) : downgradeInfoMergeC downgradeInfoEmpty src = src := by
  rcases src with ⟨e, w, u⟩
  simp only [downgradeInfoMergeC, downgradeInfoEmpty, List.nil_append]
  congr 1
  · cases e <;> rfl
  · exact alarmMem_ite_nil w

end EtcdPb
end EtcdGrove
end Perennial
