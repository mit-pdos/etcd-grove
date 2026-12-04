/-
**The wire format of an `etcdserverpb.DowngradeRequest`** (#37 S4.3 batch I, 2026-12-04; `PbAuthenticateRequestWire.lean`
with its first string an `int32` enum, as `AlarmMember`'s `alarm`): `action` (the `DowngradeAction` enum), `version`
(a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`DowngradeAction action = 1;  string version = 2;`

The enum is written as its value sign-extended to 64 bits (`W64 (sint.Z t)`, Go's `uint64(int64(m.Action))`) and
read back as the varint's low 32 bits (`int32(v)`), with `AlarmMember`'s lemmas (`alarmMem_sext_eq_zero`,
`alarmMem_ofNat_sext`, `alarmMem_sextSize_le`); its re-encoding can be twice its varint, so the decoded size is at most
twice the bytes (`downgradeReqDecodeC_size`). The string, as `AuthenticateRequest`'s: written as a `bytes` field (iff
non-empty), checked valid UTF-8 on both sides (the encoder appends it and then fails, the decoder fails:
`downgradeReqApplyK`'s `none`). So a content marshals iff its string is valid UTF-8 (`downgradeReqStrOk`), and the
round trip `downgradeReqDecodeC_enc` takes it.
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

/-- **A `DowngradeRequest`'s wire content**: the enum, the string's bytes and the unknown fields' bytes. -/
structure DowngradeReqC where
  action : w32
  version : List w8
  uf : List w8

/-- The string is UTF-8 (what a content needs to marshal). -/
def downgradeReqStrOk (c : DowngradeReqC) : Prop :=
  utf8Valid c.version = true

/-- **protobuf's size of a `DowngradeRequest`.** -/
def downgradeReqSize (c : DowngradeReqC) : Nat :=
  varSize (W64 (sint.Z c.action)) + EtcdPb.lenSize c.version + c.uf.length

def downgradeReqRecs (c : DowngradeReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat (W64 (sint.Z c.action))) ++ lenF 2 c.version

/-- **The bytes protobuf-go writes for a `DowngradeRequest` holding `c`** (for a valid string). -/
def downgradeReqEnc (c : DowngradeReqC) : List w8 := Wire.encode (downgradeReqRecs c) c.uf

theorem downgradeReqEnc_length (c : DowngradeReqC) : (downgradeReqEnc c).length = downgradeReqSize c := by
  unfold downgradeReqEnc downgradeReqRecs downgradeReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), lenF_length 2 (by decide)]

/-- **`downgradeReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem downgradeReqEnc_unfold (c : DowngradeReqC) :
    downgradeReqEnc c =
      (if W64 (sint.Z c.action) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z c.action)))) ++
      (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++ c.uf := by
  unfold downgradeReqEnc downgradeReqRecs Wire.encode
  simp only [Wire.encFields_append, alarmMem_encFields_lenF, alarmMem_encFields_varF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the enum's low 32 bits; the
string overwritten if valid UTF-8), or `none` where it is not UTF-8. -/
def downgradeReqApplyK (c : DowngradeReqC) (p : Nat × Wire.FVal) : Option DowngradeReqC :=
  match p with
  | (1, .varint n) => some { c with action := BitVec.ofNat 32 n }
  | (2, .len bs) => if utf8Valid bs then some { c with version := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def downgradeReqFold (oc : Option DowngradeReqC) (ks : List (Nat × Wire.FVal)) : Option DowngradeReqC :=
  ks.foldl (fun oc p => oc.bind (downgradeReqApplyK · p)) oc

/-- **`bs` decoded into a `DowngradeRequest` holding `c`** (merging), or `none` where it errs. -/
def downgradeReqDecodeInto (c : DowngradeReqC) (bs : List w8) : Option DowngradeReqC :=
  (Wire.decode downgradeReqSchema bs).bind fun p =>
    (downgradeReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def downgradeReqEmpty : DowngradeReqC := ⟨0, [], []⟩

/-- **`proto.Unmarshal` into a `DowngradeRequest`.** -/
def downgradeReqDecodeC (bs : List w8) : Option DowngradeReqC := downgradeReqDecodeInto downgradeReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def downgradeReqStep (c : DowngradeReqC) (num wt : Nat) (bs : List w8) : Option (DowngradeReqC × List w8) :=
  if Wire.known downgradeReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (downgradeReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem downgradeReqFold_none (ks : List (Nat × Wire.FVal)) : downgradeReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [downgradeReqFold] using ih

theorem downgradeReqApplyK_uf {c c' : DowngradeReqC} {p : Nat × Wire.FVal}
    (h : downgradeReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold downgradeReqApplyK at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem downgradeReqApplyK_setuf (c : DowngradeReqC) (u : List w8) (p : Nat × Wire.FVal) :
    downgradeReqApplyK { c with uf := u } p =
      (downgradeReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold downgradeReqApplyK
  split
  · rfl
  · split <;> rfl
  · rfl

theorem downgradeReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : DowngradeReqC) (u : List w8),
    downgradeReqFold (some { c with uf := u }) ks =
      (downgradeReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [downgradeReqFold, List.foldl_cons, Option.bind_some]
    rw [downgradeReqApplyK_setuf]
    cases h : downgradeReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (downgradeReqApplyK · p)) none ks = none :=
        downgradeReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [downgradeReqFold] at this
      exact this

theorem downgradeReqDecodeInto_nil (c : DowngradeReqC) : downgradeReqDecodeInto c [] = some c := by
  simp [downgradeReqDecodeInto, Wire.decode_nil, downgradeReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem downgradeReqDecodeInto_step (c : DowngradeReqC) (bs : List w8) (hne : bs ≠ []) :
    downgradeReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match downgradeReqStep c num wt r with
          | none => none
          | some (c', r') => downgradeReqDecodeInto c' r' := by
  unfold downgradeReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold downgradeReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : downgradeReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode downgradeReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeReqFold, List.foldl_cons, ha]
            have := downgradeReqFold_none p.1
            simp only [downgradeReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode downgradeReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, downgradeReqFold, List.foldl_cons, ha]
            have hu := downgradeReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (downgradeReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode downgradeReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [downgradeReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : downgradeReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def downgradeReqUfValid (c : DowngradeReqC) : Prop :=
  ufWire downgradeReqSchema c.uf

theorem downgradeReqRecs_ok (c : DowngradeReqC) (hs : downgradeReqSize c < 2 ^ 63) :
    ∀ p ∈ downgradeReqRecs c, Wire.RecOk downgradeReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, u⟩
  simp only [downgradeReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [downgradeReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, downgradeReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem downgradeReqFold_append (oc : Option DowngradeReqC) (a b : List (Nat × Wire.FVal)) :
    downgradeReqFold oc (a ++ b) = downgradeReqFold (downgradeReqFold oc a) b := by
  simp [downgradeReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `DowngradeRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem downgradeReqDecodeC_enc (c : DowngradeReqC) (hu : downgradeReqUfValid c)
    (he : downgradeReqStrOk c) (hs : downgradeReqSize c < 2 ^ 63) :
    downgradeReqDecodeC (downgradeReqEnc c) = some c := by
  have hu0 := hu
  rw [downgradeReqDecodeC, downgradeReqDecodeInto, downgradeReqEnc,
    Wire.decode_encode (downgradeReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, u⟩
  have hw : utf8Valid w = true := he
  simp only [Option.bind_some, downgradeReqRecs, downgradeReqFold_append]
  have e4 : ∀ c0 : DowngradeReqC, downgradeReqFold (some c0) (varF 1 (uint.nat (W64 (sint.Z e)))) =
      some { c0 with action := if e = 0 then c0.action else e } := by
    intro c0
    unfold varF
    by_cases ht : e = 0
    · subst ht; rfl
    · have h1 : ¬ uint.nat (W64 (sint.Z e)) = 0 := fun h =>
        ht ((alarmMem_sext_eq_zero e).1 ((uint_nat_eq_zero _).1 h))
      rw [if_neg h1, if_neg ht]
      simp only [downgradeReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some, downgradeReqApplyK,
        alarmMem_ofNat_sext]
  have e5 : ∀ c0 : DowngradeReqC, downgradeReqFold (some c0) (lenF 2 w) =
      some { c0 with version := if w = [] then c0.version else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [downgradeReqFold]
    · simp only [hd, ite_false, downgradeReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        downgradeReqApplyK, hw, ite_true]
  rw [e4, e5]
  simp only [Option.map_some, Option.some.injEq, downgradeReqEmpty, List.nil_append]
  congr 1
  · exact alarmMem_ite_z32 e
  · exact alarmMem_ite_nil w

theorem downgradeReqStep_drop {c c' : DowngradeReqC} {num wt : Nat} {bs r : List w8}
    (h : downgradeReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold downgradeReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : downgradeReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_downgradeReq (num wt : Nat) :
    Wire.known downgradeReqSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) := by
  simp only [Wire.known, downgradeReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem downgradeReqStep_var (c : DowngradeReqC) (bs : List w8) :
    downgradeReqStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with action := BitVec.ofNat 32 p.1 }, p.2) := by
  unfold downgradeReqStep
  have : Wire.known downgradeReqSchema 1 0 = true := (known_downgradeReq 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem downgradeReqStep_len (c : DowngradeReqC) (bs : List w8) :
    downgradeReqStep c 2 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (downgradeReqApplyK c (2, .len body)).map fun c' => (c', r) := by
  unfold downgradeReqStep
  have : Wire.known downgradeReqSchema 2 2 = true := (known_downgradeReq 2 2).2 (Or.inr ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem downgradeReqStep_unknown (c : DowngradeReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2))) :
    downgradeReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold downgradeReqStep
  have : Wire.known downgradeReqSchema num wt = false := by
    cases hk : Wire.known downgradeReqSchema num wt
    · rfl
    · exact absurd ((known_downgradeReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (the enum's re-encoding can be
twice its varint: `alarmMem_sextSize_le`). -/
theorem downgradeReqStep_size {c c1 : DowngradeReqC} {num wt : Nat} {r r1 : List w8}
    (h : downgradeReqStep c num wt r = some (c1, r1)) :
    downgradeReqSize c1 + 2 * r1.length ≤ downgradeReqSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [downgradeReqStep_var c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have h32 := alarmMem_sextSize_le x
        simp only [downgradeReqSize]
        omega
    · rw [downgradeReqStep_len c] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        simp only [downgradeReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lenSize_le (r0.take m)
          rw [hbl] at hb
          simp only [downgradeReqSize, List.length_drop]
          omega
        · simp at h
  · rw [downgradeReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [downgradeReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem downgradeReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DowngradeReqC), bs.length ≤ n →
    downgradeReqDecodeInto c bs = some c' → downgradeReqSize c' ≤ downgradeReqSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [downgradeReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [downgradeReqDecodeInto_nil] at h
      cases h; simp
    rw [downgradeReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : downgradeReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := downgradeReqStep_size hst
        have hsuf := (downgradeReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem downgradeReqSize_empty : downgradeReqSize downgradeReqEmpty = 0 := by
  simp [downgradeReqSize, downgradeReqEmpty, EtcdPb.lenSize, varSize]

/-- **`proto.Unmarshal`'s `DowngradeRequest` is no bigger than twice its bytes.** -/
theorem downgradeReqDecodeC_size {bs : List w8} {c : DowngradeReqC} (h : downgradeReqDecodeC bs = some c) :
    downgradeReqSize c ≤ 2 * bs.length := by
  have := downgradeReqDecodeInto_size bs.length bs downgradeReqEmpty c (Nat.le_refl _) h
  rw [downgradeReqSize_empty] at this
  omega

/-- The string is UTF-8. -/
def downgradeReqSubValid (c : DowngradeReqC) : Prop := downgradeReqStrOk c

theorem downgradeReqApplyK_valid {c c1 : DowngradeReqC} {p : Nat × Wire.FVal}
    (hc : downgradeReqSubValid c) (h : downgradeReqApplyK c p = some c1) : downgradeReqSubValid c1 := by
  unfold downgradeReqApplyK at h
  unfold downgradeReqSubValid downgradeReqStrOk at hc ⊢
  split at h
  · cases h; exact hc
  · split at h
    · cases h; assumption
    · cases h
  · cases h; exact hc

theorem downgradeReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DowngradeReqC),
    downgradeReqSubValid c → downgradeReqFold (some c) ks = some c' → downgradeReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [downgradeReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [downgradeReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : downgradeReqApplyK c p with
    | none =>
      rw [h1] at h
      have := downgradeReqFold_none ks
      simp only [downgradeReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (downgradeReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its string is UTF-8. -/
theorem downgradeReqDecodeC_valid {bs : List w8} {c : DowngradeReqC} (h : downgradeReqDecodeC bs = some c) :
    downgradeReqUfValid c ∧ downgradeReqStrOk c := by
  unfold downgradeReqDecodeC downgradeReqDecodeInto at h
  cases hd : Wire.decode downgradeReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : downgradeReqFold (some downgradeReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := downgradeReqFold_valid p.1 downgradeReqEmpty c'
        (by simp [downgradeReqSubValid, downgradeReqStrOk, downgradeReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [downgradeReqEmpty, downgradeReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-zero enum and a non-empty
string of `src` overwrite `c`'s, `src`'s unknown fields appended. -/
def downgradeReqMergeC (c src : DowngradeReqC) : DowngradeReqC :=
  ⟨if src.action = 0 then c.action else src.action, if src.version = [] then c.version else src.version,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `DowngradeRequest{}`) holds exactly `src`. -/
theorem downgradeReqMergeC_empty (src : DowngradeReqC) : downgradeReqMergeC downgradeReqEmpty src = src := by
  rcases src with ⟨e, w, u⟩
  simp only [downgradeReqMergeC, downgradeReqEmpty, List.nil_append]
  congr 1
  · exact alarmMem_ite_z32 e
  · exact alarmMem_ite_nil w

end EtcdPb
end EtcdGrove
end Perennial
