/-
**The wire format of an `etcdserverpb.InternalAuthenticateRequest`** (#37 IRR step 1, 2026-12-04; by the S4.1 recipe: `AuthUserChangePasswordRequest`'s files, renamed): `name`, `password`, `simpleToken` (proto3 `string`s).

`api/etcdserverpb/raft_internal.proto` (proto3):
`string name = 1;  string password = 2;  string simple_token = 3;`

As `LeaseGrantResponse`'s string, each: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`internalAuthReqApplyK`'s `none`). So a content
marshals iff its strings are valid UTF-8 (`internalAuthReqStrOk`, `pbcodec`'s `utf8Valid`), and the round trip
`internalAuthReqDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **An `InternalAuthenticateRequest`'s wire content**: the strings' bytes and the unknown fields' bytes. -/
structure InternalAuthReqC where
  name : List w8
  password : List w8
  simpleToken : List w8
  uf : List w8

/-- The strings are UTF-8 (what a content needs to marshal). -/
def internalAuthReqStrOk (c : InternalAuthReqC) : Prop :=
  utf8Valid c.name = true ∧ utf8Valid c.password = true ∧ utf8Valid c.simpleToken = true

/-- **protobuf's size of a `InternalAuthenticateRequest`.** -/
def internalAuthReqSize (c : InternalAuthReqC) : Nat :=
  EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.lenSize c.simpleToken + c.uf.length

def internalAuthReqRecs (c : InternalAuthReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ lenF 2 c.password ++ lenF 3 c.simpleToken

/-- **The bytes protobuf-go writes for a `InternalAuthenticateRequest` holding `c`** (for a valid string). -/
def internalAuthReqEnc (c : InternalAuthReqC) : List w8 := Wire.encode (internalAuthReqRecs c) c.uf

theorem internalAuthReqEnc_length (c : InternalAuthReqC) : (internalAuthReqEnc c).length = internalAuthReqSize c := by
  unfold internalAuthReqEnc internalAuthReqRecs internalAuthReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), lenF_length 3 (by decide)]

/-- **`internalAuthReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem internalAuthReqEnc_unfold (c : InternalAuthReqC) :
    internalAuthReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++
      (if c.simpleToken = [] then [] else
        Wire.tag 3 2 ++ (varintEnc c.simpleToken.length ++ c.simpleToken)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.name) =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) := by
    unfold lenF
    by_cases hd : c.name = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h5 : Wire.encFields (lenF 2 c.password) =
      (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) := by
    unfold lenF
    by_cases hd : c.password = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h6 : Wire.encFields (lenF 3 c.simpleToken) =
      (if c.simpleToken = [] then [] else
        Wire.tag 3 2 ++ (varintEnc c.simpleToken.length ++ c.simpleToken)) := by
    unfold lenF
    by_cases hd : c.simpleToken = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold internalAuthReqEnc internalAuthReqRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h4, h5, h6]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: a string overwritten if
valid UTF-8), or `none` where it is not UTF-8. -/
def internalAuthReqApplyK (c : InternalAuthReqC) (p : Nat × Wire.FVal) : Option InternalAuthReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with password := bs } else none
  | (3, .len bs) => if utf8Valid bs then some { c with simpleToken := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def internalAuthReqFold (oc : Option InternalAuthReqC) (ks : List (Nat × Wire.FVal)) : Option InternalAuthReqC :=
  ks.foldl (fun oc p => oc.bind (internalAuthReqApplyK · p)) oc

/-- **`bs` decoded into a `InternalAuthenticateRequest` holding `c`** (merging), or `none` where it errs. -/
def internalAuthReqDecodeInto (c : InternalAuthReqC) (bs : List w8) : Option InternalAuthReqC :=
  (Wire.decode internalAuthReqSchema bs).bind fun p =>
    (internalAuthReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def internalAuthReqEmpty : InternalAuthReqC := ⟨[], [], [], []⟩

/-- **`proto.Unmarshal` into a `InternalAuthenticateRequest`.** -/
def internalAuthReqDecodeC (bs : List w8) : Option InternalAuthReqC := internalAuthReqDecodeInto internalAuthReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def internalAuthReqStep (c : InternalAuthReqC) (num wt : Nat) (bs : List w8) : Option (InternalAuthReqC × List w8) :=
  if Wire.known internalAuthReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (internalAuthReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem internalAuthReqFold_none (ks : List (Nat × Wire.FVal)) : internalAuthReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [internalAuthReqFold] using ih

theorem internalAuthReqApplyK_uf {c c' : InternalAuthReqC} {p : Nat × Wire.FVal}
    (h : internalAuthReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold internalAuthReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem internalAuthReqApplyK_setuf (c : InternalAuthReqC) (u : List w8) (p : Nat × Wire.FVal) :
    internalAuthReqApplyK { c with uf := u } p =
      (internalAuthReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold internalAuthReqApplyK
  split
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem internalAuthReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : InternalAuthReqC) (u : List w8),
    internalAuthReqFold (some { c with uf := u }) ks =
      (internalAuthReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [internalAuthReqFold, List.foldl_cons, Option.bind_some]
    rw [internalAuthReqApplyK_setuf]
    cases h : internalAuthReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (internalAuthReqApplyK · p)) none ks = none :=
        internalAuthReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [internalAuthReqFold] at this
      exact this

theorem internalAuthReqDecodeInto_nil (c : InternalAuthReqC) : internalAuthReqDecodeInto c [] = some c := by
  simp [internalAuthReqDecodeInto, Wire.decode_nil, internalAuthReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem internalAuthReqDecodeInto_step (c : InternalAuthReqC) (bs : List w8) (hne : bs ≠ []) :
    internalAuthReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match internalAuthReqStep c num wt r with
          | none => none
          | some (c', r') => internalAuthReqDecodeInto c' r' := by
  unfold internalAuthReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold internalAuthReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : internalAuthReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode internalAuthReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, internalAuthReqFold, List.foldl_cons, ha]
            have := internalAuthReqFold_none p.1
            simp only [internalAuthReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode internalAuthReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, internalAuthReqFold, List.foldl_cons, ha]
            have hu := internalAuthReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (internalAuthReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode internalAuthReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [internalAuthReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : internalAuthReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def internalAuthReqUfValid (c : InternalAuthReqC) : Prop :=
  ufWire internalAuthReqSchema c.uf

theorem internalAuthReqRecs_ok (c : InternalAuthReqC) (hs : internalAuthReqSize c < 2 ^ 63) :
    ∀ p ∈ internalAuthReqRecs c, Wire.RecOk internalAuthReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, x, u⟩
  simp only [internalAuthReqRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [internalAuthReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, internalAuthReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [internalAuthReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, internalAuthReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize x
      simp only [internalAuthReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, internalAuthReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem internalAuthReqFold_append (oc : Option InternalAuthReqC) (a b : List (Nat × Wire.FVal)) :
    internalAuthReqFold oc (a ++ b) = internalAuthReqFold (internalAuthReqFold oc a) b := by
  simp [internalAuthReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `InternalAuthenticateRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem internalAuthReqDecodeC_enc (c : InternalAuthReqC) (hu : internalAuthReqUfValid c)
    (he : internalAuthReqStrOk c) (hs : internalAuthReqSize c < 2 ^ 63) :
    internalAuthReqDecodeC (internalAuthReqEnc c) = some c := by
  have hu0 := hu
  rw [internalAuthReqDecodeC, internalAuthReqDecodeInto, internalAuthReqEnc,
    Wire.decode_encode (internalAuthReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, x, u⟩
  obtain ⟨he, hw, hx⟩ := he
  simp only at he hw hx
  simp only [Option.bind_some, internalAuthReqRecs, internalAuthReqFold_append]
  have e4 : ∀ c0 : InternalAuthReqC, internalAuthReqFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [internalAuthReqFold]
    · simp only [hd, ite_false, internalAuthReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        internalAuthReqApplyK, he, ite_true]
  have e5 : ∀ c0 : InternalAuthReqC, internalAuthReqFold (some c0) (lenF 2 w) =
      some { c0 with password := if w = [] then c0.password else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [internalAuthReqFold]
    · simp only [hd, ite_false, internalAuthReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        internalAuthReqApplyK, hw, ite_true]
  have e6 : ∀ c0 : InternalAuthReqC, internalAuthReqFold (some c0) (lenF 3 x) =
      some { c0 with simpleToken := if x = [] then c0.simpleToken else x } := by
    intro c0
    unfold lenF
    by_cases hd : x = []
    · subst hd; simp [internalAuthReqFold]
    · simp only [hd, ite_false, internalAuthReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        internalAuthReqApplyK, hx, ite_true]
  rw [e4, e5, e6]
  by_cases hd : e = [] <;> by_cases hd2 : w = [] <;> by_cases hd3 : x = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, internalAuthReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;> (try rw [if_neg hd2]) <;> (try rw [if_neg hd3]) <;>
    (try subst hd) <;> (try subst hd2) <;> (try subst hd3) <;> rfl

theorem internalAuthReqStep_drop {c c' : InternalAuthReqC} {num wt : Nat} {bs r : List w8}
    (h : internalAuthReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold internalAuthReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : internalAuthReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_internalAuthReq (num wt : Nat) :
    Wire.known internalAuthReqSchema num wt = true ↔
      (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2 := by
  simp only [Wire.known, internalAuthReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem internalAuthReqStep_len (c : InternalAuthReqC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    internalAuthReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (internalAuthReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold internalAuthReqStep
  have : Wire.known internalAuthReqSchema num 2 = true := (known_internalAuthReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem internalAuthReqStep_unknown (c : InternalAuthReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2)) :
    internalAuthReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold internalAuthReqStep
  have : Wire.known internalAuthReqSchema num wt = false := by
    cases hk : Wire.known internalAuthReqSchema num wt
    · rfl
    · exact absurd ((known_internalAuthReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem internalAuthReqStep_size {c c1 : InternalAuthReqC} {num wt : Nat} {r r1 : List w8}
    (h : internalAuthReqStep c num wt r = some (c1, r1)) :
    internalAuthReqSize c1 + r1.length ≤ internalAuthReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [internalAuthReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl
        all_goals
          simp only [internalAuthReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [internalAuthReqSize, List.length_drop]
            omega
          · simp at h
  · rw [internalAuthReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [internalAuthReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem internalAuthReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : InternalAuthReqC), bs.length ≤ n →
    internalAuthReqDecodeInto c bs = some c' → internalAuthReqSize c' ≤ internalAuthReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [internalAuthReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [internalAuthReqDecodeInto_nil] at h
      cases h; simp
    rw [internalAuthReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : internalAuthReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := internalAuthReqStep_size hst
        have hsuf := (internalAuthReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `InternalAuthenticateRequest` is no bigger than its bytes.** -/
theorem internalAuthReqDecodeC_size {bs : List w8} {c : InternalAuthReqC} (h : internalAuthReqDecodeC bs = some c) :
    internalAuthReqSize c ≤ bs.length := by
  have := internalAuthReqDecodeInto_size bs.length bs internalAuthReqEmpty c (Nat.le_refl _) h
  simpa [internalAuthReqSize, internalAuthReqEmpty, EtcdPb.lenSize] using this

/-- The strings are UTF-8. -/
def internalAuthReqSubValid (c : InternalAuthReqC) : Prop := internalAuthReqStrOk c

theorem internalAuthReqApplyK_valid {c c1 : InternalAuthReqC} {p : Nat × Wire.FVal}
    (hc : internalAuthReqSubValid c) (h : internalAuthReqApplyK c p = some c1) : internalAuthReqSubValid c1 := by
  unfold internalAuthReqApplyK at h
  unfold internalAuthReqSubValid internalAuthReqStrOk at hc ⊢
  split at h
  · split at h
    · cases h; exact ⟨by assumption, hc.2⟩
    · cases h
  · split at h
    · cases h; exact ⟨hc.1, by assumption, hc.2.2⟩
    · cases h
  · split at h
    · cases h; exact ⟨hc.1, hc.2.1, by assumption⟩
    · cases h
  · cases h; exact hc

theorem internalAuthReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : InternalAuthReqC),
    internalAuthReqSubValid c → internalAuthReqFold (some c) ks = some c' → internalAuthReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [internalAuthReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [internalAuthReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : internalAuthReqApplyK c p with
    | none =>
      rw [h1] at h
      have := internalAuthReqFold_none ks
      simp only [internalAuthReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (internalAuthReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem internalAuthReqDecodeC_valid {bs : List w8} {c : InternalAuthReqC} (h : internalAuthReqDecodeC bs = some c) :
    internalAuthReqUfValid c ∧ internalAuthReqStrOk c := by
  unfold internalAuthReqDecodeC internalAuthReqDecodeInto at h
  cases hd : Wire.decode internalAuthReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : internalAuthReqFold (some internalAuthReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := internalAuthReqFold_valid p.1 internalAuthReqEmpty c'
        (by simp [internalAuthReqSubValid, internalAuthReqStrOk, internalAuthReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [internalAuthReqEmpty, internalAuthReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-empty string of
`src` overwrites `c`'s, `src`'s unknown fields appended. -/
def internalAuthReqMergeC (c src : InternalAuthReqC) : InternalAuthReqC :=
  ⟨if src.name = [] then c.name else src.name, if src.password = [] then c.password else src.password,
   if src.simpleToken = [] then c.simpleToken else src.simpleToken, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `InternalAuthenticateRequest{}`) holds exactly `src`. -/
theorem internalAuthReqMergeC_empty (src : InternalAuthReqC) : internalAuthReqMergeC internalAuthReqEmpty src = src := by
  rcases src with ⟨e, w, x, u⟩
  by_cases he : e = [] <;> by_cases hw : w = [] <;> by_cases hx : x = [] <;> simp [internalAuthReqMergeC, internalAuthReqEmpty, he, hw, hx]

end EtcdPb
end EtcdGrove
end Perennial
