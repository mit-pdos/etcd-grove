/-
**The wire format of an `etcdserverpb.AuthRoleRevokePermissionRequest`** (#37 S4.3 batch H, 2026-12-04; by the S4.1
recipe: `PbAuthUserChangePasswordRequestWire.lean` with its second and third strings `bytes`): `role` (a proto3
`string`), `key`, `range_end` (`bytes`).

`api/etcdserverpb/rpc.proto` (proto3):
`string role = 1;  bytes key = 2;  bytes range_end = 3;`

Each field written iff non-empty (its tag, its length and bytes), in number order, then the unknown fields verbatim.
The string is checked for UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/
`consumeStringValidateUTF8`): the encoder appends it and then fails, the decoder fails
(`authRoleRevokePermissionReqApplyK`'s `none`); the `bytes` fields are not checked. So a content marshals iff its
`role` is valid UTF-8 (`authRoleRevokePermissionReqStrOk`, `pbcodec`'s `utf8Valid`), and the round trip
`authRoleRevokePermissionReqDecodeC_enc` takes it.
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

/-- **An `AuthRoleRevokePermissionRequest`'s wire content**: the strings' bytes and the unknown fields' bytes. -/
structure AuthRoleRevokePermissionReqC where
  role : List w8
  key : List w8
  rangeEnd : List w8
  uf : List w8

/-- The string is UTF-8 (what a content needs to marshal). -/
def authRoleRevokePermissionReqStrOk (c : AuthRoleRevokePermissionReqC) : Prop :=
  utf8Valid c.role = true

/-- **protobuf's size of a `AuthRoleRevokePermissionRequest`.** -/
def authRoleRevokePermissionReqSize (c : AuthRoleRevokePermissionReqC) : Nat :=
  EtcdPb.lenSize c.role + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd + c.uf.length

def authRoleRevokePermissionReqRecs (c : AuthRoleRevokePermissionReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.role ++ lenF 2 c.key ++ lenF 3 c.rangeEnd

/-- **The bytes protobuf-go writes for a `AuthRoleRevokePermissionRequest` holding `c`** (for a valid string). -/
def authRoleRevokePermissionReqEnc (c : AuthRoleRevokePermissionReqC) : List w8 := Wire.encode (authRoleRevokePermissionReqRecs c) c.uf

theorem authRoleRevokePermissionReqEnc_length (c : AuthRoleRevokePermissionReqC) : (authRoleRevokePermissionReqEnc c).length = authRoleRevokePermissionReqSize c := by
  unfold authRoleRevokePermissionReqEnc authRoleRevokePermissionReqRecs authRoleRevokePermissionReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), lenF_length 3 (by decide)]

/-- **`authRoleRevokePermissionReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleRevokePermissionReqEnc_unfold (c : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqEnc c =
      (if c.role = [] then [] else Wire.tag 1 2 ++ (varintEnc c.role.length ++ c.role)) ++
      (if c.key = [] then [] else Wire.tag 2 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.rangeEnd = [] then [] else
        Wire.tag 3 2 ++ (varintEnc c.rangeEnd.length ++ c.rangeEnd)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.role) =
      (if c.role = [] then [] else Wire.tag 1 2 ++ (varintEnc c.role.length ++ c.role)) := by
    unfold lenF
    by_cases hd : c.role = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h5 : Wire.encFields (lenF 2 c.key) =
      (if c.key = [] then [] else Wire.tag 2 2 ++ (varintEnc c.key.length ++ c.key)) := by
    unfold lenF
    by_cases hd : c.key = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h6 : Wire.encFields (lenF 3 c.rangeEnd) =
      (if c.rangeEnd = [] then [] else
        Wire.tag 3 2 ++ (varintEnc c.rangeEnd.length ++ c.rangeEnd)) := by
    unfold lenF
    by_cases hd : c.rangeEnd = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authRoleRevokePermissionReqEnc authRoleRevokePermissionReqRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h4, h5, h6]

theorem authRoleRevokePermissionReqSize_key_le (c : AuthRoleRevokePermissionReqC) : c.key.length ≤ authRoleRevokePermissionReqSize c := by
  have := length_le_lenSize c.key; unfold authRoleRevokePermissionReqSize; omega

theorem authRoleRevokePermissionReqSize_rangeEnd_le (c : AuthRoleRevokePermissionReqC) : c.rangeEnd.length ≤ authRoleRevokePermissionReqSize c := by
  have := length_le_lenSize c.rangeEnd; unfold authRoleRevokePermissionReqSize; omega

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8, a `bytes` field overwritten), or `none` where the string is not UTF-8. -/
def authRoleRevokePermissionReqApplyK (c : AuthRoleRevokePermissionReqC) (p : Nat × Wire.FVal) : Option AuthRoleRevokePermissionReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with role := bs } else none
  | (2, .len bs) => some { c with key := bs }
  | (3, .len bs) => some { c with rangeEnd := bs }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleRevokePermissionReqFold (oc : Option AuthRoleRevokePermissionReqC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleRevokePermissionReqC :=
  ks.foldl (fun oc p => oc.bind (authRoleRevokePermissionReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthRoleRevokePermissionRequest` holding `c`** (merging), or `none` where it errs. -/
def authRoleRevokePermissionReqDecodeInto (c : AuthRoleRevokePermissionReqC) (bs : List w8) : Option AuthRoleRevokePermissionReqC :=
  (Wire.decode authRoleRevokePermissionReqSchema bs).bind fun p =>
    (authRoleRevokePermissionReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleRevokePermissionReqEmpty : AuthRoleRevokePermissionReqC := ⟨[], [], [], []⟩

/-- **`proto.Unmarshal` into a `AuthRoleRevokePermissionRequest`.** -/
def authRoleRevokePermissionReqDecodeC (bs : List w8) : Option AuthRoleRevokePermissionReqC := authRoleRevokePermissionReqDecodeInto authRoleRevokePermissionReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleRevokePermissionReqStep (c : AuthRoleRevokePermissionReqC) (num wt : Nat) (bs : List w8) : Option (AuthRoleRevokePermissionReqC × List w8) :=
  if Wire.known authRoleRevokePermissionReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleRevokePermissionReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleRevokePermissionReqFold_none (ks : List (Nat × Wire.FVal)) : authRoleRevokePermissionReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleRevokePermissionReqFold] using ih

theorem authRoleRevokePermissionReqApplyK_uf {c c' : AuthRoleRevokePermissionReqC} {p : Nat × Wire.FVal}
    (h : authRoleRevokePermissionReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authRoleRevokePermissionReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem authRoleRevokePermissionReqApplyK_setuf (c : AuthRoleRevokePermissionReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleRevokePermissionReqApplyK { c with uf := u } p =
      (authRoleRevokePermissionReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleRevokePermissionReqApplyK
  split
  · split <;> rfl
  · rfl
  · rfl
  · rfl

theorem authRoleRevokePermissionReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleRevokePermissionReqC) (u : List w8),
    authRoleRevokePermissionReqFold (some { c with uf := u }) ks =
      (authRoleRevokePermissionReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleRevokePermissionReqFold, List.foldl_cons, Option.bind_some]
    rw [authRoleRevokePermissionReqApplyK_setuf]
    cases h : authRoleRevokePermissionReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleRevokePermissionReqApplyK · p)) none ks = none :=
        authRoleRevokePermissionReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleRevokePermissionReqFold] at this
      exact this

theorem authRoleRevokePermissionReqDecodeInto_nil (c : AuthRoleRevokePermissionReqC) : authRoleRevokePermissionReqDecodeInto c [] = some c := by
  simp [authRoleRevokePermissionReqDecodeInto, Wire.decode_nil, authRoleRevokePermissionReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleRevokePermissionReqDecodeInto_step (c : AuthRoleRevokePermissionReqC) (bs : List w8) (hne : bs ≠ []) :
    authRoleRevokePermissionReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleRevokePermissionReqStep c num wt r with
          | none => none
          | some (c', r') => authRoleRevokePermissionReqDecodeInto c' r' := by
  unfold authRoleRevokePermissionReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleRevokePermissionReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleRevokePermissionReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleRevokePermissionReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleRevokePermissionReqFold, List.foldl_cons, ha]
            have := authRoleRevokePermissionReqFold_none p.1
            simp only [authRoleRevokePermissionReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleRevokePermissionReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleRevokePermissionReqFold, List.foldl_cons, ha]
            have hu := authRoleRevokePermissionReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleRevokePermissionReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleRevokePermissionReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleRevokePermissionReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleRevokePermissionReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleRevokePermissionReqUfValid (c : AuthRoleRevokePermissionReqC) : Prop :=
  ufWire authRoleRevokePermissionReqSchema c.uf

theorem authRoleRevokePermissionReqRecs_ok (c : AuthRoleRevokePermissionReqC) (hs : authRoleRevokePermissionReqSize c < 2 ^ 63) :
    ∀ p ∈ authRoleRevokePermissionReqRecs c, Wire.RecOk authRoleRevokePermissionReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, x, u⟩
  simp only [authRoleRevokePermissionReqRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authRoleRevokePermissionReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authRoleRevokePermissionReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [authRoleRevokePermissionReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authRoleRevokePermissionReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize x
      simp only [authRoleRevokePermissionReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authRoleRevokePermissionReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authRoleRevokePermissionReqFold_append (oc : Option AuthRoleRevokePermissionReqC) (a b : List (Nat × Wire.FVal)) :
    authRoleRevokePermissionReqFold oc (a ++ b) = authRoleRevokePermissionReqFold (authRoleRevokePermissionReqFold oc a) b := by
  simp [authRoleRevokePermissionReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthRoleRevokePermissionRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem authRoleRevokePermissionReqDecodeC_enc (c : AuthRoleRevokePermissionReqC) (hu : authRoleRevokePermissionReqUfValid c)
    (he : authRoleRevokePermissionReqStrOk c) (hs : authRoleRevokePermissionReqSize c < 2 ^ 63) :
    authRoleRevokePermissionReqDecodeC (authRoleRevokePermissionReqEnc c) = some c := by
  have hu0 := hu
  rw [authRoleRevokePermissionReqDecodeC, authRoleRevokePermissionReqDecodeInto, authRoleRevokePermissionReqEnc,
    Wire.decode_encode (authRoleRevokePermissionReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, x, u⟩
  simp only [authRoleRevokePermissionReqStrOk] at he
  simp only [Option.bind_some, authRoleRevokePermissionReqRecs, authRoleRevokePermissionReqFold_append]
  have e4 : ∀ c0 : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqFold (some c0) (lenF 1 e) =
      some { c0 with role := if e = [] then c0.role else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authRoleRevokePermissionReqFold]
    · simp only [hd, ite_false, authRoleRevokePermissionReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleRevokePermissionReqApplyK, he, ite_true]
  have e5 : ∀ c0 : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqFold (some c0) (lenF 2 w) =
      some { c0 with key := if w = [] then c0.key else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authRoleRevokePermissionReqFold]
    · simp only [hd, ite_false, authRoleRevokePermissionReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleRevokePermissionReqApplyK]
  have e6 : ∀ c0 : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqFold (some c0) (lenF 3 x) =
      some { c0 with rangeEnd := if x = [] then c0.rangeEnd else x } := by
    intro c0
    unfold lenF
    by_cases hd : x = []
    · subst hd; simp [authRoleRevokePermissionReqFold]
    · simp only [hd, ite_false, authRoleRevokePermissionReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleRevokePermissionReqApplyK]
  rw [e4, e5, e6]
  by_cases hd : e = [] <;> by_cases hd2 : w = [] <;> by_cases hd3 : x = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authRoleRevokePermissionReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;> (try rw [if_neg hd2]) <;> (try rw [if_neg hd3]) <;>
    (try subst hd) <;> (try subst hd2) <;> (try subst hd3) <;> rfl

theorem authRoleRevokePermissionReqStep_drop {c c' : AuthRoleRevokePermissionReqC} {num wt : Nat} {bs r : List w8}
    (h : authRoleRevokePermissionReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleRevokePermissionReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleRevokePermissionReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleRevokePermissionReq (num wt : Nat) :
    Wire.known authRoleRevokePermissionReqSchema num wt = true ↔
      (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2 := by
  simp only [Wire.known, authRoleRevokePermissionReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleRevokePermissionReqStep_len (c : AuthRoleRevokePermissionReqC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    authRoleRevokePermissionReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleRevokePermissionReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleRevokePermissionReqStep
  have : Wire.known authRoleRevokePermissionReqSchema num 2 = true := (known_authRoleRevokePermissionReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleRevokePermissionReqStep_unknown (c : AuthRoleRevokePermissionReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2)) :
    authRoleRevokePermissionReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleRevokePermissionReqStep
  have : Wire.known authRoleRevokePermissionReqSchema num wt = false := by
    cases hk : Wire.known authRoleRevokePermissionReqSchema num wt
    · rfl
    · exact absurd ((known_authRoleRevokePermissionReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authRoleRevokePermissionReqStep_size {c c1 : AuthRoleRevokePermissionReqC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleRevokePermissionReqStep c num wt r = some (c1, r1)) :
    authRoleRevokePermissionReqSize c1 + r1.length ≤ authRoleRevokePermissionReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authRoleRevokePermissionReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl
        · simp only [authRoleRevokePermissionReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authRoleRevokePermissionReqSize, List.length_drop]
            omega
          · simp at h
        all_goals
          simp only [authRoleRevokePermissionReqApplyK, Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lenSize_le (r0.take m)
          rw [hbl] at hb
          simp only [authRoleRevokePermissionReqSize, List.length_drop]
          omega
  · rw [authRoleRevokePermissionReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleRevokePermissionReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleRevokePermissionReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleRevokePermissionReqC), bs.length ≤ n →
    authRoleRevokePermissionReqDecodeInto c bs = some c' → authRoleRevokePermissionReqSize c' ≤ authRoleRevokePermissionReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleRevokePermissionReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleRevokePermissionReqDecodeInto_nil] at h
      cases h; simp
    rw [authRoleRevokePermissionReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleRevokePermissionReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleRevokePermissionReqStep_size hst
        have hsuf := (authRoleRevokePermissionReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleRevokePermissionRequest` is no bigger than its bytes.** -/
theorem authRoleRevokePermissionReqDecodeC_size {bs : List w8} {c : AuthRoleRevokePermissionReqC} (h : authRoleRevokePermissionReqDecodeC bs = some c) :
    authRoleRevokePermissionReqSize c ≤ bs.length := by
  have := authRoleRevokePermissionReqDecodeInto_size bs.length bs authRoleRevokePermissionReqEmpty c (Nat.le_refl _) h
  simpa [authRoleRevokePermissionReqSize, authRoleRevokePermissionReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def authRoleRevokePermissionReqSubValid (c : AuthRoleRevokePermissionReqC) : Prop := authRoleRevokePermissionReqStrOk c

theorem authRoleRevokePermissionReqApplyK_valid {c c1 : AuthRoleRevokePermissionReqC} {p : Nat × Wire.FVal}
    (hc : authRoleRevokePermissionReqSubValid c) (h : authRoleRevokePermissionReqApplyK c p = some c1) : authRoleRevokePermissionReqSubValid c1 := by
  unfold authRoleRevokePermissionReqApplyK at h
  unfold authRoleRevokePermissionReqSubValid authRoleRevokePermissionReqStrOk at hc ⊢
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h; exact hc
  · cases h; exact hc
  · cases h; exact hc

theorem authRoleRevokePermissionReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleRevokePermissionReqC),
    authRoleRevokePermissionReqSubValid c → authRoleRevokePermissionReqFold (some c) ks = some c' → authRoleRevokePermissionReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleRevokePermissionReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleRevokePermissionReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleRevokePermissionReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleRevokePermissionReqFold_none ks
      simp only [authRoleRevokePermissionReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleRevokePermissionReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authRoleRevokePermissionReqDecodeC_valid {bs : List w8} {c : AuthRoleRevokePermissionReqC} (h : authRoleRevokePermissionReqDecodeC bs = some c) :
    authRoleRevokePermissionReqUfValid c ∧ authRoleRevokePermissionReqStrOk c := by
  unfold authRoleRevokePermissionReqDecodeC authRoleRevokePermissionReqDecodeInto at h
  cases hd : Wire.decode authRoleRevokePermissionReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleRevokePermissionReqFold (some authRoleRevokePermissionReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleRevokePermissionReqFold_valid p.1 authRoleRevokePermissionReqEmpty c'
        (by simp [authRoleRevokePermissionReqSubValid, authRoleRevokePermissionReqStrOk, authRoleRevokePermissionReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authRoleRevokePermissionReqEmpty, authRoleRevokePermissionReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-- The decoded content's unknown fields are `ufWire`. -/
theorem authRoleRevokePermissionReqDecodeC_uf {bs : List w8} {c : AuthRoleRevokePermissionReqC}
    (h : authRoleRevokePermissionReqDecodeC bs = some c) : ufWire authRoleRevokePermissionReqSchema c.uf :=
  (authRoleRevokePermissionReqDecodeC_valid h).1

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-empty field of
`src` overwrites `c`'s (the bytes copied), `src`'s unknown fields appended. -/
def authRoleRevokePermissionReqMergeC (c src : AuthRoleRevokePermissionReqC) : AuthRoleRevokePermissionReqC :=
  ⟨if src.role = [] then c.role else src.role, if src.key = [] then c.key else src.key,
   if src.rangeEnd = [] then c.rangeEnd else src.rangeEnd, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthRoleRevokePermissionRequest{}`) holds exactly `src`. -/
theorem authRoleRevokePermissionReqMergeC_empty (src : AuthRoleRevokePermissionReqC) : authRoleRevokePermissionReqMergeC authRoleRevokePermissionReqEmpty src = src := by
  rcases src with ⟨e, w, x, u⟩
  by_cases he : e = [] <;> by_cases hw : w = [] <;> by_cases hx : x = [] <;> simp [authRoleRevokePermissionReqMergeC, authRoleRevokePermissionReqEmpty, he, hw, hx]

end EtcdPb
end EtcdGrove
end Perennial
