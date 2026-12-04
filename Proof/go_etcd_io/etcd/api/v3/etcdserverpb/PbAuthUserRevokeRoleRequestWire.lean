/-
**The wire format of an `etcdserverpb.AuthUserRevokeRoleRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthRoleAddRequestWire.lean` with a second string): `name`, `role` (proto3 `string`s).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;  string role = 2;`

As `LeaseGrantResponse`'s string, each: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authUserRevokeRoleReqApplyK`'s `none`). So a content
marshals iff both strings are valid UTF-8 (`authUserRevokeRoleReqStrOk`, `pbcodec`'s `utf8Valid`), and the round trip
`authUserRevokeRoleReqDecodeC_enc` takes it.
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

/-- **An `AuthUserRevokeRoleRequest`'s wire content**: the strings' bytes and the unknown fields' bytes. -/
structure AuthUserRevokeRoleReqC where
  name : List w8
  role : List w8
  uf : List w8

/-- Both strings are UTF-8 (what a content needs to marshal). -/
def authUserRevokeRoleReqStrOk (c : AuthUserRevokeRoleReqC) : Prop :=
  utf8Valid c.name = true ∧ utf8Valid c.role = true

/-- **protobuf's size of a `AuthUserRevokeRoleRequest`.** -/
def authUserRevokeRoleReqSize (c : AuthUserRevokeRoleReqC) : Nat :=
  EtcdPb.lenSize c.name + EtcdPb.lenSize c.role + c.uf.length

def authUserRevokeRoleReqRecs (c : AuthUserRevokeRoleReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ lenF 2 c.role

/-- **The bytes protobuf-go writes for a `AuthUserRevokeRoleRequest` holding `c`** (for a valid string). -/
def authUserRevokeRoleReqEnc (c : AuthUserRevokeRoleReqC) : List w8 := Wire.encode (authUserRevokeRoleReqRecs c) c.uf

theorem authUserRevokeRoleReqEnc_length (c : AuthUserRevokeRoleReqC) : (authUserRevokeRoleReqEnc c).length = authUserRevokeRoleReqSize c := by
  unfold authUserRevokeRoleReqEnc authUserRevokeRoleReqRecs authUserRevokeRoleReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide)]

/-- **`authUserRevokeRoleReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserRevokeRoleReqEnc_unfold (c : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (if c.role = [] then [] else Wire.tag 2 2 ++ (varintEnc c.role.length ++ c.role)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.name) =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) := by
    unfold lenF
    by_cases hd : c.name = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h5 : Wire.encFields (lenF 2 c.role) =
      (if c.role = [] then [] else Wire.tag 2 2 ++ (varintEnc c.role.length ++ c.role)) := by
    unfold lenF
    by_cases hd : c.role = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authUserRevokeRoleReqEnc authUserRevokeRoleReqRecs Wire.encode
  rw [Wire.encFields_append, h4, h5]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: a string overwritten if
valid UTF-8), or `none` where it is not UTF-8. -/
def authUserRevokeRoleReqApplyK (c : AuthUserRevokeRoleReqC) (p : Nat × Wire.FVal) : Option AuthUserRevokeRoleReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with role := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserRevokeRoleReqFold (oc : Option AuthUserRevokeRoleReqC) (ks : List (Nat × Wire.FVal)) : Option AuthUserRevokeRoleReqC :=
  ks.foldl (fun oc p => oc.bind (authUserRevokeRoleReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthUserRevokeRoleRequest` holding `c`** (merging), or `none` where it errs. -/
def authUserRevokeRoleReqDecodeInto (c : AuthUserRevokeRoleReqC) (bs : List w8) : Option AuthUserRevokeRoleReqC :=
  (Wire.decode authUserRevokeRoleReqSchema bs).bind fun p =>
    (authUserRevokeRoleReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserRevokeRoleReqEmpty : AuthUserRevokeRoleReqC := ⟨[], [], []⟩

/-- **`proto.Unmarshal` into a `AuthUserRevokeRoleRequest`.** -/
def authUserRevokeRoleReqDecodeC (bs : List w8) : Option AuthUserRevokeRoleReqC := authUserRevokeRoleReqDecodeInto authUserRevokeRoleReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserRevokeRoleReqStep (c : AuthUserRevokeRoleReqC) (num wt : Nat) (bs : List w8) : Option (AuthUserRevokeRoleReqC × List w8) :=
  if Wire.known authUserRevokeRoleReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserRevokeRoleReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserRevokeRoleReqFold_none (ks : List (Nat × Wire.FVal)) : authUserRevokeRoleReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserRevokeRoleReqFold] using ih

theorem authUserRevokeRoleReqApplyK_uf {c c' : AuthUserRevokeRoleReqC} {p : Nat × Wire.FVal}
    (h : authUserRevokeRoleReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserRevokeRoleReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authUserRevokeRoleReqApplyK_setuf (c : AuthUserRevokeRoleReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserRevokeRoleReqApplyK { c with uf := u } p =
      (authUserRevokeRoleReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserRevokeRoleReqApplyK
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem authUserRevokeRoleReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserRevokeRoleReqC) (u : List w8),
    authUserRevokeRoleReqFold (some { c with uf := u }) ks =
      (authUserRevokeRoleReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserRevokeRoleReqFold, List.foldl_cons, Option.bind_some]
    rw [authUserRevokeRoleReqApplyK_setuf]
    cases h : authUserRevokeRoleReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserRevokeRoleReqApplyK · p)) none ks = none :=
        authUserRevokeRoleReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserRevokeRoleReqFold] at this
      exact this

theorem authUserRevokeRoleReqDecodeInto_nil (c : AuthUserRevokeRoleReqC) : authUserRevokeRoleReqDecodeInto c [] = some c := by
  simp [authUserRevokeRoleReqDecodeInto, Wire.decode_nil, authUserRevokeRoleReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserRevokeRoleReqDecodeInto_step (c : AuthUserRevokeRoleReqC) (bs : List w8) (hne : bs ≠ []) :
    authUserRevokeRoleReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserRevokeRoleReqStep c num wt r with
          | none => none
          | some (c', r') => authUserRevokeRoleReqDecodeInto c' r' := by
  unfold authUserRevokeRoleReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserRevokeRoleReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserRevokeRoleReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserRevokeRoleReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserRevokeRoleReqFold, List.foldl_cons, ha]
            have := authUserRevokeRoleReqFold_none p.1
            simp only [authUserRevokeRoleReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserRevokeRoleReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserRevokeRoleReqFold, List.foldl_cons, ha]
            have hu := authUserRevokeRoleReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserRevokeRoleReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserRevokeRoleReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserRevokeRoleReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserRevokeRoleReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserRevokeRoleReqUfValid (c : AuthUserRevokeRoleReqC) : Prop :=
  ufWire authUserRevokeRoleReqSchema c.uf

theorem authUserRevokeRoleReqRecs_ok (c : AuthUserRevokeRoleReqC) (hs : authUserRevokeRoleReqSize c < 2 ^ 63) :
    ∀ p ∈ authUserRevokeRoleReqRecs c, Wire.RecOk authUserRevokeRoleReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, u⟩
  simp only [authUserRevokeRoleReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authUserRevokeRoleReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserRevokeRoleReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [authUserRevokeRoleReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserRevokeRoleReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authUserRevokeRoleReqFold_append (oc : Option AuthUserRevokeRoleReqC) (a b : List (Nat × Wire.FVal)) :
    authUserRevokeRoleReqFold oc (a ++ b) = authUserRevokeRoleReqFold (authUserRevokeRoleReqFold oc a) b := by
  simp [authUserRevokeRoleReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthUserRevokeRoleRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem authUserRevokeRoleReqDecodeC_enc (c : AuthUserRevokeRoleReqC) (hu : authUserRevokeRoleReqUfValid c)
    (he : authUserRevokeRoleReqStrOk c) (hs : authUserRevokeRoleReqSize c < 2 ^ 63) :
    authUserRevokeRoleReqDecodeC (authUserRevokeRoleReqEnc c) = some c := by
  have hu0 := hu
  rw [authUserRevokeRoleReqDecodeC, authUserRevokeRoleReqDecodeInto, authUserRevokeRoleReqEnc,
    Wire.decode_encode (authUserRevokeRoleReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, u⟩
  obtain ⟨he, hw⟩ := he
  simp only at he hw
  simp only [Option.bind_some, authUserRevokeRoleReqRecs, authUserRevokeRoleReqFold_append]
  have e4 : ∀ c0 : AuthUserRevokeRoleReqC, authUserRevokeRoleReqFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authUserRevokeRoleReqFold]
    · simp only [hd, ite_false, authUserRevokeRoleReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserRevokeRoleReqApplyK, he, ite_true]
  have e5 : ∀ c0 : AuthUserRevokeRoleReqC, authUserRevokeRoleReqFold (some c0) (lenF 2 w) =
      some { c0 with role := if w = [] then c0.role else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authUserRevokeRoleReqFold]
    · simp only [hd, ite_false, authUserRevokeRoleReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserRevokeRoleReqApplyK, hw, ite_true]
  rw [e4, e5]
  by_cases hd : e = [] <;> by_cases hd2 : w = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authUserRevokeRoleReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;> (try rw [if_neg hd2]) <;>
    (try subst hd) <;> (try subst hd2) <;> rfl

theorem authUserRevokeRoleReqStep_drop {c c' : AuthUserRevokeRoleReqC} {num wt : Nat} {bs r : List w8}
    (h : authUserRevokeRoleReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserRevokeRoleReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserRevokeRoleReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUserRevokeRoleReq (num wt : Nat) :
    Wire.known authUserRevokeRoleReqSchema num wt = true ↔
      (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authUserRevokeRoleReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserRevokeRoleReqStep_len (c : AuthUserRevokeRoleReqC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    authUserRevokeRoleReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserRevokeRoleReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserRevokeRoleReqStep
  have : Wire.known authUserRevokeRoleReqSchema num 2 = true := (known_authUserRevokeRoleReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserRevokeRoleReqStep_unknown (c : AuthUserRevokeRoleReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authUserRevokeRoleReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserRevokeRoleReqStep
  have : Wire.known authUserRevokeRoleReqSchema num wt = false := by
    cases hk : Wire.known authUserRevokeRoleReqSchema num wt
    · rfl
    · exact absurd ((known_authUserRevokeRoleReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserRevokeRoleReqStep_size {c c1 : AuthUserRevokeRoleReqC} {num wt : Nat} {r r1 : List w8}
    (h : authUserRevokeRoleReqStep c num wt r = some (c1, r1)) :
    authUserRevokeRoleReqSize c1 + r1.length ≤ authUserRevokeRoleReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authUserRevokeRoleReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        all_goals
          simp only [authUserRevokeRoleReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authUserRevokeRoleReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authUserRevokeRoleReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserRevokeRoleReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserRevokeRoleReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserRevokeRoleReqC), bs.length ≤ n →
    authUserRevokeRoleReqDecodeInto c bs = some c' → authUserRevokeRoleReqSize c' ≤ authUserRevokeRoleReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserRevokeRoleReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserRevokeRoleReqDecodeInto_nil] at h
      cases h; simp
    rw [authUserRevokeRoleReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserRevokeRoleReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserRevokeRoleReqStep_size hst
        have hsuf := (authUserRevokeRoleReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserRevokeRoleRequest` is no bigger than its bytes.** -/
theorem authUserRevokeRoleReqDecodeC_size {bs : List w8} {c : AuthUserRevokeRoleReqC} (h : authUserRevokeRoleReqDecodeC bs = some c) :
    authUserRevokeRoleReqSize c ≤ bs.length := by
  have := authUserRevokeRoleReqDecodeInto_size bs.length bs authUserRevokeRoleReqEmpty c (Nat.le_refl _) h
  simpa [authUserRevokeRoleReqSize, authUserRevokeRoleReqEmpty, EtcdPb.lenSize] using this

/-- The strings are UTF-8. -/
def authUserRevokeRoleReqSubValid (c : AuthUserRevokeRoleReqC) : Prop := authUserRevokeRoleReqStrOk c

theorem authUserRevokeRoleReqApplyK_valid {c c1 : AuthUserRevokeRoleReqC} {p : Nat × Wire.FVal}
    (hc : authUserRevokeRoleReqSubValid c) (h : authUserRevokeRoleReqApplyK c p = some c1) : authUserRevokeRoleReqSubValid c1 := by
  unfold authUserRevokeRoleReqApplyK at h
  unfold authUserRevokeRoleReqSubValid authUserRevokeRoleReqStrOk at hc ⊢
  split at h
  · split at h
    · cases h; exact ⟨by assumption, hc.2⟩
    · cases h
  · split at h
    · cases h; exact ⟨hc.1, by assumption⟩
    · cases h
  · cases h; exact hc

theorem authUserRevokeRoleReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserRevokeRoleReqC),
    authUserRevokeRoleReqSubValid c → authUserRevokeRoleReqFold (some c) ks = some c' → authUserRevokeRoleReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserRevokeRoleReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserRevokeRoleReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserRevokeRoleReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserRevokeRoleReqFold_none ks
      simp only [authUserRevokeRoleReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserRevokeRoleReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authUserRevokeRoleReqDecodeC_valid {bs : List w8} {c : AuthUserRevokeRoleReqC} (h : authUserRevokeRoleReqDecodeC bs = some c) :
    authUserRevokeRoleReqUfValid c ∧ authUserRevokeRoleReqStrOk c := by
  unfold authUserRevokeRoleReqDecodeC authUserRevokeRoleReqDecodeInto at h
  cases hd : Wire.decode authUserRevokeRoleReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserRevokeRoleReqFold (some authUserRevokeRoleReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserRevokeRoleReqFold_valid p.1 authUserRevokeRoleReqEmpty c'
        (by simp [authUserRevokeRoleReqSubValid, authUserRevokeRoleReqStrOk, authUserRevokeRoleReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authUserRevokeRoleReqEmpty, authUserRevokeRoleReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-empty string of
`src` overwrites `c`'s, `src`'s unknown fields appended. -/
def authUserRevokeRoleReqMergeC (c src : AuthUserRevokeRoleReqC) : AuthUserRevokeRoleReqC :=
  ⟨if src.name = [] then c.name else src.name, if src.role = [] then c.role else src.role,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthUserRevokeRoleRequest{}`) holds exactly `src`. -/
theorem authUserRevokeRoleReqMergeC_empty (src : AuthUserRevokeRoleReqC) : authUserRevokeRoleReqMergeC authUserRevokeRoleReqEmpty src = src := by
  rcases src with ⟨e, w, u⟩
  by_cases he : e = [] <;> by_cases hw : w = [] <;> simp [authUserRevokeRoleReqMergeC, authUserRevokeRoleReqEmpty, he, hw]

end EtcdPb
end EtcdGrove
end Perennial
