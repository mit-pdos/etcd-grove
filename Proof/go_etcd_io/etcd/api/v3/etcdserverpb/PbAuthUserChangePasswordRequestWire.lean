/-
**The wire format of an `etcdserverpb.AuthUserChangePasswordRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthenticateRequestWire.lean` with a third string): `name`, `password`, `hashedPassword` (proto3 `string`s).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;  string password = 2;  string hashedPassword = 3;`

As `LeaseGrantResponse`'s string, each: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authUserChangePasswordReqApplyK`'s `none`). So a content
marshals iff its strings are valid UTF-8 (`authUserChangePasswordReqStrOk`, `pbcodec`'s `utf8Valid`), and the round trip
`authUserChangePasswordReqDecodeC_enc` takes it.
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

/-- **An `AuthUserChangePasswordRequest`'s wire content**: the strings' bytes and the unknown fields' bytes. -/
structure AuthUserChangePasswordReqC where
  name : List w8
  password : List w8
  hashedPassword : List w8
  uf : List w8

/-- The strings are UTF-8 (what a content needs to marshal). -/
def authUserChangePasswordReqStrOk (c : AuthUserChangePasswordReqC) : Prop :=
  utf8Valid c.name = true ∧ utf8Valid c.password = true ∧ utf8Valid c.hashedPassword = true

/-- **protobuf's size of a `AuthUserChangePasswordRequest`.** -/
def authUserChangePasswordReqSize (c : AuthUserChangePasswordReqC) : Nat :=
  EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.lenSize c.hashedPassword + c.uf.length

def authUserChangePasswordReqRecs (c : AuthUserChangePasswordReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ lenF 2 c.password ++ lenF 3 c.hashedPassword

/-- **The bytes protobuf-go writes for a `AuthUserChangePasswordRequest` holding `c`** (for a valid string). -/
def authUserChangePasswordReqEnc (c : AuthUserChangePasswordReqC) : List w8 := Wire.encode (authUserChangePasswordReqRecs c) c.uf

theorem authUserChangePasswordReqEnc_length (c : AuthUserChangePasswordReqC) : (authUserChangePasswordReqEnc c).length = authUserChangePasswordReqSize c := by
  unfold authUserChangePasswordReqEnc authUserChangePasswordReqRecs authUserChangePasswordReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), lenF_length 3 (by decide)]

/-- **`authUserChangePasswordReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserChangePasswordReqEnc_unfold (c : AuthUserChangePasswordReqC) :
    authUserChangePasswordReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++
      (if c.hashedPassword = [] then [] else
        Wire.tag 3 2 ++ (varintEnc c.hashedPassword.length ++ c.hashedPassword)) ++ c.uf := by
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
  have h6 : Wire.encFields (lenF 3 c.hashedPassword) =
      (if c.hashedPassword = [] then [] else
        Wire.tag 3 2 ++ (varintEnc c.hashedPassword.length ++ c.hashedPassword)) := by
    unfold lenF
    by_cases hd : c.hashedPassword = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authUserChangePasswordReqEnc authUserChangePasswordReqRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h4, h5, h6]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: a string overwritten if
valid UTF-8), or `none` where it is not UTF-8. -/
def authUserChangePasswordReqApplyK (c : AuthUserChangePasswordReqC) (p : Nat × Wire.FVal) : Option AuthUserChangePasswordReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with password := bs } else none
  | (3, .len bs) => if utf8Valid bs then some { c with hashedPassword := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserChangePasswordReqFold (oc : Option AuthUserChangePasswordReqC) (ks : List (Nat × Wire.FVal)) : Option AuthUserChangePasswordReqC :=
  ks.foldl (fun oc p => oc.bind (authUserChangePasswordReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthUserChangePasswordRequest` holding `c`** (merging), or `none` where it errs. -/
def authUserChangePasswordReqDecodeInto (c : AuthUserChangePasswordReqC) (bs : List w8) : Option AuthUserChangePasswordReqC :=
  (Wire.decode authUserChangePasswordReqSchema bs).bind fun p =>
    (authUserChangePasswordReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserChangePasswordReqEmpty : AuthUserChangePasswordReqC := ⟨[], [], [], []⟩

/-- **`proto.Unmarshal` into a `AuthUserChangePasswordRequest`.** -/
def authUserChangePasswordReqDecodeC (bs : List w8) : Option AuthUserChangePasswordReqC := authUserChangePasswordReqDecodeInto authUserChangePasswordReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserChangePasswordReqStep (c : AuthUserChangePasswordReqC) (num wt : Nat) (bs : List w8) : Option (AuthUserChangePasswordReqC × List w8) :=
  if Wire.known authUserChangePasswordReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserChangePasswordReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserChangePasswordReqFold_none (ks : List (Nat × Wire.FVal)) : authUserChangePasswordReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserChangePasswordReqFold] using ih

theorem authUserChangePasswordReqApplyK_uf {c c' : AuthUserChangePasswordReqC} {p : Nat × Wire.FVal}
    (h : authUserChangePasswordReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserChangePasswordReqApplyK at h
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

theorem authUserChangePasswordReqApplyK_setuf (c : AuthUserChangePasswordReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserChangePasswordReqApplyK { c with uf := u } p =
      (authUserChangePasswordReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserChangePasswordReqApplyK
  split
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem authUserChangePasswordReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserChangePasswordReqC) (u : List w8),
    authUserChangePasswordReqFold (some { c with uf := u }) ks =
      (authUserChangePasswordReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserChangePasswordReqFold, List.foldl_cons, Option.bind_some]
    rw [authUserChangePasswordReqApplyK_setuf]
    cases h : authUserChangePasswordReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserChangePasswordReqApplyK · p)) none ks = none :=
        authUserChangePasswordReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserChangePasswordReqFold] at this
      exact this

theorem authUserChangePasswordReqDecodeInto_nil (c : AuthUserChangePasswordReqC) : authUserChangePasswordReqDecodeInto c [] = some c := by
  simp [authUserChangePasswordReqDecodeInto, Wire.decode_nil, authUserChangePasswordReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserChangePasswordReqDecodeInto_step (c : AuthUserChangePasswordReqC) (bs : List w8) (hne : bs ≠ []) :
    authUserChangePasswordReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserChangePasswordReqStep c num wt r with
          | none => none
          | some (c', r') => authUserChangePasswordReqDecodeInto c' r' := by
  unfold authUserChangePasswordReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserChangePasswordReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserChangePasswordReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserChangePasswordReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserChangePasswordReqFold, List.foldl_cons, ha]
            have := authUserChangePasswordReqFold_none p.1
            simp only [authUserChangePasswordReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserChangePasswordReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserChangePasswordReqFold, List.foldl_cons, ha]
            have hu := authUserChangePasswordReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserChangePasswordReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserChangePasswordReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserChangePasswordReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserChangePasswordReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserChangePasswordReqUfValid (c : AuthUserChangePasswordReqC) : Prop :=
  ufWire authUserChangePasswordReqSchema c.uf

theorem authUserChangePasswordReqRecs_ok (c : AuthUserChangePasswordReqC) (hs : authUserChangePasswordReqSize c < 2 ^ 63) :
    ∀ p ∈ authUserChangePasswordReqRecs c, Wire.RecOk authUserChangePasswordReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, x, u⟩
  simp only [authUserChangePasswordReqRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authUserChangePasswordReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserChangePasswordReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [authUserChangePasswordReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserChangePasswordReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize x
      simp only [authUserChangePasswordReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserChangePasswordReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authUserChangePasswordReqFold_append (oc : Option AuthUserChangePasswordReqC) (a b : List (Nat × Wire.FVal)) :
    authUserChangePasswordReqFold oc (a ++ b) = authUserChangePasswordReqFold (authUserChangePasswordReqFold oc a) b := by
  simp [authUserChangePasswordReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthUserChangePasswordRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem authUserChangePasswordReqDecodeC_enc (c : AuthUserChangePasswordReqC) (hu : authUserChangePasswordReqUfValid c)
    (he : authUserChangePasswordReqStrOk c) (hs : authUserChangePasswordReqSize c < 2 ^ 63) :
    authUserChangePasswordReqDecodeC (authUserChangePasswordReqEnc c) = some c := by
  have hu0 := hu
  rw [authUserChangePasswordReqDecodeC, authUserChangePasswordReqDecodeInto, authUserChangePasswordReqEnc,
    Wire.decode_encode (authUserChangePasswordReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, x, u⟩
  obtain ⟨he, hw, hx⟩ := he
  simp only at he hw hx
  simp only [Option.bind_some, authUserChangePasswordReqRecs, authUserChangePasswordReqFold_append]
  have e4 : ∀ c0 : AuthUserChangePasswordReqC, authUserChangePasswordReqFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authUserChangePasswordReqFold]
    · simp only [hd, ite_false, authUserChangePasswordReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserChangePasswordReqApplyK, he, ite_true]
  have e5 : ∀ c0 : AuthUserChangePasswordReqC, authUserChangePasswordReqFold (some c0) (lenF 2 w) =
      some { c0 with password := if w = [] then c0.password else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authUserChangePasswordReqFold]
    · simp only [hd, ite_false, authUserChangePasswordReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserChangePasswordReqApplyK, hw, ite_true]
  have e6 : ∀ c0 : AuthUserChangePasswordReqC, authUserChangePasswordReqFold (some c0) (lenF 3 x) =
      some { c0 with hashedPassword := if x = [] then c0.hashedPassword else x } := by
    intro c0
    unfold lenF
    by_cases hd : x = []
    · subst hd; simp [authUserChangePasswordReqFold]
    · simp only [hd, ite_false, authUserChangePasswordReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserChangePasswordReqApplyK, hx, ite_true]
  rw [e4, e5, e6]
  by_cases hd : e = [] <;> by_cases hd2 : w = [] <;> by_cases hd3 : x = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authUserChangePasswordReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;> (try rw [if_neg hd2]) <;> (try rw [if_neg hd3]) <;>
    (try subst hd) <;> (try subst hd2) <;> (try subst hd3) <;> rfl

theorem authUserChangePasswordReqStep_drop {c c' : AuthUserChangePasswordReqC} {num wt : Nat} {bs r : List w8}
    (h : authUserChangePasswordReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserChangePasswordReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserChangePasswordReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUserChangePasswordReq (num wt : Nat) :
    Wire.known authUserChangePasswordReqSchema num wt = true ↔
      (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2 := by
  simp only [Wire.known, authUserChangePasswordReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserChangePasswordReqStep_len (c : AuthUserChangePasswordReqC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3) (bs : List w8) :
    authUserChangePasswordReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserChangePasswordReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserChangePasswordReqStep
  have : Wire.known authUserChangePasswordReqSchema num 2 = true := (known_authUserChangePasswordReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserChangePasswordReqStep_unknown (c : AuthUserChangePasswordReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2)) :
    authUserChangePasswordReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserChangePasswordReqStep
  have : Wire.known authUserChangePasswordReqSchema num wt = false := by
    cases hk : Wire.known authUserChangePasswordReqSchema num wt
    · rfl
    · exact absurd ((known_authUserChangePasswordReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserChangePasswordReqStep_size {c c1 : AuthUserChangePasswordReqC} {num wt : Nat} {r r1 : List w8}
    (h : authUserChangePasswordReqStep c num wt r = some (c1, r1)) :
    authUserChangePasswordReqSize c1 + r1.length ≤ authUserChangePasswordReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authUserChangePasswordReqStep_len c num hn] at h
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
          simp only [authUserChangePasswordReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authUserChangePasswordReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authUserChangePasswordReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserChangePasswordReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserChangePasswordReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserChangePasswordReqC), bs.length ≤ n →
    authUserChangePasswordReqDecodeInto c bs = some c' → authUserChangePasswordReqSize c' ≤ authUserChangePasswordReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserChangePasswordReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserChangePasswordReqDecodeInto_nil] at h
      cases h; simp
    rw [authUserChangePasswordReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserChangePasswordReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserChangePasswordReqStep_size hst
        have hsuf := (authUserChangePasswordReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserChangePasswordRequest` is no bigger than its bytes.** -/
theorem authUserChangePasswordReqDecodeC_size {bs : List w8} {c : AuthUserChangePasswordReqC} (h : authUserChangePasswordReqDecodeC bs = some c) :
    authUserChangePasswordReqSize c ≤ bs.length := by
  have := authUserChangePasswordReqDecodeInto_size bs.length bs authUserChangePasswordReqEmpty c (Nat.le_refl _) h
  simpa [authUserChangePasswordReqSize, authUserChangePasswordReqEmpty, EtcdPb.lenSize] using this

/-- The strings are UTF-8. -/
def authUserChangePasswordReqSubValid (c : AuthUserChangePasswordReqC) : Prop := authUserChangePasswordReqStrOk c

theorem authUserChangePasswordReqApplyK_valid {c c1 : AuthUserChangePasswordReqC} {p : Nat × Wire.FVal}
    (hc : authUserChangePasswordReqSubValid c) (h : authUserChangePasswordReqApplyK c p = some c1) : authUserChangePasswordReqSubValid c1 := by
  unfold authUserChangePasswordReqApplyK at h
  unfold authUserChangePasswordReqSubValid authUserChangePasswordReqStrOk at hc ⊢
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

theorem authUserChangePasswordReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserChangePasswordReqC),
    authUserChangePasswordReqSubValid c → authUserChangePasswordReqFold (some c) ks = some c' → authUserChangePasswordReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserChangePasswordReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserChangePasswordReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserChangePasswordReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserChangePasswordReqFold_none ks
      simp only [authUserChangePasswordReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserChangePasswordReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authUserChangePasswordReqDecodeC_valid {bs : List w8} {c : AuthUserChangePasswordReqC} (h : authUserChangePasswordReqDecodeC bs = some c) :
    authUserChangePasswordReqUfValid c ∧ authUserChangePasswordReqStrOk c := by
  unfold authUserChangePasswordReqDecodeC authUserChangePasswordReqDecodeInto at h
  cases hd : Wire.decode authUserChangePasswordReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserChangePasswordReqFold (some authUserChangePasswordReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserChangePasswordReqFold_valid p.1 authUserChangePasswordReqEmpty c'
        (by simp [authUserChangePasswordReqSubValid, authUserChangePasswordReqStrOk, authUserChangePasswordReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authUserChangePasswordReqEmpty, authUserChangePasswordReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-empty string of
`src` overwrites `c`'s, `src`'s unknown fields appended. -/
def authUserChangePasswordReqMergeC (c src : AuthUserChangePasswordReqC) : AuthUserChangePasswordReqC :=
  ⟨if src.name = [] then c.name else src.name, if src.password = [] then c.password else src.password,
   if src.hashedPassword = [] then c.hashedPassword else src.hashedPassword, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthUserChangePasswordRequest{}`) holds exactly `src`. -/
theorem authUserChangePasswordReqMergeC_empty (src : AuthUserChangePasswordReqC) : authUserChangePasswordReqMergeC authUserChangePasswordReqEmpty src = src := by
  rcases src with ⟨e, w, x, u⟩
  by_cases he : e = [] <;> by_cases hw : w = [] <;> by_cases hx : x = [] <;> simp [authUserChangePasswordReqMergeC, authUserChangePasswordReqEmpty, he, hw, hx]

end EtcdPb
end EtcdGrove
end Perennial
