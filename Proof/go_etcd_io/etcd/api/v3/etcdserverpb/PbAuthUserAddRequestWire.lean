/-
**The wire format of an `etcdserverpb.AuthUserAddRequest`** (#37 S4.3 batch F, 2026-12-03; by the S4.1 recipe:
`PbLeaseGrantResponseWire.lean`'s sub-message and string, its sub-message `authpb.UserAddOptions` at field 3 and
its scalars strings, as `PbAuthUserChangePasswordRequestWire.lean`'s): `name`, `password`, `hashedPassword`
(proto3 `string`s) and `options` (an `authpb.UserAddOptions`, `PbUserAddOptionsWire.lean`).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;  string password = 2;  authpb.UserAddOptions options = 3;  string hashedPassword = 4;`

Each string is written as a `bytes` field (iff non-empty, its length and bytes), checked valid UTF-8 on both
sides (the encoder appends it and then fails, the decoder fails: `authUserAddReqApplyK`'s `none`), so a
content marshals iff its strings are valid UTF-8 (`authUserAddReqStrOk`). The sub-message is written iff
present (its length, its encoding); a record of it is decoded into the present one (allocated empty if
nil), merging.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptionsWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-! ### `UserAddOptions` as a sub-message (as `ResponseHeader`'s `hdrDecodeInto_*`) -/

theorem userAddOptsDecodeInto_uf {bs : List w8} {c c' : UserAddOptsC} (hc : ufWire userAddOptsSchema c.uf)
    (h : userAddOptsDecodeInto c bs = some c') : ufWire userAddOptsSchema c'.uf := by
  unfold userAddOptsDecodeInto at h
  cases hd : Wire.decode userAddOptsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [userAddOptsMerge]
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem userAddOptsDecodeInto_size' {c c' : UserAddOptsC} {bs : List w8} (h : userAddOptsDecodeInto c bs = some c') :
    userAddOptsSize c' ≤ userAddOptsSize c + bs.length :=
  userAddOptsDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem userAddOptsDecodeInto_enc (c : UserAddOptsC) (hu : ufWire userAddOptsSchema c.uf) :
    userAddOptsDecodeInto userAddOptsEmpty (userAddOptsEnc c) = some c :=
  userAddOptsDecodeC_enc c hu

/-! ## The content and its encoding -/

/-- **An `AuthUserAddRequest`'s wire content**: the strings' bytes, the sub-message's presence and content,
and the unknown fields' bytes. -/
structure AuthUserAddReqC where
  name : List w8
  password : List w8
  options : Option UserAddOptsC
  hashedPassword : List w8
  uf : List w8

/-- The strings are UTF-8 (what a content needs to marshal). -/
def authUserAddReqStrOk (c : AuthUserAddReqC) : Prop :=
  utf8Valid c.name = true ∧ utf8Valid c.password = true ∧ utf8Valid c.hashedPassword = true

/-- **protobuf's size of an `AuthUserAddRequest`.** -/
def authUserAddReqSize (c : AuthUserAddReqC) : Nat :=
  EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + optLenSize (c.options.map userAddOptsSize) +
    EtcdPb.lenSize c.hashedPassword + c.uf.length

def authUserAddReqRecs (c : AuthUserAddReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ lenF 2 c.password ++ Wire.optF 3 (fun o => .len (userAddOptsEnc o)) c.options ++
    lenF 4 c.hashedPassword

/-- **The bytes protobuf-go writes for an `AuthUserAddRequest` holding `c`** (for valid strings). -/
def authUserAddReqEnc (c : AuthUserAddReqC) : List w8 := Wire.encode (authUserAddReqRecs c) c.uf

theorem authUserAddReq_optF_length (o : Option UserAddOptsC) :
    (Wire.encFields (Wire.optF 3 (fun o => .len (userAddOptsEnc o)) o)).length =
      optLenSize (o.map userAddOptsSize) := by
  cases o <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, userAddOptsEnc_length, varintSize] <;> omega

theorem authUserAddReqEnc_length (c : AuthUserAddReqC) : (authUserAddReqEnc c).length = authUserAddReqSize c := by
  unfold authUserAddReqEnc authUserAddReqRecs authUserAddReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide), lenF_length 4 (by decide),
    authUserAddReq_optF_length]

theorem encFields_lenF_ite (num : Nat) (e : List w8) :
    Wire.encFields (lenF num e) = (if e = [] then [] else Wire.tag num 2 ++ (varintEnc e.length ++ e)) := by
  unfold lenF
  by_cases hd : e = []
  · simp [hd, Wire.encFields]
  · rw [if_neg hd, if_neg hd]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **`authUserAddReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserAddReqEnc_unfold (c : AuthUserAddReqC) :
    authUserAddReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++
      (match c.options with
        | none => [] | some o => Wire.tag 3 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o)) ++
      (if c.hashedPassword = [] then [] else
        Wire.tag 4 2 ++ (varintEnc c.hashedPassword.length ++ c.hashedPassword)) ++ c.uf := by
  have h3 : Wire.encFields (Wire.optF 3 (fun o => .len (userAddOptsEnc o)) c.options) =
      (match c.options with
        | none => [] | some o => Wire.tag 3 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o)) := by
    cases c.options <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, userAddOptsEnc_length]
  unfold authUserAddReqEnc authUserAddReqRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, encFields_lenF_ite,
    encFields_lenF_ite, encFields_lenF_ite, h3]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: a string overwritten if
valid UTF-8; the sub-message's bytes decoded into it, allocated empty if nil), or `none` where a string is not
UTF-8 or the sub-message's bytes do not decode. -/
def authUserAddReqApplyK (c : AuthUserAddReqC) (p : Nat × Wire.FVal) : Option AuthUserAddReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with password := bs } else none
  | (3, .len bs) =>
    (userAddOptsDecodeInto (c.options.getD userAddOptsEmpty) bs).map fun o => { c with options := some o }
  | (4, .len bs) => if utf8Valid bs then some { c with hashedPassword := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserAddReqFold (oc : Option AuthUserAddReqC) (ks : List (Nat × Wire.FVal)) : Option AuthUserAddReqC :=
  ks.foldl (fun oc p => oc.bind (authUserAddReqApplyK · p)) oc

/-- **`bs` decoded into an `AuthUserAddRequest` holding `c`** (merging), or `none` where it errs. -/
def authUserAddReqDecodeInto (c : AuthUserAddReqC) (bs : List w8) : Option AuthUserAddReqC :=
  (Wire.decode authUserAddReqSchema bs).bind fun p =>
    (authUserAddReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserAddReqEmpty : AuthUserAddReqC := ⟨[], [], none, [], []⟩

/-- **`proto.Unmarshal` into an `AuthUserAddRequest`.** -/
def authUserAddReqDecodeC (bs : List w8) : Option AuthUserAddReqC := authUserAddReqDecodeInto authUserAddReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserAddReqStep (c : AuthUserAddReqC) (num wt : Nat) (bs : List w8) : Option (AuthUserAddReqC × List w8) :=
  if Wire.known authUserAddReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserAddReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserAddReqFold_none (ks : List (Nat × Wire.FVal)) : authUserAddReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserAddReqFold] using ih

theorem authUserAddReqApplyK_uf {c c' : AuthUserAddReqC} {p : Nat × Wire.FVal}
    (h : authUserAddReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserAddReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authUserAddReqApplyK_setuf (c : AuthUserAddReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserAddReqApplyK { c with uf := u } p =
      (authUserAddReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserAddReqApplyK
  split
  · split <;> rfl
  · split <;> rfl
  · cases userAddOptsDecodeInto _ _ <;> rfl
  · split <;> rfl
  · rfl

theorem authUserAddReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserAddReqC) (u : List w8),
    authUserAddReqFold (some { c with uf := u }) ks =
      (authUserAddReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserAddReqFold, List.foldl_cons, Option.bind_some]
    rw [authUserAddReqApplyK_setuf]
    cases h : authUserAddReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserAddReqApplyK · p)) none ks = none :=
        authUserAddReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserAddReqFold] at this
      exact this

theorem authUserAddReqDecodeInto_nil (c : AuthUserAddReqC) : authUserAddReqDecodeInto c [] = some c := by
  simp [authUserAddReqDecodeInto, Wire.decode_nil, authUserAddReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserAddReqDecodeInto_step (c : AuthUserAddReqC) (bs : List w8) (hne : bs ≠ []) :
    authUserAddReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserAddReqStep c num wt r with
          | none => none
          | some (c', r') => authUserAddReqDecodeInto c' r' := by
  unfold authUserAddReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserAddReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserAddReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserAddReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserAddReqFold, List.foldl_cons, ha]
            have := authUserAddReqFold_none p.1
            simp only [authUserAddReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserAddReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserAddReqFold, List.foldl_cons, ha]
            have hu := authUserAddReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserAddReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserAddReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserAddReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserAddReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserAddReqUfValid (c : AuthUserAddReqC) : Prop :=
  ufWire authUserAddReqSchema c.uf ∧ (∀ o, c.options = some o → ufWire userAddOptsSchema o.uf)

theorem authUserAddReq_lenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29)
    (hk : Wire.known authUserAddReqSchema num 2) (e : List w8) (hb : e.length < 2 ^ 64) :
    ∀ p ∈ lenF num e, Wire.RecOk authUserAddReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, by simpa [Wire.FVal.wt] using hk, by simp [Wire.FVal.Fits]; omega⟩

theorem authUserAddReqRecs_ok (c : AuthUserAddReqC) (hs : authUserAddReqSize c < 2 ^ 63) :
    ∀ p ∈ authUserAddReqRecs c, Wire.RecOk authUserAddReqSchema p := by
  intro p hp
  rcases c with ⟨n, w, o, e, u⟩
  have hn := length_le_lenSize n
  have hw := length_le_lenSize w
  have he := length_le_lenSize e
  simp only [authUserAddReqSize] at hs
  simp only [authUserAddReqRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · exact authUserAddReq_lenF_ok 1 (by decide) (by decide) (by decide) n (by omega) p hp
  · exact authUserAddReq_lenF_ok 2 (by decide) (by decide) (by decide) w (by omega) p hp
  · cases o with
    | none => simp at hp
    | some o =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, authUserAddReqSchema, Wire.FVal.wt], ?_⟩
      show (userAddOptsEnc o).length < 2 ^ 64
      rw [userAddOptsEnc_length]
      simp only [Option.map_some, optLenSize] at hs
      omega
  · exact authUserAddReq_lenF_ok 4 (by decide) (by decide) (by decide) e (by omega) p hp

theorem authUserAddReqFold_append (oc : Option AuthUserAddReqC) (a b : List (Nat × Wire.FVal)) :
    authUserAddReqFold oc (a ++ b) = authUserAddReqFold (authUserAddReqFold oc a) b := by
  simp [authUserAddReqFold, List.foldl_append]

theorem ite_nil_self (e : List w8) : (if e = [] then ([] : List w8) else e) = e := by
  split <;> simp_all

/-- **`proto.Unmarshal` decodes an `AuthUserAddRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem authUserAddReqDecodeC_enc (c : AuthUserAddReqC) (hu : authUserAddReqUfValid c)
    (hm : authUserAddReqStrOk c) (hs : authUserAddReqSize c < 2 ^ 63) :
    authUserAddReqDecodeC (authUserAddReqEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hn, hw, he⟩ := hm
  rw [authUserAddReqDecodeC, authUserAddReqDecodeInto, authUserAddReqEnc,
    Wire.decode_encode (authUserAddReqRecs_ok c hs) hu0]
  rcases c with ⟨n, w, o, e, u⟩
  simp only at hn hw he hu1
  simp only [Option.bind_some, authUserAddReqRecs, authUserAddReqFold_append]
  have e1 : ∀ c0 : AuthUserAddReqC, authUserAddReqFold (some c0) (lenF 1 n) =
      some { c0 with name := if n = [] then c0.name else n } := by
    intro c0
    unfold lenF
    by_cases hd : n = []
    · subst hd; simp [authUserAddReqFold]
    · simp only [hd, ite_false, authUserAddReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserAddReqApplyK, hn, ite_true]
  have e2 : ∀ c0 : AuthUserAddReqC, authUserAddReqFold (some c0) (lenF 2 w) =
      some { c0 with password := if w = [] then c0.password else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authUserAddReqFold]
    · simp only [hd, ite_false, authUserAddReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserAddReqApplyK, hw, ite_true]
  have e3 : ∀ c0 : AuthUserAddReqC, c0.options = none →
      authUserAddReqFold (some c0) (Wire.optF 3 (fun o => .len (userAddOptsEnc o)) o) =
      some { c0 with options := o } := by
    intro c0 h0
    cases o with
    | none => cases c0; simp_all [authUserAddReqFold, Wire.optF]
    | some o =>
      have := userAddOptsDecodeInto_enc o (hu1 o rfl)
      simp [authUserAddReqFold, authUserAddReqApplyK, h0, this, Wire.optF]
  have e4 : ∀ c0 : AuthUserAddReqC, authUserAddReqFold (some c0) (lenF 4 e) =
      some { c0 with hashedPassword := if e = [] then c0.hashedPassword else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authUserAddReqFold]
    · simp only [hd, ite_false, authUserAddReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserAddReqApplyK, he, ite_true]
  rw [e1, e2, e3 _ rfl, e4]
  simp only [authUserAddReqEmpty, ite_nil_self, Option.map_some, List.nil_append]

theorem authUserAddReqStep_drop {c c' : AuthUserAddReqC} {num wt : Nat} {bs r : List w8}
    (h : authUserAddReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserAddReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserAddReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUserAddReq (num wt : Nat) :
    Wire.known authUserAddReqSchema num wt = true ↔ (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2 := by
  simp only [Wire.known, authUserAddReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserAddReqStep_len (c : AuthUserAddReqC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4)
    (bs : List w8) :
    authUserAddReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserAddReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserAddReqStep
  have : Wire.known authUserAddReqSchema num 2 = true := (known_authUserAddReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserAddReqStep_unknown (c : AuthUserAddReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2)) :
    authUserAddReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserAddReqStep
  have : Wire.known authUserAddReqSchema num wt = false := by
    cases hk : Wire.known authUserAddReqSchema num wt
    · rfl
    · exact absurd ((known_authUserAddReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserAddReqStep_size {c c1 : AuthUserAddReqC} {num wt : Nat} {r r1 : List w8}
    (h : authUserAddReqStep c num wt r = some (c1, r1)) :
    authUserAddReqSize c1 + r1.length ≤ authUserAddReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [authUserAddReqStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      have hb := lenSize_le (r0.take m)
      rw [hbl] at hb
      rcases hn with rfl | rfl | rfl | rfl
      · simp only [authUserAddReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [authUserAddReqSize, List.length_drop]
          omega
        · simp at h
      · simp only [authUserAddReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [authUserAddReqSize, List.length_drop]
          omega
        · simp at h
      · simp only [authUserAddReqApplyK] at h
        cases hd : userAddOptsDecodeInto (c.options.getD userAddOptsEmpty) (r0.take m) with
        | none => simp [hd] at h
        | some o' =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := userAddOptsDecodeInto_size' hd
          rw [hbl] at h1
          have hE : userAddOptsSize userAddOptsEmpty = 0 := by
            simp [userAddOptsSize, userAddOptsEmpty]
          have h1' : userAddOptsSize o' ≤ (c.options.map userAddOptsSize).getD 0 + m := by
            cases hh : c.options with
            | none =>
              rw [hh] at h1; simp only [Option.getD_none, hE] at h1
              simp only [Option.map_none, Option.getD_none]; omega
            | some h0 =>
              rw [hh] at h1; simp only [Option.getD_some] at h1
              simp only [Option.map_some, Option.getD_some]; omega
          have h2 := optLenSize_le _ _ m h1'
          simp only [authUserAddReqSize, Option.map_some, List.length_drop]
          omega
      · simp only [authUserAddReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [authUserAddReqSize, List.length_drop]
          omega
        · simp at h
  · rw [authUserAddReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserAddReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserAddReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserAddReqC), bs.length ≤ n →
    authUserAddReqDecodeInto c bs = some c' → authUserAddReqSize c' ≤ authUserAddReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserAddReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserAddReqDecodeInto_nil] at h
      cases h; simp
    rw [authUserAddReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserAddReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserAddReqStep_size hst
        have hsuf := (authUserAddReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserAddRequest` is no bigger than its bytes.** -/
theorem authUserAddReqDecodeC_size {bs : List w8} {c : AuthUserAddReqC} (h : authUserAddReqDecodeC bs = some c) :
    authUserAddReqSize c ≤ bs.length := by
  have := authUserAddReqDecodeInto_size bs.length bs authUserAddReqEmpty c (Nat.le_refl _) h
  simpa [authUserAddReqSize, authUserAddReqEmpty, optLenSize, EtcdPb.lenSize] using this

/-- The sub-message's unknown fields are valid, and the strings are UTF-8. -/
def authUserAddReqSubValid (c : AuthUserAddReqC) : Prop :=
  (∀ o, c.options = some o → ufWire userAddOptsSchema o.uf) ∧ authUserAddReqStrOk c

theorem authUserAddReqApplyK_valid {c c1 : AuthUserAddReqC} {p : Nat × Wire.FVal}
    (hc : authUserAddReqSubValid c) (h : authUserAddReqApplyK c p = some c1) : authUserAddReqSubValid c1 := by
  obtain ⟨hu1, hn, hw, he⟩ := hc
  unfold authUserAddReqApplyK at h
  split at h
  · split at h
    · cases h; exact ⟨hu1, by assumption, hw, he⟩
    · cases h
  · split at h
    · cases h; exact ⟨hu1, hn, by assumption, he⟩
    · cases h
  · simp at h
    obtain ⟨o', hd, rfl⟩ := h
    refine ⟨?_, hn, hw, he⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine userAddOptsDecodeInto_uf ?_ hd
    cases hh : c.options with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · split at h
    · cases h; exact ⟨hu1, hn, hw, by assumption⟩
    · cases h
  · cases h; exact ⟨hu1, hn, hw, he⟩

theorem authUserAddReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserAddReqC),
    authUserAddReqSubValid c → authUserAddReqFold (some c) ks = some c' → authUserAddReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserAddReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserAddReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserAddReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserAddReqFold_none ks
      simp only [authUserAddReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserAddReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
strings are UTF-8. -/
theorem authUserAddReqDecodeC_valid {bs : List w8} {c : AuthUserAddReqC} (h : authUserAddReqDecodeC bs = some c) :
    authUserAddReqUfValid c ∧ authUserAddReqStrOk c := by
  unfold authUserAddReqDecodeC authUserAddReqDecodeInto at h
  cases hd : Wire.decode authUserAddReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserAddReqFold (some authUserAddReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserAddReqFold_valid p.1 authUserAddReqEmpty c'
        (by simp [authUserAddReqSubValid, authUserAddReqStrOk, authUserAddReqEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [authUserAddReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
