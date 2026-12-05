/-
**The wire format of an `etcdserverpb.AuthRoleGrantPermissionRequest`** (#37 S4.3 batch H, 2026-12-04; by the S4.1
recipe: `PbAuthUserAddRequestWire.lean` without its `password` and `hashedPassword`, its sub-message the
`authpb.Permission` at field 2): `name` (a proto3 `string`) and `perm` (an `authpb.Permission`, `PbPermissionWire.lean`).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;  authpb.Permission perm = 2;`

The string is written as a `bytes` field (iff non-empty, its length and bytes), checked valid UTF-8 on both
sides (the encoder appends it and then fails, the decoder fails: `authRoleGrantPermissionReqApplyK`'s `none`), so a
content marshals iff its string is valid UTF-8 (`authRoleGrantPermissionReqStrOk`). The sub-message is written iff
present (its length, its encoding); a record of it is decoded into the present one (allocated empty if nil),
merging. A `Permission`'s decoded size is at most twice its bytes (its enum), so the message's is too
(`authRoleGrantPermissionReqDecodeC_size`, as `WatchResponse`'s).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-! ### `Permission` as a sub-message (as `AuthUserAddRequest`'s `UserAddOptions`) -/

theorem grPermDecodeInto_uf {bs : List w8} {c c' : PermC} (hc : ufWire permSchema c.uf)
    (h : permDecodeInto c bs = some c') : ufWire permSchema c'.uf := by
  unfold permDecodeInto at h
  cases hd : Wire.decode permSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [permMerge]
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

theorem grPermDecodeInto_size' {c c' : PermC} {bs : List w8} (h : permDecodeInto c bs = some c') :
    permSize c' ≤ permSize c + 2 * bs.length :=
  permDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem grPermDecodeInto_enc (c : PermC) (hu : ufWire permSchema c.uf) (hs : permSize c < 2 ^ 63) :
    permDecodeInto permEmpty (permEnc c) = some c :=
  permDecodeC_enc c hu (by have := permSize_key_le c; omega) (by have := permSize_rangeEnd_le c; omega)

/-! ## The content and its encoding -/

/-- **An `AuthRoleGrantPermissionRequest`'s wire content**: the string's bytes, the sub-message's presence and content,
and the unknown fields' bytes. -/
structure AuthRoleGrantPermissionReqC where
  name : List w8
  perm : Option PermC
  uf : List w8

/-- The string is UTF-8 (what a content needs to marshal). -/
def authRoleGrantPermissionReqStrOk (c : AuthRoleGrantPermissionReqC) : Prop :=
  utf8Valid c.name = true

/-- **protobuf's size of an `AuthRoleGrantPermissionRequest`.** -/
def authRoleGrantPermissionReqSize (c : AuthRoleGrantPermissionReqC) : Nat :=
  EtcdPb.lenSize c.name + optLenSize (c.perm.map permSize) + c.uf.length

def authRoleGrantPermissionReqRecs (c : AuthRoleGrantPermissionReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ Wire.optF 2 (fun o => .len (permEnc o)) c.perm

/-- **The bytes protobuf-go writes for an `AuthRoleGrantPermissionRequest` holding `c`** (for a valid string). -/
def authRoleGrantPermissionReqEnc (c : AuthRoleGrantPermissionReqC) : List w8 := Wire.encode (authRoleGrantPermissionReqRecs c) c.uf

theorem authRoleGrantPermissionReq_optF_length (o : Option PermC) :
    (Wire.encFields (Wire.optF 2 (fun o => .len (permEnc o)) o)).length =
      optLenSize (o.map permSize) := by
  cases o <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, permEnc_length, varintSize] <;> omega

theorem authRoleGrantPermissionReqEnc_length (c : AuthRoleGrantPermissionReqC) : (authRoleGrantPermissionReqEnc c).length = authRoleGrantPermissionReqSize c := by
  unfold authRoleGrantPermissionReqEnc authRoleGrantPermissionReqRecs authRoleGrantPermissionReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), authRoleGrantPermissionReq_optF_length]

theorem authRoleGrantPermissionReq_encFields_lenF_ite (num : Nat) (e : List w8) :
    Wire.encFields (lenF num e) = (if e = [] then [] else Wire.tag num 2 ++ (varintEnc e.length ++ e)) := by
  unfold lenF
  by_cases hd : e = []
  · simp [hd, Wire.encFields]
  · rw [if_neg hd, if_neg hd]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **`authRoleGrantPermissionReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleGrantPermissionReqEnc_unfold (c : AuthRoleGrantPermissionReqC) :
    authRoleGrantPermissionReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (match c.perm with
        | none => [] | some o => Wire.tag 2 2 ++ (varintEnc (permSize o) ++ permEnc o)) ++ c.uf := by
  have h3 : Wire.encFields (Wire.optF 2 (fun o => .len (permEnc o)) c.perm) =
      (match c.perm with
        | none => [] | some o => Wire.tag 2 2 ++ (varintEnc (permSize o) ++ permEnc o)) := by
    cases c.perm <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, permEnc_length]
  unfold authRoleGrantPermissionReqEnc authRoleGrantPermissionReqRecs Wire.encode
  rw [Wire.encFields_append, authRoleGrantPermissionReq_encFields_lenF_ite, h3]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8; the sub-message's bytes decoded into it, allocated empty if nil), or `none` where the string is not
UTF-8 or the sub-message's bytes do not decode. -/
def authRoleGrantPermissionReqApplyK (c : AuthRoleGrantPermissionReqC) (p : Nat × Wire.FVal) : Option AuthRoleGrantPermissionReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) =>
    (permDecodeInto (c.perm.getD permEmpty) bs).map fun o => { c with perm := some o }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleGrantPermissionReqFold (oc : Option AuthRoleGrantPermissionReqC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleGrantPermissionReqC :=
  ks.foldl (fun oc p => oc.bind (authRoleGrantPermissionReqApplyK · p)) oc

/-- **`bs` decoded into an `AuthRoleGrantPermissionRequest` holding `c`** (merging), or `none` where it errs. -/
def authRoleGrantPermissionReqDecodeInto (c : AuthRoleGrantPermissionReqC) (bs : List w8) : Option AuthRoleGrantPermissionReqC :=
  (Wire.decode authRoleGrantPermissionReqSchema bs).bind fun p =>
    (authRoleGrantPermissionReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleGrantPermissionReqEmpty : AuthRoleGrantPermissionReqC := ⟨[], none, []⟩

/-- **`proto.Unmarshal` into an `AuthRoleGrantPermissionRequest`.** -/
def authRoleGrantPermissionReqDecodeC (bs : List w8) : Option AuthRoleGrantPermissionReqC := authRoleGrantPermissionReqDecodeInto authRoleGrantPermissionReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleGrantPermissionReqStep (c : AuthRoleGrantPermissionReqC) (num wt : Nat) (bs : List w8) : Option (AuthRoleGrantPermissionReqC × List w8) :=
  if Wire.known authRoleGrantPermissionReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleGrantPermissionReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleGrantPermissionReqFold_none (ks : List (Nat × Wire.FVal)) : authRoleGrantPermissionReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleGrantPermissionReqFold] using ih

theorem authRoleGrantPermissionReqApplyK_uf {c c' : AuthRoleGrantPermissionReqC} {p : Nat × Wire.FVal}
    (h : authRoleGrantPermissionReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authRoleGrantPermissionReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem authRoleGrantPermissionReqApplyK_setuf (c : AuthRoleGrantPermissionReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleGrantPermissionReqApplyK { c with uf := u } p =
      (authRoleGrantPermissionReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleGrantPermissionReqApplyK
  split
  · split <;> rfl
  · cases permDecodeInto _ _ <;> rfl
  · rfl

theorem authRoleGrantPermissionReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleGrantPermissionReqC) (u : List w8),
    authRoleGrantPermissionReqFold (some { c with uf := u }) ks =
      (authRoleGrantPermissionReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleGrantPermissionReqFold, List.foldl_cons, Option.bind_some]
    rw [authRoleGrantPermissionReqApplyK_setuf]
    cases h : authRoleGrantPermissionReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleGrantPermissionReqApplyK · p)) none ks = none :=
        authRoleGrantPermissionReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleGrantPermissionReqFold] at this
      exact this

theorem authRoleGrantPermissionReqDecodeInto_nil (c : AuthRoleGrantPermissionReqC) : authRoleGrantPermissionReqDecodeInto c [] = some c := by
  simp [authRoleGrantPermissionReqDecodeInto, Wire.decode_nil, authRoleGrantPermissionReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleGrantPermissionReqDecodeInto_step (c : AuthRoleGrantPermissionReqC) (bs : List w8) (hne : bs ≠ []) :
    authRoleGrantPermissionReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleGrantPermissionReqStep c num wt r with
          | none => none
          | some (c', r') => authRoleGrantPermissionReqDecodeInto c' r' := by
  unfold authRoleGrantPermissionReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleGrantPermissionReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleGrantPermissionReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleGrantPermissionReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleGrantPermissionReqFold, List.foldl_cons, ha]
            have := authRoleGrantPermissionReqFold_none p.1
            simp only [authRoleGrantPermissionReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleGrantPermissionReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleGrantPermissionReqFold, List.foldl_cons, ha]
            have hu := authRoleGrantPermissionReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleGrantPermissionReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleGrantPermissionReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleGrantPermissionReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleGrantPermissionReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleGrantPermissionReqUfValid (c : AuthRoleGrantPermissionReqC) : Prop :=
  ufWire authRoleGrantPermissionReqSchema c.uf ∧ (∀ o, c.perm = some o → ufWire permSchema o.uf)

theorem authRoleGrantPermissionReq_lenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29)
    (hk : Wire.known authRoleGrantPermissionReqSchema num 2) (e : List w8) (hb : e.length < 2 ^ 64) :
    ∀ p ∈ lenF num e, Wire.RecOk authRoleGrantPermissionReqSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, by simpa [Wire.FVal.wt] using hk, by simp [Wire.FVal.Fits]; omega⟩

theorem authRoleGrantPermissionReqRecs_ok (c : AuthRoleGrantPermissionReqC) (hs : authRoleGrantPermissionReqSize c < 2 ^ 63) :
    ∀ p ∈ authRoleGrantPermissionReqRecs c, Wire.RecOk authRoleGrantPermissionReqSchema p := by
  intro p hp
  rcases c with ⟨n, o, u⟩
  have hn := length_le_lenSize n
  simp only [authRoleGrantPermissionReqSize] at hs
  simp only [authRoleGrantPermissionReqRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · exact authRoleGrantPermissionReq_lenF_ok 1 (by decide) (by decide) (by decide) n (by omega) p hp
  · cases o with
    | none => simp at hp
    | some o =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, authRoleGrantPermissionReqSchema, Wire.FVal.wt], ?_⟩
      show (permEnc o).length < 2 ^ 64
      rw [permEnc_length]
      simp only [Option.map_some, optLenSize] at hs
      omega

theorem authRoleGrantPermissionReqFold_append (oc : Option AuthRoleGrantPermissionReqC) (a b : List (Nat × Wire.FVal)) :
    authRoleGrantPermissionReqFold oc (a ++ b) = authRoleGrantPermissionReqFold (authRoleGrantPermissionReqFold oc a) b := by
  simp [authRoleGrantPermissionReqFold, List.foldl_append]

theorem authRoleGrantPermissionReq_ite_nil_self (e : List w8) : (if e = [] then ([] : List w8) else e) = e := by
  split <;> simp_all

/-- **`proto.Unmarshal` decodes an `AuthRoleGrantPermissionRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem authRoleGrantPermissionReqDecodeC_enc (c : AuthRoleGrantPermissionReqC) (hu : authRoleGrantPermissionReqUfValid c)
    (hm : authRoleGrantPermissionReqStrOk c) (hs : authRoleGrantPermissionReqSize c < 2 ^ 63) :
    authRoleGrantPermissionReqDecodeC (authRoleGrantPermissionReqEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  have hn := hm
  rw [authRoleGrantPermissionReqDecodeC, authRoleGrantPermissionReqDecodeInto, authRoleGrantPermissionReqEnc,
    Wire.decode_encode (authRoleGrantPermissionReqRecs_ok c hs) hu0]
  have hos : ∀ o, c.perm = some o → permSize o < 2 ^ 63 := by
    intro o ho
    simp only [authRoleGrantPermissionReqSize, ho, Option.map_some, optLenSize] at hs
    omega
  rcases c with ⟨n, o, u⟩
  simp only [authRoleGrantPermissionReqStrOk] at hn
  simp only at hu1 hos
  simp only [Option.bind_some, authRoleGrantPermissionReqRecs, authRoleGrantPermissionReqFold_append]
  have e1 : ∀ c0 : AuthRoleGrantPermissionReqC, authRoleGrantPermissionReqFold (some c0) (lenF 1 n) =
      some { c0 with name := if n = [] then c0.name else n } := by
    intro c0
    unfold lenF
    by_cases hd : n = []
    · subst hd; simp [authRoleGrantPermissionReqFold]
    · simp only [hd, ite_false, authRoleGrantPermissionReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleGrantPermissionReqApplyK, hn, ite_true]
  have e3 : ∀ c0 : AuthRoleGrantPermissionReqC, c0.perm = none →
      authRoleGrantPermissionReqFold (some c0) (Wire.optF 2 (fun o => .len (permEnc o)) o) =
      some { c0 with perm := o } := by
    intro c0 h0
    cases o with
    | none => cases c0; simp_all [authRoleGrantPermissionReqFold, Wire.optF]
    | some o =>
      have := grPermDecodeInto_enc o (hu1 o rfl) (hos o rfl)
      simp [authRoleGrantPermissionReqFold, authRoleGrantPermissionReqApplyK, h0, this, Wire.optF]
  rw [e1, e3 _ rfl]
  simp only [authRoleGrantPermissionReqEmpty, authRoleGrantPermissionReq_ite_nil_self, Option.map_some, List.nil_append]

theorem authRoleGrantPermissionReqStep_drop {c c' : AuthRoleGrantPermissionReqC} {num wt : Nat} {bs r : List w8}
    (h : authRoleGrantPermissionReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleGrantPermissionReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleGrantPermissionReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleGrantPermissionReq (num wt : Nat) :
    Wire.known authRoleGrantPermissionReqSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authRoleGrantPermissionReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleGrantPermissionReqStep_len (c : AuthRoleGrantPermissionReqC) (num : Nat) (hn : num = 1 ∨ num = 2)
    (bs : List w8) :
    authRoleGrantPermissionReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleGrantPermissionReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleGrantPermissionReqStep
  have : Wire.known authRoleGrantPermissionReqSchema num 2 = true := (known_authRoleGrantPermissionReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleGrantPermissionReqStep_unknown (c : AuthRoleGrantPermissionReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authRoleGrantPermissionReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleGrantPermissionReqStep
  have : Wire.known authRoleGrantPermissionReqSchema num wt = false := by
    cases hk : Wire.known authRoleGrantPermissionReqSchema num wt
    · rfl
    · exact absurd ((known_authRoleGrantPermissionReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authRoleGrantPermissionReqStep_size {c c1 : AuthRoleGrantPermissionReqC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleGrantPermissionReqStep c num wt r = some (c1, r1)) :
    authRoleGrantPermissionReqSize c1 + 2 * r1.length ≤ authRoleGrantPermissionReqSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [authRoleGrantPermissionReqStep_len c num hn] at h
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
      rcases hn with rfl | rfl
      · simp only [authRoleGrantPermissionReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [authRoleGrantPermissionReqSize, List.length_drop]
          omega
        · simp at h
      · simp only [authRoleGrantPermissionReqApplyK] at h
        cases hd : permDecodeInto (c.perm.getD permEmpty) (r0.take m) with
        | none => simp [hd] at h
        | some o' =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := grPermDecodeInto_size' hd
          rw [hbl] at h1
          have hE : permSize permEmpty = 0 := permSize_empty
          have h1' : permSize o' ≤ (c.perm.map permSize).getD 0 + 2 * m := by
            cases hh : c.perm with
            | none =>
              rw [hh] at h1; simp only [Option.getD_none, hE] at h1
              simp only [Option.map_none, Option.getD_none]; omega
            | some h0 =>
              rw [hh] at h1; simp only [Option.getD_some] at h1
              simp only [Option.map_some, Option.getD_some]; omega
          have h2 := optLenSize_le _ _ (2 * m) h1'
          have h3 := varintSize_two m
          have h4 := varintSize_pos1 m
          simp only [authRoleGrantPermissionReqSize, Option.map_some, List.length_drop]
          omega
  · rw [authRoleGrantPermissionReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleGrantPermissionReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleGrantPermissionReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleGrantPermissionReqC), bs.length ≤ n →
    authRoleGrantPermissionReqDecodeInto c bs = some c' → authRoleGrantPermissionReqSize c' ≤ authRoleGrantPermissionReqSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleGrantPermissionReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleGrantPermissionReqDecodeInto_nil] at h
      cases h; simp
    rw [authRoleGrantPermissionReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleGrantPermissionReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleGrantPermissionReqStep_size hst
        have hsuf := (authRoleGrantPermissionReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleGrantPermissionRequest` is no bigger than twice its bytes** (the `Permission`'s enum). -/
theorem authRoleGrantPermissionReqDecodeC_size {bs : List w8} {c : AuthRoleGrantPermissionReqC} (h : authRoleGrantPermissionReqDecodeC bs = some c) :
    authRoleGrantPermissionReqSize c ≤ 2 * bs.length := by
  have := authRoleGrantPermissionReqDecodeInto_size bs.length bs authRoleGrantPermissionReqEmpty c (Nat.le_refl _) h
  simpa [authRoleGrantPermissionReqSize, authRoleGrantPermissionReqEmpty, optLenSize, EtcdPb.lenSize] using this

/-- The sub-message's unknown fields are valid, and the string is UTF-8. -/
def authRoleGrantPermissionReqSubValid (c : AuthRoleGrantPermissionReqC) : Prop :=
  (∀ o, c.perm = some o → ufWire permSchema o.uf) ∧ authRoleGrantPermissionReqStrOk c

theorem authRoleGrantPermissionReqApplyK_valid {c c1 : AuthRoleGrantPermissionReqC} {p : Nat × Wire.FVal}
    (hc : authRoleGrantPermissionReqSubValid c) (h : authRoleGrantPermissionReqApplyK c p = some c1) : authRoleGrantPermissionReqSubValid c1 := by
  obtain ⟨hu1, hn⟩ := hc
  unfold authRoleGrantPermissionReqApplyK at h
  split at h
  · split at h
    · cases h; exact ⟨hu1, by assumption⟩
    · cases h
  · simp at h
    obtain ⟨o', hd, rfl⟩ := h
    refine ⟨?_, hn⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine grPermDecodeInto_uf ?_ hd
    cases hh : c.perm with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · cases h; exact ⟨hu1, hn⟩

theorem authRoleGrantPermissionReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleGrantPermissionReqC),
    authRoleGrantPermissionReqSubValid c → authRoleGrantPermissionReqFold (some c) ks = some c' → authRoleGrantPermissionReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleGrantPermissionReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleGrantPermissionReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleGrantPermissionReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleGrantPermissionReqFold_none ks
      simp only [authRoleGrantPermissionReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleGrantPermissionReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authRoleGrantPermissionReqDecodeC_valid {bs : List w8} {c : AuthRoleGrantPermissionReqC} (h : authRoleGrantPermissionReqDecodeC bs = some c) :
    authRoleGrantPermissionReqUfValid c ∧ authRoleGrantPermissionReqStrOk c := by
  unfold authRoleGrantPermissionReqDecodeC authRoleGrantPermissionReqDecodeInto at h
  cases hd : Wire.decode authRoleGrantPermissionReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleGrantPermissionReqFold (some authRoleGrantPermissionReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleGrantPermissionReqFold_valid p.1 authRoleGrantPermissionReqEmpty c'
        (by simp [authRoleGrantPermissionReqSubValid, authRoleGrantPermissionReqStrOk, authRoleGrantPermissionReqEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [authRoleGrantPermissionReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
