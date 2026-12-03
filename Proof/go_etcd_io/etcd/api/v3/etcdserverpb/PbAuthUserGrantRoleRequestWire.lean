/-
**The wire format of an `etcdserverpb.AuthUserGrantRoleRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthRoleAddRequestWire.lean` with a second string): `user`, `role` (proto3 `string`s).

`api/etcdserverpb/rpc.proto` (proto3):
`string user = 1;  string role = 2;`

As `LeaseGrantResponse`'s string, each: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authUserGrantRoleReqApplyK`'s `none`). So a content
marshals iff both strings are valid UTF-8 (`authUserGrantRoleReqStrOk`, `pbcodec`'s `utf8Valid`), and the round trip
`authUserGrantRoleReqDecodeC_enc` takes it.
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

/-- **An `AuthUserGrantRoleRequest`'s wire content**: the strings' bytes and the unknown fields' bytes. -/
structure AuthUserGrantRoleReqC where
  user : List w8
  role : List w8
  uf : List w8

/-- Both strings are UTF-8 (what a content needs to marshal). -/
def authUserGrantRoleReqStrOk (c : AuthUserGrantRoleReqC) : Prop :=
  utf8Valid c.user = true ∧ utf8Valid c.role = true

/-- **protobuf's size of a `AuthUserGrantRoleRequest`.** -/
def authUserGrantRoleReqSize (c : AuthUserGrantRoleReqC) : Nat :=
  EtcdPb.lenSize c.user + EtcdPb.lenSize c.role + c.uf.length

def authUserGrantRoleReqRecs (c : AuthUserGrantRoleReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.user ++ lenF 2 c.role

/-- **The bytes protobuf-go writes for a `AuthUserGrantRoleRequest` holding `c`** (for a valid string). -/
def authUserGrantRoleReqEnc (c : AuthUserGrantRoleReqC) : List w8 := Wire.encode (authUserGrantRoleReqRecs c) c.uf

theorem authUserGrantRoleReqEnc_length (c : AuthUserGrantRoleReqC) : (authUserGrantRoleReqEnc c).length = authUserGrantRoleReqSize c := by
  unfold authUserGrantRoleReqEnc authUserGrantRoleReqRecs authUserGrantRoleReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide)]

/-- **`authUserGrantRoleReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserGrantRoleReqEnc_unfold (c : AuthUserGrantRoleReqC) :
    authUserGrantRoleReqEnc c =
      (if c.user = [] then [] else Wire.tag 1 2 ++ (varintEnc c.user.length ++ c.user)) ++
      (if c.role = [] then [] else Wire.tag 2 2 ++ (varintEnc c.role.length ++ c.role)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.user) =
      (if c.user = [] then [] else Wire.tag 1 2 ++ (varintEnc c.user.length ++ c.user)) := by
    unfold lenF
    by_cases hd : c.user = []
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
  unfold authUserGrantRoleReqEnc authUserGrantRoleReqRecs Wire.encode
  rw [Wire.encFields_append, h4, h5]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: a string overwritten if
valid UTF-8), or `none` where it is not UTF-8. -/
def authUserGrantRoleReqApplyK (c : AuthUserGrantRoleReqC) (p : Nat × Wire.FVal) : Option AuthUserGrantRoleReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with user := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with role := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserGrantRoleReqFold (oc : Option AuthUserGrantRoleReqC) (ks : List (Nat × Wire.FVal)) : Option AuthUserGrantRoleReqC :=
  ks.foldl (fun oc p => oc.bind (authUserGrantRoleReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthUserGrantRoleRequest` holding `c`** (merging), or `none` where it errs. -/
def authUserGrantRoleReqDecodeInto (c : AuthUserGrantRoleReqC) (bs : List w8) : Option AuthUserGrantRoleReqC :=
  (Wire.decode authUserGrantRoleReqSchema bs).bind fun p =>
    (authUserGrantRoleReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserGrantRoleReqEmpty : AuthUserGrantRoleReqC := ⟨[], [], []⟩

/-- **`proto.Unmarshal` into a `AuthUserGrantRoleRequest`.** -/
def authUserGrantRoleReqDecodeC (bs : List w8) : Option AuthUserGrantRoleReqC := authUserGrantRoleReqDecodeInto authUserGrantRoleReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserGrantRoleReqStep (c : AuthUserGrantRoleReqC) (num wt : Nat) (bs : List w8) : Option (AuthUserGrantRoleReqC × List w8) :=
  if Wire.known authUserGrantRoleReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserGrantRoleReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserGrantRoleReqFold_none (ks : List (Nat × Wire.FVal)) : authUserGrantRoleReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserGrantRoleReqFold] using ih

theorem authUserGrantRoleReqApplyK_uf {c c' : AuthUserGrantRoleReqC} {p : Nat × Wire.FVal}
    (h : authUserGrantRoleReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserGrantRoleReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authUserGrantRoleReqApplyK_setuf (c : AuthUserGrantRoleReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserGrantRoleReqApplyK { c with uf := u } p =
      (authUserGrantRoleReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserGrantRoleReqApplyK
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem authUserGrantRoleReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserGrantRoleReqC) (u : List w8),
    authUserGrantRoleReqFold (some { c with uf := u }) ks =
      (authUserGrantRoleReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserGrantRoleReqFold, List.foldl_cons, Option.bind_some]
    rw [authUserGrantRoleReqApplyK_setuf]
    cases h : authUserGrantRoleReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserGrantRoleReqApplyK · p)) none ks = none :=
        authUserGrantRoleReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserGrantRoleReqFold] at this
      exact this

theorem authUserGrantRoleReqDecodeInto_nil (c : AuthUserGrantRoleReqC) : authUserGrantRoleReqDecodeInto c [] = some c := by
  simp [authUserGrantRoleReqDecodeInto, Wire.decode_nil, authUserGrantRoleReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserGrantRoleReqDecodeInto_step (c : AuthUserGrantRoleReqC) (bs : List w8) (hne : bs ≠ []) :
    authUserGrantRoleReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserGrantRoleReqStep c num wt r with
          | none => none
          | some (c', r') => authUserGrantRoleReqDecodeInto c' r' := by
  unfold authUserGrantRoleReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserGrantRoleReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserGrantRoleReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserGrantRoleReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserGrantRoleReqFold, List.foldl_cons, ha]
            have := authUserGrantRoleReqFold_none p.1
            simp only [authUserGrantRoleReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserGrantRoleReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserGrantRoleReqFold, List.foldl_cons, ha]
            have hu := authUserGrantRoleReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserGrantRoleReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserGrantRoleReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserGrantRoleReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserGrantRoleReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserGrantRoleReqUfValid (c : AuthUserGrantRoleReqC) : Prop :=
  ufWire authUserGrantRoleReqSchema c.uf

theorem authUserGrantRoleReqRecs_ok (c : AuthUserGrantRoleReqC) (hs : authUserGrantRoleReqSize c < 2 ^ 63) :
    ∀ p ∈ authUserGrantRoleReqRecs c, Wire.RecOk authUserGrantRoleReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, u⟩
  simp only [authUserGrantRoleReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authUserGrantRoleReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserGrantRoleReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [authUserGrantRoleReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserGrantRoleReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authUserGrantRoleReqFold_append (oc : Option AuthUserGrantRoleReqC) (a b : List (Nat × Wire.FVal)) :
    authUserGrantRoleReqFold oc (a ++ b) = authUserGrantRoleReqFold (authUserGrantRoleReqFold oc a) b := by
  simp [authUserGrantRoleReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthUserGrantRoleRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem authUserGrantRoleReqDecodeC_enc (c : AuthUserGrantRoleReqC) (hu : authUserGrantRoleReqUfValid c)
    (he : authUserGrantRoleReqStrOk c) (hs : authUserGrantRoleReqSize c < 2 ^ 63) :
    authUserGrantRoleReqDecodeC (authUserGrantRoleReqEnc c) = some c := by
  have hu0 := hu
  rw [authUserGrantRoleReqDecodeC, authUserGrantRoleReqDecodeInto, authUserGrantRoleReqEnc,
    Wire.decode_encode (authUserGrantRoleReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, u⟩
  obtain ⟨he, hw⟩ := he
  simp only at he hw
  simp only [Option.bind_some, authUserGrantRoleReqRecs, authUserGrantRoleReqFold_append]
  have e4 : ∀ c0 : AuthUserGrantRoleReqC, authUserGrantRoleReqFold (some c0) (lenF 1 e) =
      some { c0 with user := if e = [] then c0.user else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authUserGrantRoleReqFold]
    · simp only [hd, ite_false, authUserGrantRoleReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserGrantRoleReqApplyK, he, ite_true]
  have e5 : ∀ c0 : AuthUserGrantRoleReqC, authUserGrantRoleReqFold (some c0) (lenF 2 w) =
      some { c0 with role := if w = [] then c0.role else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authUserGrantRoleReqFold]
    · simp only [hd, ite_false, authUserGrantRoleReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserGrantRoleReqApplyK, hw, ite_true]
  rw [e4, e5]
  by_cases hd : e = [] <;> by_cases hd2 : w = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authUserGrantRoleReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;> (try rw [if_neg hd2]) <;>
    (try subst hd) <;> (try subst hd2) <;> rfl

theorem authUserGrantRoleReqStep_drop {c c' : AuthUserGrantRoleReqC} {num wt : Nat} {bs r : List w8}
    (h : authUserGrantRoleReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserGrantRoleReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserGrantRoleReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUserGrantRoleReq (num wt : Nat) :
    Wire.known authUserGrantRoleReqSchema num wt = true ↔
      (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authUserGrantRoleReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserGrantRoleReqStep_len (c : AuthUserGrantRoleReqC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    authUserGrantRoleReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserGrantRoleReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserGrantRoleReqStep
  have : Wire.known authUserGrantRoleReqSchema num 2 = true := (known_authUserGrantRoleReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserGrantRoleReqStep_unknown (c : AuthUserGrantRoleReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authUserGrantRoleReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserGrantRoleReqStep
  have : Wire.known authUserGrantRoleReqSchema num wt = false := by
    cases hk : Wire.known authUserGrantRoleReqSchema num wt
    · rfl
    · exact absurd ((known_authUserGrantRoleReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserGrantRoleReqStep_size {c c1 : AuthUserGrantRoleReqC} {num wt : Nat} {r r1 : List w8}
    (h : authUserGrantRoleReqStep c num wt r = some (c1, r1)) :
    authUserGrantRoleReqSize c1 + r1.length ≤ authUserGrantRoleReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authUserGrantRoleReqStep_len c num hn] at h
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
          simp only [authUserGrantRoleReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authUserGrantRoleReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authUserGrantRoleReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserGrantRoleReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserGrantRoleReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserGrantRoleReqC), bs.length ≤ n →
    authUserGrantRoleReqDecodeInto c bs = some c' → authUserGrantRoleReqSize c' ≤ authUserGrantRoleReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserGrantRoleReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserGrantRoleReqDecodeInto_nil] at h
      cases h; simp
    rw [authUserGrantRoleReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserGrantRoleReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserGrantRoleReqStep_size hst
        have hsuf := (authUserGrantRoleReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserGrantRoleRequest` is no bigger than its bytes.** -/
theorem authUserGrantRoleReqDecodeC_size {bs : List w8} {c : AuthUserGrantRoleReqC} (h : authUserGrantRoleReqDecodeC bs = some c) :
    authUserGrantRoleReqSize c ≤ bs.length := by
  have := authUserGrantRoleReqDecodeInto_size bs.length bs authUserGrantRoleReqEmpty c (Nat.le_refl _) h
  simpa [authUserGrantRoleReqSize, authUserGrantRoleReqEmpty, EtcdPb.lenSize] using this

/-- The strings are UTF-8. -/
def authUserGrantRoleReqSubValid (c : AuthUserGrantRoleReqC) : Prop := authUserGrantRoleReqStrOk c

theorem authUserGrantRoleReqApplyK_valid {c c1 : AuthUserGrantRoleReqC} {p : Nat × Wire.FVal}
    (hc : authUserGrantRoleReqSubValid c) (h : authUserGrantRoleReqApplyK c p = some c1) : authUserGrantRoleReqSubValid c1 := by
  unfold authUserGrantRoleReqApplyK at h
  unfold authUserGrantRoleReqSubValid authUserGrantRoleReqStrOk at hc ⊢
  split at h
  · split at h
    · cases h; exact ⟨by assumption, hc.2⟩
    · cases h
  · split at h
    · cases h; exact ⟨hc.1, by assumption⟩
    · cases h
  · cases h; exact hc

theorem authUserGrantRoleReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserGrantRoleReqC),
    authUserGrantRoleReqSubValid c → authUserGrantRoleReqFold (some c) ks = some c' → authUserGrantRoleReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserGrantRoleReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserGrantRoleReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserGrantRoleReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserGrantRoleReqFold_none ks
      simp only [authUserGrantRoleReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserGrantRoleReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authUserGrantRoleReqDecodeC_valid {bs : List w8} {c : AuthUserGrantRoleReqC} (h : authUserGrantRoleReqDecodeC bs = some c) :
    authUserGrantRoleReqUfValid c ∧ authUserGrantRoleReqStrOk c := by
  unfold authUserGrantRoleReqDecodeC authUserGrantRoleReqDecodeInto at h
  cases hd : Wire.decode authUserGrantRoleReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserGrantRoleReqFold (some authUserGrantRoleReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserGrantRoleReqFold_valid p.1 authUserGrantRoleReqEmpty c'
        (by simp [authUserGrantRoleReqSubValid, authUserGrantRoleReqStrOk, authUserGrantRoleReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authUserGrantRoleReqEmpty, authUserGrantRoleReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-empty string of
`src` overwrites `c`'s, `src`'s unknown fields appended. -/
def authUserGrantRoleReqMergeC (c src : AuthUserGrantRoleReqC) : AuthUserGrantRoleReqC :=
  ⟨if src.user = [] then c.user else src.user, if src.role = [] then c.role else src.role,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthUserGrantRoleRequest{}`) holds exactly `src`. -/
theorem authUserGrantRoleReqMergeC_empty (src : AuthUserGrantRoleReqC) : authUserGrantRoleReqMergeC authUserGrantRoleReqEmpty src = src := by
  rcases src with ⟨e, w, u⟩
  by_cases he : e = [] <;> by_cases hw : w = [] <;> simp [authUserGrantRoleReqMergeC, authUserGrantRoleReqEmpty, he, hw]

end EtcdPb
end EtcdGrove
end Perennial
