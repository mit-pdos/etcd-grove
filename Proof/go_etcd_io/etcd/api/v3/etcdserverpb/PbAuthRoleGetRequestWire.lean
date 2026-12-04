/-
**The wire format of an `etcdserverpb.AuthRoleGetRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthenticateResponseWire.lean` without its `Header`): `role` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`string role = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authRoleGetReqApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `authRoleGetReqDecodeC_enc`
takes it.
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

/-- **An `AuthRoleGetRequest`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure AuthRoleGetReqC where
  role : List w8
  uf : List w8

/-- **protobuf's size of a `AuthRoleGetRequest`.** -/
def authRoleGetReqSize (c : AuthRoleGetReqC) : Nat :=
  EtcdPb.lenSize c.role + c.uf.length

def authRoleGetReqRecs (c : AuthRoleGetReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.role

/-- **The bytes protobuf-go writes for a `AuthRoleGetRequest` holding `c`** (for a valid string). -/
def authRoleGetReqEnc (c : AuthRoleGetReqC) : List w8 := Wire.encode (authRoleGetReqRecs c) c.uf

theorem authRoleGetReqEnc_length (c : AuthRoleGetReqC) : (authRoleGetReqEnc c).length = authRoleGetReqSize c := by
  unfold authRoleGetReqEnc authRoleGetReqRecs authRoleGetReqSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`authRoleGetReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleGetReqEnc_unfold (c : AuthRoleGetReqC) :
    authRoleGetReqEnc c =
      (if c.role = [] then [] else Wire.tag 1 2 ++ (varintEnc c.role.length ++ c.role)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.role) =
      (if c.role = [] then [] else Wire.tag 1 2 ++ (varintEnc c.role.length ++ c.role)) := by
    unfold lenF
    by_cases hd : c.role = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authRoleGetReqEnc authRoleGetReqRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def authRoleGetReqApplyK (c : AuthRoleGetReqC) (p : Nat × Wire.FVal) : Option AuthRoleGetReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with role := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleGetReqFold (oc : Option AuthRoleGetReqC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleGetReqC :=
  ks.foldl (fun oc p => oc.bind (authRoleGetReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthRoleGetRequest` holding `c`** (merging), or `none` where it errs. -/
def authRoleGetReqDecodeInto (c : AuthRoleGetReqC) (bs : List w8) : Option AuthRoleGetReqC :=
  (Wire.decode authRoleGetReqSchema bs).bind fun p =>
    (authRoleGetReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleGetReqEmpty : AuthRoleGetReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `AuthRoleGetRequest`.** -/
def authRoleGetReqDecodeC (bs : List w8) : Option AuthRoleGetReqC := authRoleGetReqDecodeInto authRoleGetReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleGetReqStep (c : AuthRoleGetReqC) (num wt : Nat) (bs : List w8) : Option (AuthRoleGetReqC × List w8) :=
  if Wire.known authRoleGetReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleGetReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleGetReqFold_none (ks : List (Nat × Wire.FVal)) : authRoleGetReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleGetReqFold] using ih

theorem authRoleGetReqApplyK_uf {c c' : AuthRoleGetReqC} {p : Nat × Wire.FVal}
    (h : authRoleGetReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authRoleGetReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authRoleGetReqApplyK_setuf (c : AuthRoleGetReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleGetReqApplyK { c with uf := u } p =
      (authRoleGetReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleGetReqApplyK
  split
  · split <;> rfl
  · rfl

theorem authRoleGetReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleGetReqC) (u : List w8),
    authRoleGetReqFold (some { c with uf := u }) ks =
      (authRoleGetReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleGetReqFold, List.foldl_cons, Option.bind_some]
    rw [authRoleGetReqApplyK_setuf]
    cases h : authRoleGetReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleGetReqApplyK · p)) none ks = none :=
        authRoleGetReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleGetReqFold] at this
      exact this

theorem authRoleGetReqDecodeInto_nil (c : AuthRoleGetReqC) : authRoleGetReqDecodeInto c [] = some c := by
  simp [authRoleGetReqDecodeInto, Wire.decode_nil, authRoleGetReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleGetReqDecodeInto_step (c : AuthRoleGetReqC) (bs : List w8) (hne : bs ≠ []) :
    authRoleGetReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleGetReqStep c num wt r with
          | none => none
          | some (c', r') => authRoleGetReqDecodeInto c' r' := by
  unfold authRoleGetReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleGetReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleGetReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleGetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleGetReqFold, List.foldl_cons, ha]
            have := authRoleGetReqFold_none p.1
            simp only [authRoleGetReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleGetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleGetReqFold, List.foldl_cons, ha]
            have hu := authRoleGetReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleGetReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleGetReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleGetReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleGetReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleGetReqUfValid (c : AuthRoleGetReqC) : Prop :=
  ufWire authRoleGetReqSchema c.uf

theorem authRoleGetReqRecs_ok (c : AuthRoleGetReqC) (hs : authRoleGetReqSize c < 2 ^ 63) :
    ∀ p ∈ authRoleGetReqRecs c, Wire.RecOk authRoleGetReqSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [authRoleGetReqRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authRoleGetReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authRoleGetReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authRoleGetReqFold_append (oc : Option AuthRoleGetReqC) (a b : List (Nat × Wire.FVal)) :
    authRoleGetReqFold oc (a ++ b) = authRoleGetReqFold (authRoleGetReqFold oc a) b := by
  simp [authRoleGetReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthRoleGetRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem authRoleGetReqDecodeC_enc (c : AuthRoleGetReqC) (hu : authRoleGetReqUfValid c)
    (he : utf8Valid c.role = true) (hs : authRoleGetReqSize c < 2 ^ 63) :
    authRoleGetReqDecodeC (authRoleGetReqEnc c) = some c := by
  have hu0 := hu
  rw [authRoleGetReqDecodeC, authRoleGetReqDecodeInto, authRoleGetReqEnc,
    Wire.decode_encode (authRoleGetReqRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, authRoleGetReqRecs]
  have e4 : ∀ c0 : AuthRoleGetReqC, authRoleGetReqFold (some c0) (lenF 1 e) =
      some { c0 with role := if e = [] then c0.role else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authRoleGetReqFold]
    · simp only [hd, ite_false, authRoleGetReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleGetReqApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authRoleGetReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem authRoleGetReqStep_drop {c c' : AuthRoleGetReqC} {num wt : Nat} {bs r : List w8}
    (h : authRoleGetReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleGetReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleGetReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleGetReq (num wt : Nat) :
    Wire.known authRoleGetReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, authRoleGetReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleGetReqStep_len (c : AuthRoleGetReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authRoleGetReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleGetReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleGetReqStep
  have : Wire.known authRoleGetReqSchema num 2 = true := (known_authRoleGetReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleGetReqStep_unknown (c : AuthRoleGetReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    authRoleGetReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleGetReqStep
  have : Wire.known authRoleGetReqSchema num wt = false := by
    cases hk : Wire.known authRoleGetReqSchema num wt
    · rfl
    · exact absurd ((known_authRoleGetReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authRoleGetReqStep_size {c c1 : AuthRoleGetReqC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleGetReqStep c num wt r = some (c1, r1)) :
    authRoleGetReqSize c1 + r1.length ≤ authRoleGetReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authRoleGetReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [authRoleGetReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authRoleGetReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authRoleGetReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleGetReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleGetReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleGetReqC), bs.length ≤ n →
    authRoleGetReqDecodeInto c bs = some c' → authRoleGetReqSize c' ≤ authRoleGetReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleGetReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleGetReqDecodeInto_nil] at h
      cases h; simp
    rw [authRoleGetReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleGetReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleGetReqStep_size hst
        have hsuf := (authRoleGetReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleGetRequest` is no bigger than its bytes.** -/
theorem authRoleGetReqDecodeC_size {bs : List w8} {c : AuthRoleGetReqC} (h : authRoleGetReqDecodeC bs = some c) :
    authRoleGetReqSize c ≤ bs.length := by
  have := authRoleGetReqDecodeInto_size bs.length bs authRoleGetReqEmpty c (Nat.le_refl _) h
  simpa [authRoleGetReqSize, authRoleGetReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def authRoleGetReqSubValid (c : AuthRoleGetReqC) : Prop := utf8Valid c.role = true

theorem authRoleGetReqApplyK_valid {c c1 : AuthRoleGetReqC} {p : Nat × Wire.FVal}
    (hc : authRoleGetReqSubValid c) (h : authRoleGetReqApplyK c p = some c1) : authRoleGetReqSubValid c1 := by
  unfold authRoleGetReqApplyK at h
  split at h
  · split at h
    · cases h; unfold authRoleGetReqSubValid; assumption
    · cases h
  · cases h; exact hc

theorem authRoleGetReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleGetReqC),
    authRoleGetReqSubValid c → authRoleGetReqFold (some c) ks = some c' → authRoleGetReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleGetReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleGetReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleGetReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleGetReqFold_none ks
      simp only [authRoleGetReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleGetReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authRoleGetReqDecodeC_valid {bs : List w8} {c : AuthRoleGetReqC} (h : authRoleGetReqDecodeC bs = some c) :
    authRoleGetReqUfValid c ∧ utf8Valid c.role = true := by
  unfold authRoleGetReqDecodeC authRoleGetReqDecodeInto at h
  cases hd : Wire.decode authRoleGetReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleGetReqFold (some authRoleGetReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleGetReqFold_valid p.1 authRoleGetReqEmpty c'
        (by simp [authRoleGetReqSubValid, authRoleGetReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authRoleGetReqEmpty, authRoleGetReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def authRoleGetReqMergeC (c src : AuthRoleGetReqC) : AuthRoleGetReqC :=
  ⟨if src.role = [] then c.role else src.role, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthRoleGetRequest{}`) holds exactly `src`. -/
theorem authRoleGetReqMergeC_empty (src : AuthRoleGetReqC) : authRoleGetReqMergeC authRoleGetReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [authRoleGetReqMergeC, authRoleGetReqEmpty, he]

end EtcdPb
end EtcdGrove
end Perennial
