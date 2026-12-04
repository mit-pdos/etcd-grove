/-
**The wire format of an `etcdserverpb.AuthRoleDeleteRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthenticateResponseWire.lean` without its `Header`): `role` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`string role = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authRoleDeleteReqApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `authRoleDeleteReqDecodeC_enc`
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

/-- **An `AuthRoleDeleteRequest`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure AuthRoleDeleteReqC where
  role : List w8
  uf : List w8

/-- **protobuf's size of a `AuthRoleDeleteRequest`.** -/
def authRoleDeleteReqSize (c : AuthRoleDeleteReqC) : Nat :=
  EtcdPb.lenSize c.role + c.uf.length

def authRoleDeleteReqRecs (c : AuthRoleDeleteReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.role

/-- **The bytes protobuf-go writes for a `AuthRoleDeleteRequest` holding `c`** (for a valid string). -/
def authRoleDeleteReqEnc (c : AuthRoleDeleteReqC) : List w8 := Wire.encode (authRoleDeleteReqRecs c) c.uf

theorem authRoleDeleteReqEnc_length (c : AuthRoleDeleteReqC) : (authRoleDeleteReqEnc c).length = authRoleDeleteReqSize c := by
  unfold authRoleDeleteReqEnc authRoleDeleteReqRecs authRoleDeleteReqSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`authRoleDeleteReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleDeleteReqEnc_unfold (c : AuthRoleDeleteReqC) :
    authRoleDeleteReqEnc c =
      (if c.role = [] then [] else Wire.tag 1 2 ++ (varintEnc c.role.length ++ c.role)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.role) =
      (if c.role = [] then [] else Wire.tag 1 2 ++ (varintEnc c.role.length ++ c.role)) := by
    unfold lenF
    by_cases hd : c.role = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authRoleDeleteReqEnc authRoleDeleteReqRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def authRoleDeleteReqApplyK (c : AuthRoleDeleteReqC) (p : Nat × Wire.FVal) : Option AuthRoleDeleteReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with role := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleDeleteReqFold (oc : Option AuthRoleDeleteReqC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleDeleteReqC :=
  ks.foldl (fun oc p => oc.bind (authRoleDeleteReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthRoleDeleteRequest` holding `c`** (merging), or `none` where it errs. -/
def authRoleDeleteReqDecodeInto (c : AuthRoleDeleteReqC) (bs : List w8) : Option AuthRoleDeleteReqC :=
  (Wire.decode authRoleDeleteReqSchema bs).bind fun p =>
    (authRoleDeleteReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleDeleteReqEmpty : AuthRoleDeleteReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `AuthRoleDeleteRequest`.** -/
def authRoleDeleteReqDecodeC (bs : List w8) : Option AuthRoleDeleteReqC := authRoleDeleteReqDecodeInto authRoleDeleteReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleDeleteReqStep (c : AuthRoleDeleteReqC) (num wt : Nat) (bs : List w8) : Option (AuthRoleDeleteReqC × List w8) :=
  if Wire.known authRoleDeleteReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleDeleteReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleDeleteReqFold_none (ks : List (Nat × Wire.FVal)) : authRoleDeleteReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleDeleteReqFold] using ih

theorem authRoleDeleteReqApplyK_uf {c c' : AuthRoleDeleteReqC} {p : Nat × Wire.FVal}
    (h : authRoleDeleteReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authRoleDeleteReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authRoleDeleteReqApplyK_setuf (c : AuthRoleDeleteReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleDeleteReqApplyK { c with uf := u } p =
      (authRoleDeleteReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleDeleteReqApplyK
  split
  · split <;> rfl
  · rfl

theorem authRoleDeleteReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleDeleteReqC) (u : List w8),
    authRoleDeleteReqFold (some { c with uf := u }) ks =
      (authRoleDeleteReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleDeleteReqFold, List.foldl_cons, Option.bind_some]
    rw [authRoleDeleteReqApplyK_setuf]
    cases h : authRoleDeleteReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleDeleteReqApplyK · p)) none ks = none :=
        authRoleDeleteReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleDeleteReqFold] at this
      exact this

theorem authRoleDeleteReqDecodeInto_nil (c : AuthRoleDeleteReqC) : authRoleDeleteReqDecodeInto c [] = some c := by
  simp [authRoleDeleteReqDecodeInto, Wire.decode_nil, authRoleDeleteReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleDeleteReqDecodeInto_step (c : AuthRoleDeleteReqC) (bs : List w8) (hne : bs ≠ []) :
    authRoleDeleteReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleDeleteReqStep c num wt r with
          | none => none
          | some (c', r') => authRoleDeleteReqDecodeInto c' r' := by
  unfold authRoleDeleteReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleDeleteReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleDeleteReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleDeleteReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleDeleteReqFold, List.foldl_cons, ha]
            have := authRoleDeleteReqFold_none p.1
            simp only [authRoleDeleteReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleDeleteReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleDeleteReqFold, List.foldl_cons, ha]
            have hu := authRoleDeleteReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleDeleteReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleDeleteReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleDeleteReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleDeleteReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleDeleteReqUfValid (c : AuthRoleDeleteReqC) : Prop :=
  ufWire authRoleDeleteReqSchema c.uf

theorem authRoleDeleteReqRecs_ok (c : AuthRoleDeleteReqC) (hs : authRoleDeleteReqSize c < 2 ^ 63) :
    ∀ p ∈ authRoleDeleteReqRecs c, Wire.RecOk authRoleDeleteReqSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [authRoleDeleteReqRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authRoleDeleteReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authRoleDeleteReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authRoleDeleteReqFold_append (oc : Option AuthRoleDeleteReqC) (a b : List (Nat × Wire.FVal)) :
    authRoleDeleteReqFold oc (a ++ b) = authRoleDeleteReqFold (authRoleDeleteReqFold oc a) b := by
  simp [authRoleDeleteReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthRoleDeleteRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem authRoleDeleteReqDecodeC_enc (c : AuthRoleDeleteReqC) (hu : authRoleDeleteReqUfValid c)
    (he : utf8Valid c.role = true) (hs : authRoleDeleteReqSize c < 2 ^ 63) :
    authRoleDeleteReqDecodeC (authRoleDeleteReqEnc c) = some c := by
  have hu0 := hu
  rw [authRoleDeleteReqDecodeC, authRoleDeleteReqDecodeInto, authRoleDeleteReqEnc,
    Wire.decode_encode (authRoleDeleteReqRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, authRoleDeleteReqRecs]
  have e4 : ∀ c0 : AuthRoleDeleteReqC, authRoleDeleteReqFold (some c0) (lenF 1 e) =
      some { c0 with role := if e = [] then c0.role else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authRoleDeleteReqFold]
    · simp only [hd, ite_false, authRoleDeleteReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleDeleteReqApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authRoleDeleteReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem authRoleDeleteReqStep_drop {c c' : AuthRoleDeleteReqC} {num wt : Nat} {bs r : List w8}
    (h : authRoleDeleteReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleDeleteReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleDeleteReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleDeleteReq (num wt : Nat) :
    Wire.known authRoleDeleteReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, authRoleDeleteReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleDeleteReqStep_len (c : AuthRoleDeleteReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authRoleDeleteReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleDeleteReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleDeleteReqStep
  have : Wire.known authRoleDeleteReqSchema num 2 = true := (known_authRoleDeleteReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleDeleteReqStep_unknown (c : AuthRoleDeleteReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    authRoleDeleteReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleDeleteReqStep
  have : Wire.known authRoleDeleteReqSchema num wt = false := by
    cases hk : Wire.known authRoleDeleteReqSchema num wt
    · rfl
    · exact absurd ((known_authRoleDeleteReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authRoleDeleteReqStep_size {c c1 : AuthRoleDeleteReqC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleDeleteReqStep c num wt r = some (c1, r1)) :
    authRoleDeleteReqSize c1 + r1.length ≤ authRoleDeleteReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authRoleDeleteReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [authRoleDeleteReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authRoleDeleteReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authRoleDeleteReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleDeleteReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleDeleteReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleDeleteReqC), bs.length ≤ n →
    authRoleDeleteReqDecodeInto c bs = some c' → authRoleDeleteReqSize c' ≤ authRoleDeleteReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleDeleteReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleDeleteReqDecodeInto_nil] at h
      cases h; simp
    rw [authRoleDeleteReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleDeleteReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleDeleteReqStep_size hst
        have hsuf := (authRoleDeleteReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleDeleteRequest` is no bigger than its bytes.** -/
theorem authRoleDeleteReqDecodeC_size {bs : List w8} {c : AuthRoleDeleteReqC} (h : authRoleDeleteReqDecodeC bs = some c) :
    authRoleDeleteReqSize c ≤ bs.length := by
  have := authRoleDeleteReqDecodeInto_size bs.length bs authRoleDeleteReqEmpty c (Nat.le_refl _) h
  simpa [authRoleDeleteReqSize, authRoleDeleteReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def authRoleDeleteReqSubValid (c : AuthRoleDeleteReqC) : Prop := utf8Valid c.role = true

theorem authRoleDeleteReqApplyK_valid {c c1 : AuthRoleDeleteReqC} {p : Nat × Wire.FVal}
    (hc : authRoleDeleteReqSubValid c) (h : authRoleDeleteReqApplyK c p = some c1) : authRoleDeleteReqSubValid c1 := by
  unfold authRoleDeleteReqApplyK at h
  split at h
  · split at h
    · cases h; unfold authRoleDeleteReqSubValid; assumption
    · cases h
  · cases h; exact hc

theorem authRoleDeleteReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleDeleteReqC),
    authRoleDeleteReqSubValid c → authRoleDeleteReqFold (some c) ks = some c' → authRoleDeleteReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleDeleteReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleDeleteReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleDeleteReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleDeleteReqFold_none ks
      simp only [authRoleDeleteReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleDeleteReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authRoleDeleteReqDecodeC_valid {bs : List w8} {c : AuthRoleDeleteReqC} (h : authRoleDeleteReqDecodeC bs = some c) :
    authRoleDeleteReqUfValid c ∧ utf8Valid c.role = true := by
  unfold authRoleDeleteReqDecodeC authRoleDeleteReqDecodeInto at h
  cases hd : Wire.decode authRoleDeleteReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleDeleteReqFold (some authRoleDeleteReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleDeleteReqFold_valid p.1 authRoleDeleteReqEmpty c'
        (by simp [authRoleDeleteReqSubValid, authRoleDeleteReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authRoleDeleteReqEmpty, authRoleDeleteReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def authRoleDeleteReqMergeC (c src : AuthRoleDeleteReqC) : AuthRoleDeleteReqC :=
  ⟨if src.role = [] then c.role else src.role, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthRoleDeleteRequest{}`) holds exactly `src`. -/
theorem authRoleDeleteReqMergeC_empty (src : AuthRoleDeleteReqC) : authRoleDeleteReqMergeC authRoleDeleteReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [authRoleDeleteReqMergeC, authRoleDeleteReqEmpty, he]

end EtcdPb
end EtcdGrove
end Perennial
