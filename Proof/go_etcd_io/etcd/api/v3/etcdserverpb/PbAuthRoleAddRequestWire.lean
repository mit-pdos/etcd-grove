/-
**The wire format of an `etcdserverpb.AuthRoleAddRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthenticateResponseWire.lean` without its `Header`): `name` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authRoleAddReqApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `authRoleAddReqDecodeC_enc`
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

/-- **An `AuthRoleAddRequest`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure AuthRoleAddReqC where
  name : List w8
  uf : List w8

/-- **protobuf's size of a `AuthRoleAddRequest`.** -/
def authRoleAddReqSize (c : AuthRoleAddReqC) : Nat :=
  EtcdPb.lenSize c.name + c.uf.length

def authRoleAddReqRecs (c : AuthRoleAddReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name

/-- **The bytes protobuf-go writes for a `AuthRoleAddRequest` holding `c`** (for a valid string). -/
def authRoleAddReqEnc (c : AuthRoleAddReqC) : List w8 := Wire.encode (authRoleAddReqRecs c) c.uf

theorem authRoleAddReqEnc_length (c : AuthRoleAddReqC) : (authRoleAddReqEnc c).length = authRoleAddReqSize c := by
  unfold authRoleAddReqEnc authRoleAddReqRecs authRoleAddReqSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`authRoleAddReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authRoleAddReqEnc_unfold (c : AuthRoleAddReqC) :
    authRoleAddReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.name) =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) := by
    unfold lenF
    by_cases hd : c.name = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authRoleAddReqEnc authRoleAddReqRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def authRoleAddReqApplyK (c : AuthRoleAddReqC) (p : Nat × Wire.FVal) : Option AuthRoleAddReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authRoleAddReqFold (oc : Option AuthRoleAddReqC) (ks : List (Nat × Wire.FVal)) : Option AuthRoleAddReqC :=
  ks.foldl (fun oc p => oc.bind (authRoleAddReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthRoleAddRequest` holding `c`** (merging), or `none` where it errs. -/
def authRoleAddReqDecodeInto (c : AuthRoleAddReqC) (bs : List w8) : Option AuthRoleAddReqC :=
  (Wire.decode authRoleAddReqSchema bs).bind fun p =>
    (authRoleAddReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authRoleAddReqEmpty : AuthRoleAddReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `AuthRoleAddRequest`.** -/
def authRoleAddReqDecodeC (bs : List w8) : Option AuthRoleAddReqC := authRoleAddReqDecodeInto authRoleAddReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authRoleAddReqStep (c : AuthRoleAddReqC) (num wt : Nat) (bs : List w8) : Option (AuthRoleAddReqC × List w8) :=
  if Wire.known authRoleAddReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authRoleAddReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authRoleAddReqFold_none (ks : List (Nat × Wire.FVal)) : authRoleAddReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authRoleAddReqFold] using ih

theorem authRoleAddReqApplyK_uf {c c' : AuthRoleAddReqC} {p : Nat × Wire.FVal}
    (h : authRoleAddReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authRoleAddReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authRoleAddReqApplyK_setuf (c : AuthRoleAddReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authRoleAddReqApplyK { c with uf := u } p =
      (authRoleAddReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authRoleAddReqApplyK
  split
  · split <;> rfl
  · rfl

theorem authRoleAddReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthRoleAddReqC) (u : List w8),
    authRoleAddReqFold (some { c with uf := u }) ks =
      (authRoleAddReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authRoleAddReqFold, List.foldl_cons, Option.bind_some]
    rw [authRoleAddReqApplyK_setuf]
    cases h : authRoleAddReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authRoleAddReqApplyK · p)) none ks = none :=
        authRoleAddReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authRoleAddReqFold] at this
      exact this

theorem authRoleAddReqDecodeInto_nil (c : AuthRoleAddReqC) : authRoleAddReqDecodeInto c [] = some c := by
  simp [authRoleAddReqDecodeInto, Wire.decode_nil, authRoleAddReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authRoleAddReqDecodeInto_step (c : AuthRoleAddReqC) (bs : List w8) (hne : bs ≠ []) :
    authRoleAddReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authRoleAddReqStep c num wt r with
          | none => none
          | some (c', r') => authRoleAddReqDecodeInto c' r' := by
  unfold authRoleAddReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authRoleAddReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authRoleAddReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authRoleAddReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleAddReqFold, List.foldl_cons, ha]
            have := authRoleAddReqFold_none p.1
            simp only [authRoleAddReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authRoleAddReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authRoleAddReqFold, List.foldl_cons, ha]
            have hu := authRoleAddReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authRoleAddReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authRoleAddReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authRoleAddReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authRoleAddReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authRoleAddReqUfValid (c : AuthRoleAddReqC) : Prop :=
  ufWire authRoleAddReqSchema c.uf

theorem authRoleAddReqRecs_ok (c : AuthRoleAddReqC) (hs : authRoleAddReqSize c < 2 ^ 63) :
    ∀ p ∈ authRoleAddReqRecs c, Wire.RecOk authRoleAddReqSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [authRoleAddReqRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authRoleAddReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authRoleAddReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authRoleAddReqFold_append (oc : Option AuthRoleAddReqC) (a b : List (Nat × Wire.FVal)) :
    authRoleAddReqFold oc (a ++ b) = authRoleAddReqFold (authRoleAddReqFold oc a) b := by
  simp [authRoleAddReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthRoleAddRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem authRoleAddReqDecodeC_enc (c : AuthRoleAddReqC) (hu : authRoleAddReqUfValid c)
    (he : utf8Valid c.name = true) (hs : authRoleAddReqSize c < 2 ^ 63) :
    authRoleAddReqDecodeC (authRoleAddReqEnc c) = some c := by
  have hu0 := hu
  rw [authRoleAddReqDecodeC, authRoleAddReqDecodeInto, authRoleAddReqEnc,
    Wire.decode_encode (authRoleAddReqRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, authRoleAddReqRecs]
  have e4 : ∀ c0 : AuthRoleAddReqC, authRoleAddReqFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authRoleAddReqFold]
    · simp only [hd, ite_false, authRoleAddReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authRoleAddReqApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authRoleAddReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem authRoleAddReqStep_drop {c c' : AuthRoleAddReqC} {num wt : Nat} {bs r : List w8}
    (h : authRoleAddReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authRoleAddReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authRoleAddReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authRoleAddReq (num wt : Nat) :
    Wire.known authRoleAddReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, authRoleAddReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authRoleAddReqStep_len (c : AuthRoleAddReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authRoleAddReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authRoleAddReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authRoleAddReqStep
  have : Wire.known authRoleAddReqSchema num 2 = true := (known_authRoleAddReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authRoleAddReqStep_unknown (c : AuthRoleAddReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    authRoleAddReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authRoleAddReqStep
  have : Wire.known authRoleAddReqSchema num wt = false := by
    cases hk : Wire.known authRoleAddReqSchema num wt
    · rfl
    · exact absurd ((known_authRoleAddReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authRoleAddReqStep_size {c c1 : AuthRoleAddReqC} {num wt : Nat} {r r1 : List w8}
    (h : authRoleAddReqStep c num wt r = some (c1, r1)) :
    authRoleAddReqSize c1 + r1.length ≤ authRoleAddReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authRoleAddReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [authRoleAddReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authRoleAddReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authRoleAddReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authRoleAddReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authRoleAddReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthRoleAddReqC), bs.length ≤ n →
    authRoleAddReqDecodeInto c bs = some c' → authRoleAddReqSize c' ≤ authRoleAddReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authRoleAddReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authRoleAddReqDecodeInto_nil] at h
      cases h; simp
    rw [authRoleAddReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authRoleAddReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authRoleAddReqStep_size hst
        have hsuf := (authRoleAddReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthRoleAddRequest` is no bigger than its bytes.** -/
theorem authRoleAddReqDecodeC_size {bs : List w8} {c : AuthRoleAddReqC} (h : authRoleAddReqDecodeC bs = some c) :
    authRoleAddReqSize c ≤ bs.length := by
  have := authRoleAddReqDecodeInto_size bs.length bs authRoleAddReqEmpty c (Nat.le_refl _) h
  simpa [authRoleAddReqSize, authRoleAddReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def authRoleAddReqSubValid (c : AuthRoleAddReqC) : Prop := utf8Valid c.name = true

theorem authRoleAddReqApplyK_valid {c c1 : AuthRoleAddReqC} {p : Nat × Wire.FVal}
    (hc : authRoleAddReqSubValid c) (h : authRoleAddReqApplyK c p = some c1) : authRoleAddReqSubValid c1 := by
  unfold authRoleAddReqApplyK at h
  split at h
  · split at h
    · cases h; unfold authRoleAddReqSubValid; assumption
    · cases h
  · cases h; exact hc

theorem authRoleAddReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthRoleAddReqC),
    authRoleAddReqSubValid c → authRoleAddReqFold (some c) ks = some c' → authRoleAddReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authRoleAddReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authRoleAddReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authRoleAddReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authRoleAddReqFold_none ks
      simp only [authRoleAddReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authRoleAddReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authRoleAddReqDecodeC_valid {bs : List w8} {c : AuthRoleAddReqC} (h : authRoleAddReqDecodeC bs = some c) :
    authRoleAddReqUfValid c ∧ utf8Valid c.name = true := by
  unfold authRoleAddReqDecodeC authRoleAddReqDecodeInto at h
  cases hd : Wire.decode authRoleAddReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authRoleAddReqFold (some authRoleAddReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authRoleAddReqFold_valid p.1 authRoleAddReqEmpty c'
        (by simp [authRoleAddReqSubValid, authRoleAddReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authRoleAddReqEmpty, authRoleAddReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def authRoleAddReqMergeC (c src : AuthRoleAddReqC) : AuthRoleAddReqC :=
  ⟨if src.name = [] then c.name else src.name, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthRoleAddRequest{}`) holds exactly `src`. -/
theorem authRoleAddReqMergeC_empty (src : AuthRoleAddReqC) : authRoleAddReqMergeC authRoleAddReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [authRoleAddReqMergeC, authRoleAddReqEmpty, he]

end EtcdPb
end EtcdGrove
end Perennial
