/-
**The wire format of an `etcdserverpb.AuthUserDeleteRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthenticateResponseWire.lean` without its `Header`): `name` (a proto3 `string`).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;`

As `LeaseGrantResponse`'s string: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authUserDeleteReqApplyK`'s `none`). So a content
marshals iff its string is valid UTF-8 (`pbcodec`'s `utf8Valid`), and the round trip `authUserDeleteReqDecodeC_enc`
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

/-- **An `AuthUserDeleteRequest`'s wire content**: the string's bytes and the unknown fields' bytes. -/
structure AuthUserDeleteReqC where
  name : List w8
  uf : List w8

/-- **protobuf's size of a `AuthUserDeleteRequest`.** -/
def authUserDeleteReqSize (c : AuthUserDeleteReqC) : Nat :=
  EtcdPb.lenSize c.name + c.uf.length

def authUserDeleteReqRecs (c : AuthUserDeleteReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name

/-- **The bytes protobuf-go writes for a `AuthUserDeleteRequest` holding `c`** (for a valid string). -/
def authUserDeleteReqEnc (c : AuthUserDeleteReqC) : List w8 := Wire.encode (authUserDeleteReqRecs c) c.uf

theorem authUserDeleteReqEnc_length (c : AuthUserDeleteReqC) : (authUserDeleteReqEnc c).length = authUserDeleteReqSize c := by
  unfold authUserDeleteReqEnc authUserDeleteReqRecs authUserDeleteReqSize
  simp only [Wire.encode_length, List.length_append]
  rw [lenF_length 1 (by decide)]

/-- **`authUserDeleteReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authUserDeleteReqEnc_unfold (c : AuthUserDeleteReqC) :
    authUserDeleteReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++ c.uf := by
  have h4 : Wire.encFields (lenF 1 c.name) =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) := by
    unfold lenF
    by_cases hd : c.name = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold authUserDeleteReqEnc authUserDeleteReqRecs Wire.encode
  rw [h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the string overwritten if
valid UTF-8), or `none` where the string is not UTF-8. -/
def authUserDeleteReqApplyK (c : AuthUserDeleteReqC) (p : Nat × Wire.FVal) : Option AuthUserDeleteReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authUserDeleteReqFold (oc : Option AuthUserDeleteReqC) (ks : List (Nat × Wire.FVal)) : Option AuthUserDeleteReqC :=
  ks.foldl (fun oc p => oc.bind (authUserDeleteReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthUserDeleteRequest` holding `c`** (merging), or `none` where it errs. -/
def authUserDeleteReqDecodeInto (c : AuthUserDeleteReqC) (bs : List w8) : Option AuthUserDeleteReqC :=
  (Wire.decode authUserDeleteReqSchema bs).bind fun p =>
    (authUserDeleteReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authUserDeleteReqEmpty : AuthUserDeleteReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `AuthUserDeleteRequest`.** -/
def authUserDeleteReqDecodeC (bs : List w8) : Option AuthUserDeleteReqC := authUserDeleteReqDecodeInto authUserDeleteReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authUserDeleteReqStep (c : AuthUserDeleteReqC) (num wt : Nat) (bs : List w8) : Option (AuthUserDeleteReqC × List w8) :=
  if Wire.known authUserDeleteReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authUserDeleteReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authUserDeleteReqFold_none (ks : List (Nat × Wire.FVal)) : authUserDeleteReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authUserDeleteReqFold] using ih

theorem authUserDeleteReqApplyK_uf {c c' : AuthUserDeleteReqC} {p : Nat × Wire.FVal}
    (h : authUserDeleteReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authUserDeleteReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authUserDeleteReqApplyK_setuf (c : AuthUserDeleteReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authUserDeleteReqApplyK { c with uf := u } p =
      (authUserDeleteReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authUserDeleteReqApplyK
  split
  · split <;> rfl
  · rfl

theorem authUserDeleteReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthUserDeleteReqC) (u : List w8),
    authUserDeleteReqFold (some { c with uf := u }) ks =
      (authUserDeleteReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authUserDeleteReqFold, List.foldl_cons, Option.bind_some]
    rw [authUserDeleteReqApplyK_setuf]
    cases h : authUserDeleteReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authUserDeleteReqApplyK · p)) none ks = none :=
        authUserDeleteReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authUserDeleteReqFold] at this
      exact this

theorem authUserDeleteReqDecodeInto_nil (c : AuthUserDeleteReqC) : authUserDeleteReqDecodeInto c [] = some c := by
  simp [authUserDeleteReqDecodeInto, Wire.decode_nil, authUserDeleteReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authUserDeleteReqDecodeInto_step (c : AuthUserDeleteReqC) (bs : List w8) (hne : bs ≠ []) :
    authUserDeleteReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authUserDeleteReqStep c num wt r with
          | none => none
          | some (c', r') => authUserDeleteReqDecodeInto c' r' := by
  unfold authUserDeleteReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authUserDeleteReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authUserDeleteReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authUserDeleteReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserDeleteReqFold, List.foldl_cons, ha]
            have := authUserDeleteReqFold_none p.1
            simp only [authUserDeleteReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authUserDeleteReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authUserDeleteReqFold, List.foldl_cons, ha]
            have hu := authUserDeleteReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authUserDeleteReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authUserDeleteReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authUserDeleteReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authUserDeleteReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authUserDeleteReqUfValid (c : AuthUserDeleteReqC) : Prop :=
  ufWire authUserDeleteReqSchema c.uf

theorem authUserDeleteReqRecs_ok (c : AuthUserDeleteReqC) (hs : authUserDeleteReqSize c < 2 ^ 63) :
    ∀ p ∈ authUserDeleteReqRecs c, Wire.RecOk authUserDeleteReqSchema p := by
  intro p hp
  rcases c with ⟨e, u⟩
  simp only [authUserDeleteReqRecs] at hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authUserDeleteReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authUserDeleteReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authUserDeleteReqFold_append (oc : Option AuthUserDeleteReqC) (a b : List (Nat × Wire.FVal)) :
    authUserDeleteReqFold oc (a ++ b) = authUserDeleteReqFold (authUserDeleteReqFold oc a) b := by
  simp [authUserDeleteReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthUserDeleteRequest`'s encoding back to it**, its string valid UTF-8. -/
theorem authUserDeleteReqDecodeC_enc (c : AuthUserDeleteReqC) (hu : authUserDeleteReqUfValid c)
    (he : utf8Valid c.name = true) (hs : authUserDeleteReqSize c < 2 ^ 63) :
    authUserDeleteReqDecodeC (authUserDeleteReqEnc c) = some c := by
  have hu0 := hu
  rw [authUserDeleteReqDecodeC, authUserDeleteReqDecodeInto, authUserDeleteReqEnc,
    Wire.decode_encode (authUserDeleteReqRecs_ok c hs) hu0]
  rcases c with ⟨e, u⟩
  simp only at he
  simp only [Option.bind_some, authUserDeleteReqRecs]
  have e4 : ∀ c0 : AuthUserDeleteReqC, authUserDeleteReqFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authUserDeleteReqFold]
    · simp only [hd, ite_false, authUserDeleteReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authUserDeleteReqApplyK, he, ite_true]
  rw [e4]
  by_cases hd : e = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authUserDeleteReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;>
    (try subst hd) <;> rfl

theorem authUserDeleteReqStep_drop {c c' : AuthUserDeleteReqC} {num wt : Nat} {bs r : List w8}
    (h : authUserDeleteReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authUserDeleteReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authUserDeleteReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authUserDeleteReq (num wt : Nat) :
    Wire.known authUserDeleteReqSchema num wt = true ↔
      num = 1 ∧ wt = 2 := by
  simp only [Wire.known, authUserDeleteReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authUserDeleteReqStep_len (c : AuthUserDeleteReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    authUserDeleteReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authUserDeleteReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authUserDeleteReqStep
  have : Wire.known authUserDeleteReqSchema num 2 = true := (known_authUserDeleteReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authUserDeleteReqStep_unknown (c : AuthUserDeleteReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    authUserDeleteReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authUserDeleteReqStep
  have : Wire.known authUserDeleteReqSchema num wt = false := by
    cases hk : Wire.known authUserDeleteReqSchema num wt
    · rfl
    · exact absurd ((known_authUserDeleteReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authUserDeleteReqStep_size {c c1 : AuthUserDeleteReqC} {num wt : Nat} {r r1 : List w8}
    (h : authUserDeleteReqStep c num wt r = some (c1, r1)) :
    authUserDeleteReqSize c1 + r1.length ≤ authUserDeleteReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authUserDeleteReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [authUserDeleteReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authUserDeleteReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authUserDeleteReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authUserDeleteReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authUserDeleteReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthUserDeleteReqC), bs.length ≤ n →
    authUserDeleteReqDecodeInto c bs = some c' → authUserDeleteReqSize c' ≤ authUserDeleteReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authUserDeleteReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authUserDeleteReqDecodeInto_nil] at h
      cases h; simp
    rw [authUserDeleteReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authUserDeleteReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authUserDeleteReqStep_size hst
        have hsuf := (authUserDeleteReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthUserDeleteRequest` is no bigger than its bytes.** -/
theorem authUserDeleteReqDecodeC_size {bs : List w8} {c : AuthUserDeleteReqC} (h : authUserDeleteReqDecodeC bs = some c) :
    authUserDeleteReqSize c ≤ bs.length := by
  have := authUserDeleteReqDecodeInto_size bs.length bs authUserDeleteReqEmpty c (Nat.le_refl _) h
  simpa [authUserDeleteReqSize, authUserDeleteReqEmpty, EtcdPb.lenSize] using this

/-- The string is UTF-8. -/
def authUserDeleteReqSubValid (c : AuthUserDeleteReqC) : Prop := utf8Valid c.name = true

theorem authUserDeleteReqApplyK_valid {c c1 : AuthUserDeleteReqC} {p : Nat × Wire.FVal}
    (hc : authUserDeleteReqSubValid c) (h : authUserDeleteReqApplyK c p = some c1) : authUserDeleteReqSubValid c1 := by
  unfold authUserDeleteReqApplyK at h
  split at h
  · split at h
    · cases h; unfold authUserDeleteReqSubValid; assumption
    · cases h
  · cases h; exact hc

theorem authUserDeleteReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthUserDeleteReqC),
    authUserDeleteReqSubValid c → authUserDeleteReqFold (some c) ks = some c' → authUserDeleteReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authUserDeleteReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authUserDeleteReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authUserDeleteReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authUserDeleteReqFold_none ks
      simp only [authUserDeleteReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authUserDeleteReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authUserDeleteReqDecodeC_valid {bs : List w8} {c : AuthUserDeleteReqC} (h : authUserDeleteReqDecodeC bs = some c) :
    authUserDeleteReqUfValid c ∧ utf8Valid c.name = true := by
  unfold authUserDeleteReqDecodeC authUserDeleteReqDecodeInto at h
  cases hd : Wire.decode authUserDeleteReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authUserDeleteReqFold (some authUserDeleteReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authUserDeleteReqFold_valid p.1 authUserDeleteReqEmpty c'
        (by simp [authUserDeleteReqSubValid, authUserDeleteReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authUserDeleteReqEmpty, authUserDeleteReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty string of `src`
overwrites `c`'s, `src`'s unknown fields appended. -/
def authUserDeleteReqMergeC (c src : AuthUserDeleteReqC) : AuthUserDeleteReqC :=
  ⟨if src.name = [] then c.name else src.name, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthUserDeleteRequest{}`) holds exactly `src`. -/
theorem authUserDeleteReqMergeC_empty (src : AuthUserDeleteReqC) : authUserDeleteReqMergeC authUserDeleteReqEmpty src = src := by
  rcases src with ⟨e, u⟩
  by_cases he : e = [] <;> simp [authUserDeleteReqMergeC, authUserDeleteReqEmpty, he]

end EtcdPb
end EtcdGrove
end Perennial
