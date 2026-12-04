/-
**The wire format of an `etcdserverpb.AuthenticateRequest`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbAuthRoleAddRequestWire.lean` with a second string): `name`, `password` (proto3 `string`s).

`api/etcdserverpb/rpc.proto` (proto3):
`string name = 1;  string password = 2;`

As `LeaseGrantResponse`'s string, each: written as a `bytes` field (iff non-empty, its length and bytes); protobuf-go
checks it is valid UTF-8 on both sides (`codec_gen.go`'s `appendStringValidateUTF8`/`consumeStringValidateUTF8`):
the encoder appends it and then fails, the decoder fails (`authenticateReqApplyK`'s `none`). So a content
marshals iff both strings are valid UTF-8 (`authenticateReqStrOk`, `pbcodec`'s `utf8Valid`), and the round trip
`authenticateReqDecodeC_enc` takes it.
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

/-- **An `AuthenticateRequest`'s wire content**: the strings' bytes and the unknown fields' bytes. -/
structure AuthenticateReqC where
  name : List w8
  password : List w8
  uf : List w8

/-- Both strings are UTF-8 (what a content needs to marshal). -/
def authenticateReqStrOk (c : AuthenticateReqC) : Prop :=
  utf8Valid c.name = true ∧ utf8Valid c.password = true

/-- **protobuf's size of a `AuthenticateRequest`.** -/
def authenticateReqSize (c : AuthenticateReqC) : Nat :=
  EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + c.uf.length

def authenticateReqRecs (c : AuthenticateReqC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ lenF 2 c.password

/-- **The bytes protobuf-go writes for a `AuthenticateRequest` holding `c`** (for a valid string). -/
def authenticateReqEnc (c : AuthenticateReqC) : List w8 := Wire.encode (authenticateReqRecs c) c.uf

theorem authenticateReqEnc_length (c : AuthenticateReqC) : (authenticateReqEnc c).length = authenticateReqSize c := by
  unfold authenticateReqEnc authenticateReqRecs authenticateReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), lenF_length 2 (by decide)]

/-- **`authenticateReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem authenticateReqEnc_unfold (c : AuthenticateReqC) :
    authenticateReqEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++ c.uf := by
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
  unfold authenticateReqEnc authenticateReqRecs Wire.encode
  rw [Wire.encFields_append, h4, h5]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: a string overwritten if
valid UTF-8), or `none` where it is not UTF-8. -/
def authenticateReqApplyK (c : AuthenticateReqC) (p : Nat × Wire.FVal) : Option AuthenticateReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with password := bs } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def authenticateReqFold (oc : Option AuthenticateReqC) (ks : List (Nat × Wire.FVal)) : Option AuthenticateReqC :=
  ks.foldl (fun oc p => oc.bind (authenticateReqApplyK · p)) oc

/-- **`bs` decoded into a `AuthenticateRequest` holding `c`** (merging), or `none` where it errs. -/
def authenticateReqDecodeInto (c : AuthenticateReqC) (bs : List w8) : Option AuthenticateReqC :=
  (Wire.decode authenticateReqSchema bs).bind fun p =>
    (authenticateReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def authenticateReqEmpty : AuthenticateReqC := ⟨[], [], []⟩

/-- **`proto.Unmarshal` into a `AuthenticateRequest`.** -/
def authenticateReqDecodeC (bs : List w8) : Option AuthenticateReqC := authenticateReqDecodeInto authenticateReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def authenticateReqStep (c : AuthenticateReqC) (num wt : Nat) (bs : List w8) : Option (AuthenticateReqC × List w8) :=
  if Wire.known authenticateReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (authenticateReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem authenticateReqFold_none (ks : List (Nat × Wire.FVal)) : authenticateReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [authenticateReqFold] using ih

theorem authenticateReqApplyK_uf {c c' : AuthenticateReqC} {p : Nat × Wire.FVal}
    (h : authenticateReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold authenticateReqApplyK at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem authenticateReqApplyK_setuf (c : AuthenticateReqC) (u : List w8) (p : Nat × Wire.FVal) :
    authenticateReqApplyK { c with uf := u } p =
      (authenticateReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold authenticateReqApplyK
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem authenticateReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AuthenticateReqC) (u : List w8),
    authenticateReqFold (some { c with uf := u }) ks =
      (authenticateReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [authenticateReqFold, List.foldl_cons, Option.bind_some]
    rw [authenticateReqApplyK_setuf]
    cases h : authenticateReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (authenticateReqApplyK · p)) none ks = none :=
        authenticateReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [authenticateReqFold] at this
      exact this

theorem authenticateReqDecodeInto_nil (c : AuthenticateReqC) : authenticateReqDecodeInto c [] = some c := by
  simp [authenticateReqDecodeInto, Wire.decode_nil, authenticateReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem authenticateReqDecodeInto_step (c : AuthenticateReqC) (bs : List w8) (hne : bs ≠ []) :
    authenticateReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match authenticateReqStep c num wt r with
          | none => none
          | some (c', r') => authenticateReqDecodeInto c' r' := by
  unfold authenticateReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold authenticateReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : authenticateReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode authenticateReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authenticateReqFold, List.foldl_cons, ha]
            have := authenticateReqFold_none p.1
            simp only [authenticateReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode authenticateReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, authenticateReqFold, List.foldl_cons, ha]
            have hu := authenticateReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (authenticateReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode authenticateReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [authenticateReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : authenticateReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def authenticateReqUfValid (c : AuthenticateReqC) : Prop :=
  ufWire authenticateReqSchema c.uf

theorem authenticateReqRecs_ok (c : AuthenticateReqC) (hs : authenticateReqSize c < 2 ^ 63) :
    ∀ p ∈ authenticateReqRecs c, Wire.RecOk authenticateReqSchema p := by
  intro p hp
  rcases c with ⟨e, w, u⟩
  simp only [authenticateReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [authenticateReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authenticateReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [authenticateReqSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, authenticateReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩

theorem authenticateReqFold_append (oc : Option AuthenticateReqC) (a b : List (Nat × Wire.FVal)) :
    authenticateReqFold oc (a ++ b) = authenticateReqFold (authenticateReqFold oc a) b := by
  simp [authenticateReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `AuthenticateRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem authenticateReqDecodeC_enc (c : AuthenticateReqC) (hu : authenticateReqUfValid c)
    (he : authenticateReqStrOk c) (hs : authenticateReqSize c < 2 ^ 63) :
    authenticateReqDecodeC (authenticateReqEnc c) = some c := by
  have hu0 := hu
  rw [authenticateReqDecodeC, authenticateReqDecodeInto, authenticateReqEnc,
    Wire.decode_encode (authenticateReqRecs_ok c hs) hu0]
  rcases c with ⟨e, w, u⟩
  obtain ⟨he, hw⟩ := he
  simp only at he hw
  simp only [Option.bind_some, authenticateReqRecs, authenticateReqFold_append]
  have e4 : ∀ c0 : AuthenticateReqC, authenticateReqFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [authenticateReqFold]
    · simp only [hd, ite_false, authenticateReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authenticateReqApplyK, he, ite_true]
  have e5 : ∀ c0 : AuthenticateReqC, authenticateReqFold (some c0) (lenF 2 w) =
      some { c0 with password := if w = [] then c0.password else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [authenticateReqFold]
    · simp only [hd, ite_false, authenticateReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        authenticateReqApplyK, hw, ite_true]
  rw [e4, e5]
  by_cases hd : e = [] <;> by_cases hd2 : w = [] <;>
    (try simp only [Option.map_some, Option.some.injEq, authenticateReqEmpty, List.nil_append]) <;>
    (try rw [if_neg hd]) <;> (try rw [if_neg hd2]) <;>
    (try subst hd) <;> (try subst hd2) <;> rfl

theorem authenticateReqStep_drop {c c' : AuthenticateReqC} {num wt : Nat} {bs r : List w8}
    (h : authenticateReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold authenticateReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : authenticateReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_authenticateReq (num wt : Nat) :
    Wire.known authenticateReqSchema num wt = true ↔
      (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, authenticateReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem authenticateReqStep_len (c : AuthenticateReqC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    authenticateReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (authenticateReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold authenticateReqStep
  have : Wire.known authenticateReqSchema num 2 = true := (known_authenticateReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem authenticateReqStep_unknown (c : AuthenticateReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    authenticateReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold authenticateReqStep
  have : Wire.known authenticateReqSchema num wt = false := by
    cases hk : Wire.known authenticateReqSchema num wt
    · rfl
    · exact absurd ((known_authenticateReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem authenticateReqStep_size {c c1 : AuthenticateReqC} {num wt : Nat} {r r1 : List w8}
    (h : authenticateReqStep c num wt r = some (c1, r1)) :
    authenticateReqSize c1 + r1.length ≤ authenticateReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [authenticateReqStep_len c num hn] at h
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
          simp only [authenticateReqApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [authenticateReqSize, List.length_drop]
            omega
          · simp at h
  · rw [authenticateReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [authenticateReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem authenticateReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AuthenticateReqC), bs.length ≤ n →
    authenticateReqDecodeInto c bs = some c' → authenticateReqSize c' ≤ authenticateReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [authenticateReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [authenticateReqDecodeInto_nil] at h
      cases h; simp
    rw [authenticateReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : authenticateReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := authenticateReqStep_size hst
        have hsuf := (authenticateReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AuthenticateRequest` is no bigger than its bytes.** -/
theorem authenticateReqDecodeC_size {bs : List w8} {c : AuthenticateReqC} (h : authenticateReqDecodeC bs = some c) :
    authenticateReqSize c ≤ bs.length := by
  have := authenticateReqDecodeInto_size bs.length bs authenticateReqEmpty c (Nat.le_refl _) h
  simpa [authenticateReqSize, authenticateReqEmpty, EtcdPb.lenSize] using this

/-- The strings are UTF-8. -/
def authenticateReqSubValid (c : AuthenticateReqC) : Prop := authenticateReqStrOk c

theorem authenticateReqApplyK_valid {c c1 : AuthenticateReqC} {p : Nat × Wire.FVal}
    (hc : authenticateReqSubValid c) (h : authenticateReqApplyK c p = some c1) : authenticateReqSubValid c1 := by
  unfold authenticateReqApplyK at h
  unfold authenticateReqSubValid authenticateReqStrOk at hc ⊢
  split at h
  · split at h
    · cases h; exact ⟨by assumption, hc.2⟩
    · cases h
  · split at h
    · cases h; exact ⟨hc.1, by assumption⟩
    · cases h
  · cases h; exact hc

theorem authenticateReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AuthenticateReqC),
    authenticateReqSubValid c → authenticateReqFold (some c) ks = some c' → authenticateReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [authenticateReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [authenticateReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : authenticateReqApplyK c p with
    | none =>
      rw [h1] at h
      have := authenticateReqFold_none ks
      simp only [authenticateReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (authenticateReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem authenticateReqDecodeC_valid {bs : List w8} {c : AuthenticateReqC} (h : authenticateReqDecodeC bs = some c) :
    authenticateReqUfValid c ∧ authenticateReqStrOk c := by
  unfold authenticateReqDecodeC authenticateReqDecodeInto at h
  cases hd : Wire.decode authenticateReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : authenticateReqFold (some authenticateReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := authenticateReqFold_valid p.1 authenticateReqEmpty c'
        (by simp [authenticateReqSubValid, authenticateReqStrOk, authenticateReqEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [authenticateReqEmpty, authenticateReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-empty string of
`src` overwrites `c`'s, `src`'s unknown fields appended. -/
def authenticateReqMergeC (c src : AuthenticateReqC) : AuthenticateReqC :=
  ⟨if src.name = [] then c.name else src.name, if src.password = [] then c.password else src.password,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `AuthenticateRequest{}`) holds exactly `src`. -/
theorem authenticateReqMergeC_empty (src : AuthenticateReqC) : authenticateReqMergeC authenticateReqEmpty src = src := by
  rcases src with ⟨e, w, u⟩
  by_cases he : e = [] <;> by_cases hw : w = [] <;> simp [authenticateReqMergeC, authenticateReqEmpty, he, hw]

end EtcdPb
end EtcdGrove
end Perennial
