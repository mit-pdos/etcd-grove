/-
**The wire format of an `etcdserverpb.RequestHeader`** (#37 IRR step 1, 2026-12-04; `PbDowngradeRequestWire.lean`
with its enum a `uint64`, as `MoveLeaderRequest`'s `targetID`, and a second `uint64` field 3): `ID`, `username` (a
proto3 `string`), `auth_revision`.

`api/etcdserverpb/raft_internal.proto` (proto3):
`uint64 ID = 1;  string username = 2;  uint64 auth_revision = 3;`

The `uint64`s are written as their varints and read back whole (`ofNat_uint`); the decoded size is bounded by twice
the bytes, as the flat generator's types state it (`reqHeaderDecodeC_size`). The string, as `DowngradeRequest`'s:
written as a `bytes` field (iff non-empty), checked valid UTF-8 on both sides (the encoder appends it and then fails,
the decoder fails: `reqHeaderApplyK`'s `none`). So a content marshals iff its string is valid UTF-8
(`reqHeaderStrOk`), and the round trip `reqHeaderDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **A `RequestHeader`'s wire content**: the two `uint64`s, the string's bytes and the unknown fields' bytes. -/
structure ReqHeaderC where
  id : w64
  username : List w8
  authRevision : w64
  uf : List w8

/-- The string is UTF-8 (what a content needs to marshal). -/
def reqHeaderStrOk (c : ReqHeaderC) : Prop :=
  utf8Valid c.username = true

/-- **protobuf's size of a `RequestHeader`.** -/
def reqHeaderSize (c : ReqHeaderC) : Nat :=
  varSize c.id + EtcdPb.lenSize c.username + varSize c.authRevision + c.uf.length

def reqHeaderRecs (c : ReqHeaderC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.id) ++ lenF 2 c.username ++ varF 3 (uint.nat c.authRevision)

/-- **The bytes protobuf-go writes for a `RequestHeader` holding `c`** (for a valid string). -/
def reqHeaderEnc (c : ReqHeaderC) : List w8 := Wire.encode (reqHeaderRecs c) c.uf

theorem reqHeaderEnc_length (c : ReqHeaderC) : (reqHeaderEnc c).length = reqHeaderSize c := by
  unfold reqHeaderEnc reqHeaderRecs reqHeaderSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), lenF_length 2 (by decide), varF_length' 3 (by decide)]

/-- **`reqHeaderEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem reqHeaderEnc_unfold (c : ReqHeaderC) :
    reqHeaderEnc c =
      (if c.id = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.id)) ++
      (if c.username = [] then [] else Wire.tag 2 2 ++ (varintEnc c.username.length ++ c.username)) ++
      (if c.authRevision = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.authRevision)) ++ c.uf := by
  unfold reqHeaderEnc reqHeaderRecs Wire.encode
  simp only [Wire.encFields_append, alarmMem_encFields_lenF, alarmMem_encFields_varF, List.append_assoc]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the `uint64`s whole; the
string overwritten if valid UTF-8), or `none` where it is not UTF-8. -/
def reqHeaderApplyK (c : ReqHeaderC) (p : Nat × Wire.FVal) : Option ReqHeaderC :=
  match p with
  | (1, .varint n) => some { c with id := BitVec.ofNat 64 n }
  | (2, .len bs) => if utf8Valid bs then some { c with username := bs } else none
  | (3, .varint n) => some { c with authRevision := BitVec.ofNat 64 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def reqHeaderFold (oc : Option ReqHeaderC) (ks : List (Nat × Wire.FVal)) : Option ReqHeaderC :=
  ks.foldl (fun oc p => oc.bind (reqHeaderApplyK · p)) oc

/-- **`bs` decoded into a `RequestHeader` holding `c`** (merging), or `none` where it errs. -/
def reqHeaderDecodeInto (c : ReqHeaderC) (bs : List w8) : Option ReqHeaderC :=
  (Wire.decode reqHeaderSchema bs).bind fun p =>
    (reqHeaderFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def reqHeaderEmpty : ReqHeaderC := ⟨0, [], 0, []⟩

/-- **`proto.Unmarshal` into a `RequestHeader`.** -/
def reqHeaderDecodeC (bs : List w8) : Option ReqHeaderC := reqHeaderDecodeInto reqHeaderEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def reqHeaderStep (c : ReqHeaderC) (num wt : Nat) (bs : List w8) : Option (ReqHeaderC × List w8) :=
  if Wire.known reqHeaderSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (reqHeaderApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem reqHeaderFold_none (ks : List (Nat × Wire.FVal)) : reqHeaderFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [reqHeaderFold] using ih

theorem reqHeaderApplyK_uf {c c' : ReqHeaderC} {p : Nat × Wire.FVal}
    (h : reqHeaderApplyK c p = some c') : c'.uf = c.uf := by
  unfold reqHeaderApplyK at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl
  · cases h; rfl

theorem reqHeaderApplyK_setuf (c : ReqHeaderC) (u : List w8) (p : Nat × Wire.FVal) :
    reqHeaderApplyK { c with uf := u } p =
      (reqHeaderApplyK c p).map fun c' => { c' with uf := u } := by
  unfold reqHeaderApplyK
  split
  · rfl
  · split <;> rfl
  · rfl
  · rfl

theorem reqHeaderFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : ReqHeaderC) (u : List w8),
    reqHeaderFold (some { c with uf := u }) ks =
      (reqHeaderFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [reqHeaderFold, List.foldl_cons, Option.bind_some]
    rw [reqHeaderApplyK_setuf]
    cases h : reqHeaderApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (reqHeaderApplyK · p)) none ks = none :=
        reqHeaderFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [reqHeaderFold] at this
      exact this

theorem reqHeaderDecodeInto_nil (c : ReqHeaderC) : reqHeaderDecodeInto c [] = some c := by
  simp [reqHeaderDecodeInto, Wire.decode_nil, reqHeaderFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem reqHeaderDecodeInto_step (c : ReqHeaderC) (bs : List w8) (hne : bs ≠ []) :
    reqHeaderDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match reqHeaderStep c num wt r with
          | none => none
          | some (c', r') => reqHeaderDecodeInto c' r' := by
  unfold reqHeaderDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold reqHeaderStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : reqHeaderApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode reqHeaderSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, reqHeaderFold, List.foldl_cons, ha]
            have := reqHeaderFold_none p.1
            simp only [reqHeaderFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode reqHeaderSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, reqHeaderFold, List.foldl_cons, ha]
            have hu := reqHeaderApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (reqHeaderApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode reqHeaderSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [reqHeaderFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : reqHeaderFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def reqHeaderUfValid (c : ReqHeaderC) : Prop :=
  ufWire reqHeaderSchema c.uf

theorem reqHeaderRecs_ok (c : ReqHeaderC) (hs : reqHeaderSize c < 2 ^ 63) :
    ∀ p ∈ reqHeaderRecs c, Wire.RecOk reqHeaderSchema p := by
  intro p hp
  rcases c with ⟨e, w, a, u⟩
  simp only [reqHeaderRecs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, reqHeaderSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize w
      simp only [reqHeaderSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, reqHeaderSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, reqHeaderSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem reqHeaderFold_append (oc : Option ReqHeaderC) (a b : List (Nat × Wire.FVal)) :
    reqHeaderFold oc (a ++ b) = reqHeaderFold (reqHeaderFold oc a) b := by
  simp [reqHeaderFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `RequestHeader`'s encoding back to it**, its string valid UTF-8. -/
theorem reqHeaderDecodeC_enc (c : ReqHeaderC) (hu : reqHeaderUfValid c)
    (he : reqHeaderStrOk c) (hs : reqHeaderSize c < 2 ^ 63) :
    reqHeaderDecodeC (reqHeaderEnc c) = some c := by
  have hu0 := hu
  rw [reqHeaderDecodeC, reqHeaderDecodeInto, reqHeaderEnc,
    Wire.decode_encode (reqHeaderRecs_ok c hs) hu0]
  rcases c with ⟨e, w, a, u⟩
  have hw : utf8Valid w = true := he
  simp only [Option.bind_some, reqHeaderRecs, reqHeaderFold_append]
  have e4 : ∀ c0 : ReqHeaderC, reqHeaderFold (some c0) (varF 1 (uint.nat e)) =
      some { c0 with id := if e = 0 then c0.id else e } := by
    intro c0
    unfold varF
    by_cases ht : e = 0
    · subst ht; rfl
    · have h1 : ¬ uint.nat e = 0 := fun h => ht ((uint_nat_eq_zero e).1 h)
      rw [if_neg h1, if_neg ht]
      simp only [reqHeaderFold, List.foldl_cons, List.foldl_nil, Option.bind_some, reqHeaderApplyK, ofNat_uint]
  have e5 : ∀ c0 : ReqHeaderC, reqHeaderFold (some c0) (lenF 2 w) =
      some { c0 with username := if w = [] then c0.username else w } := by
    intro c0
    unfold lenF
    by_cases hd : w = []
    · subst hd; simp [reqHeaderFold]
    · simp only [hd, ite_false, reqHeaderFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        reqHeaderApplyK, hw, ite_true]
  have e6 : ∀ c0 : ReqHeaderC, reqHeaderFold (some c0) (varF 3 (uint.nat a)) =
      some { c0 with authRevision := if a = 0 then c0.authRevision else a } := by
    intro c0
    unfold varF
    by_cases ht : a = 0
    · subst ht; rfl
    · have h1 : ¬ uint.nat a = 0 := fun h => ht ((uint_nat_eq_zero a).1 h)
      rw [if_neg h1, if_neg ht]
      simp only [reqHeaderFold, List.foldl_cons, List.foldl_nil, Option.bind_some, reqHeaderApplyK, ofNat_uint]
  rw [e4, e5, e6]
  simp only [Option.map_some, Option.some.injEq, reqHeaderEmpty, List.nil_append]
  congr 1
  · exact alarmMem_ite_z64 e
  · exact alarmMem_ite_nil w
  · exact alarmMem_ite_z64 a

theorem reqHeaderStep_drop {c c' : ReqHeaderC} {num wt : Nat} {bs r : List w8}
    (h : reqHeaderStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold reqHeaderStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : reqHeaderApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_reqHeader (num wt : Nat) :
    Wire.known reqHeaderSchema num wt = true ↔
      (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) ∨ (num = 3 ∧ wt = 0) := by
  simp only [Wire.known, reqHeaderSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem reqHeaderStep_var (c : ReqHeaderC) (bs : List w8) :
    reqHeaderStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with id := BitVec.ofNat 64 p.1 }, p.2) := by
  unfold reqHeaderStep
  have : Wire.known reqHeaderSchema 1 0 = true := (known_reqHeader 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem reqHeaderStep_len (c : ReqHeaderC) (bs : List w8) :
    reqHeaderStep c 2 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (reqHeaderApplyK c (2, .len body)).map fun c' => (c', r) := by
  unfold reqHeaderStep
  have : Wire.known reqHeaderSchema 2 2 = true := (known_reqHeader 2 2).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem reqHeaderStep_var3 (c : ReqHeaderC) (bs : List w8) :
    reqHeaderStep c 3 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with authRevision := BitVec.ofNat 64 p.1 }, p.2) := by
  unfold reqHeaderStep
  have : Wire.known reqHeaderSchema 3 0 = true := (known_reqHeader 3 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem reqHeaderStep_unknown (c : ReqHeaderC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) ∨ (num = 3 ∧ wt = 0))) :
    reqHeaderStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold reqHeaderStep
  have : Wire.known reqHeaderSchema num wt = false := by
    cases hk : Wire.known reqHeaderSchema num wt
    · rfl
    · exact absurd ((known_reqHeader num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (a `uint64`'s re-encoding is at
most its varint: `varSize_ofNat_le`). -/
theorem reqHeaderStep_size {c c1 : ReqHeaderC} {num wt : Nat} {r r1 : List w8}
    (h : reqHeaderStep c num wt r = some (c1, r1)) :
    reqHeaderSize c1 + 2 * r1.length ≤ reqHeaderSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) ∨ (num = 3 ∧ wt = 0)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [reqHeaderStep_var c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have h64 := varSize_ofNat_le x hx
        simp only [reqHeaderSize]
        omega
    · rw [reqHeaderStep_len c] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        simp only [reqHeaderApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lenSize_le (r0.take m)
          rw [hbl] at hb
          simp only [reqHeaderSize, List.length_drop]
          omega
        · simp at h
    · rw [reqHeaderStep_var3 c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have h64 := varSize_ofNat_le x hx
        simp only [reqHeaderSize]
        omega
  · rw [reqHeaderStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [reqHeaderSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem reqHeaderDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : ReqHeaderC), bs.length ≤ n →
    reqHeaderDecodeInto c bs = some c' → reqHeaderSize c' ≤ reqHeaderSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [reqHeaderDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [reqHeaderDecodeInto_nil] at h
      cases h; simp
    rw [reqHeaderDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : reqHeaderStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := reqHeaderStep_size hst
        have hsuf := (reqHeaderStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem reqHeaderSize_empty : reqHeaderSize reqHeaderEmpty = 0 := by
  simp [reqHeaderSize, reqHeaderEmpty, EtcdPb.lenSize, varSize]

/-- **`proto.Unmarshal`'s `RequestHeader` is no bigger than twice its bytes.** -/
theorem reqHeaderDecodeC_size {bs : List w8} {c : ReqHeaderC} (h : reqHeaderDecodeC bs = some c) :
    reqHeaderSize c ≤ 2 * bs.length := by
  have := reqHeaderDecodeInto_size bs.length bs reqHeaderEmpty c (Nat.le_refl _) h
  rw [reqHeaderSize_empty] at this
  omega

/-- The string is UTF-8. -/
def reqHeaderSubValid (c : ReqHeaderC) : Prop := reqHeaderStrOk c

theorem reqHeaderApplyK_valid {c c1 : ReqHeaderC} {p : Nat × Wire.FVal}
    (hc : reqHeaderSubValid c) (h : reqHeaderApplyK c p = some c1) : reqHeaderSubValid c1 := by
  unfold reqHeaderApplyK at h
  unfold reqHeaderSubValid reqHeaderStrOk at hc ⊢
  split at h
  · cases h; exact hc
  · split at h
    · cases h; assumption
    · cases h
  · cases h; exact hc
  · cases h; exact hc

theorem reqHeaderFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : ReqHeaderC),
    reqHeaderSubValid c → reqHeaderFold (some c) ks = some c' → reqHeaderSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [reqHeaderFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [reqHeaderFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : reqHeaderApplyK c p with
    | none =>
      rw [h1] at h
      have := reqHeaderFold_none ks
      simp only [reqHeaderFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (reqHeaderApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its string is UTF-8. -/
theorem reqHeaderDecodeC_valid {bs : List w8} {c : ReqHeaderC} (h : reqHeaderDecodeC bs = some c) :
    reqHeaderUfValid c ∧ reqHeaderStrOk c := by
  unfold reqHeaderDecodeC reqHeaderDecodeInto at h
  cases hd : Wire.decode reqHeaderSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : reqHeaderFold (some reqHeaderEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := reqHeaderFold_valid p.1 reqHeaderEmpty c'
        (by simp [reqHeaderSubValid, reqHeaderStrOk, reqHeaderEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [reqHeaderEmpty, reqHeaderUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): non-zero `uint64`s and a non-empty
string of `src` overwrite `c`'s, `src`'s unknown fields appended. -/
def reqHeaderMergeC (c src : ReqHeaderC) : ReqHeaderC :=
  ⟨if src.id = 0 then c.id else src.id, if src.username = [] then c.username else src.username,
   if src.authRevision = 0 then c.authRevision else src.authRevision, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `RequestHeader{}`) holds exactly `src`. -/
theorem reqHeaderMergeC_empty (src : ReqHeaderC) : reqHeaderMergeC reqHeaderEmpty src = src := by
  rcases src with ⟨e, w, a, u⟩
  simp only [reqHeaderMergeC, reqHeaderEmpty, List.nil_append]
  congr 1
  · exact alarmMem_ite_z64 e
  · exact alarmMem_ite_nil w
  · exact alarmMem_ite_z64 a

end EtcdPb
end EtcdGrove
end Perennial
