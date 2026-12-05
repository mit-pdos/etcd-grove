/-
**The wire format of an `etcdserverpb.Member`** (#37 S4.3 batch H, 2026-12-04, pb37-h-s43m;
`PbMemberUpdateRequestWire.lean` with a `string` after its `uint64` (as `PbAuthRoleAddRequestWire.lean`'s), a
second repeated string after the first, and a `bool` last (as `PbAuthStatusResponseWire.lean`'s)): `ID`, `name`,
`peerURLs`, `clientURLs`, `isLearner`.

`api/etcdserverpb/rpc.proto` (proto3):
`uint64 ID = 1; string name = 2; repeated string peerURLs = 3; repeated string clientURLs = 4; bool isLearner = 5;`.

A `uint64` is written iff non-zero (its tag and varint), the `string` iff non-empty, the `bool` iff true (its
tag and `1`); a repeated string element by element. Every string (the `name` and each element) is UTF-8-checked
on both sides (QuePaxa's `PbDecideRequestWire.lean`). So a content marshals iff they all are valid UTF-8
(`memberStrValid`), and the round trip `memberDecodeC_enc` takes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
public import Proof.google_golang_org.protobuf.proto.PbSchemaEtcd
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **A `Member`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure MemberC where
  id : w64
  name : List w8
  peerURLs : List (List w8)
  clientURLs : List (List w8)
  isLearner : Bool
  uf : List w8

/-- **protobuf's size of a `Member`.** -/
def memberSize (c : MemberC) : Nat :=
  varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs + bytesRepSize c.clientURLs +
    (if c.isLearner then 2 else 0) + c.uf.length

def memberRecs (c : MemberC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.id) ++ lenF 2 c.name ++ bytesRepF 3 c.peerURLs ++ bytesRepF 4 c.clientURLs ++
    boolF 5 c.isLearner

/-- **The strings are valid UTF-8** (the `name` and every element): a content marshals iff they are. -/
def memberStrValid (c : MemberC) : Prop :=
  utf8Valid c.name = true ∧ (∀ s ∈ c.peerURLs, utf8Valid s = true) ∧ (∀ s ∈ c.clientURLs, utf8Valid s = true)

/-- **The bytes protobuf-go writes for a `Member` holding `c`** (its elements valid UTF-8). -/
def memberEnc (c : MemberC) : List w8 := Wire.encode (memberRecs c) c.uf

theorem memberEnc_length (c : MemberC) : (memberEnc c).length = memberSize c := by
  unfold memberEnc memberRecs memberSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 3 (by decide), flatMap_bytesRec_length 4 (by decide)]
  rw [varF_length_w64 1 (by decide), lenF_length 2 (by decide), boolF_length 5 (by decide)]

/-- **`memberEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem memberEnc_unfold (c : MemberC) :
    memberEnc c =
      (if c.id = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.id)) ++
      (if c.name = [] then [] else Wire.tag 2 2 ++ (varintEnc c.name.length ++ c.name)) ++
      c.peerURLs.flatMap (bytesRec 3) ++ c.clientURLs.flatMap (bytesRec 4) ++
      (if c.isLearner then Wire.tag 5 0 ++ varintEnc 1 else []) ++ c.uf := by
  have h2 : Wire.encFields (lenF 2 c.name) =
      (if c.name = [] then [] else Wire.tag 2 2 ++ (varintEnc c.name.length ++ c.name)) := by
    unfold lenF
    by_cases hd : c.name = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h5 : Wire.encFields (boolF 5 c.isLearner) = (if c.isLearner then Wire.tag 5 0 ++ varintEnc 1 else []) := by
    unfold boolF
    cases c.isLearner <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold memberEnc memberRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, Wire.encFields_append,
    encFields_varF_w64, h2, encFields_bytesRepF, encFields_bytesRepF, h5]

theorem memberStrRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- A proto3 scalar's copy (a non-zero value overwrites the zero one): the value itself. -/
theorem memberIte0 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  split
  · rename_i h; exact h.symm
  · rfl

/-- A proto3 string's copy (a non-empty value overwrites the empty one): the value itself. -/
theorem memberIteNil (e : List w8) : (if e = [] then ([] : List w8) else e) = e := by
  split
  · rename_i h; exact h.symm
  · rfl

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: a scalar or the string
overwritten, an element appended; a string or element only if valid UTF-8), or `none` where it is not UTF-8. -/
def memberApplyK (c : MemberC) (p : Nat × Wire.FVal) : Option MemberC :=
  match p with
  | (1, .varint n) => some { c with id := BitVec.ofNat 64 n }
  | (2, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (3, .len bs) => if utf8Valid bs then some { c with peerURLs := c.peerURLs ++ [bs] } else none
  | (4, .len bs) => if utf8Valid bs then some { c with clientURLs := c.clientURLs ++ [bs] } else none
  | (5, .varint n) => some { c with isLearner := decide (n ≠ 0) }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def memberFold (oc : Option MemberC) (ks : List (Nat × Wire.FVal)) : Option MemberC :=
  ks.foldl (fun oc p => oc.bind (memberApplyK · p)) oc

/-- **`bs` decoded into a `Member` holding `c`** (merging), or `none` where it errs. -/
def memberDecodeInto (c : MemberC) (bs : List w8) : Option MemberC :=
  (Wire.decode memberSchema bs).bind fun p =>
    (memberFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def memberEmpty : MemberC := ⟨0, [], [], [], false, []⟩

/-- **`proto.Unmarshal` into a `Member`.** -/
def memberDecodeC (bs : List w8) : Option MemberC := memberDecodeInto memberEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def memberStep (c : MemberC) (num wt : Nat) (bs : List w8) : Option (MemberC × List w8) :=
  if Wire.known memberSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (memberApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem memberFold_none (ks : List (Nat × Wire.FVal)) : memberFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [memberFold] using ih

theorem memberApplyK_uf {c c' : MemberC} {p : Nat × Wire.FVal}
    (h : memberApplyK c p = some c') : c'.uf = c.uf := by
  unfold memberApplyK at h
  split at h <;> (try split at h) <;> (first | (cases h; rfl) | cases h)

theorem memberApplyK_setuf (c : MemberC) (u : List w8) (p : Nat × Wire.FVal) :
    memberApplyK { c with uf := u } p =
      (memberApplyK c p).map fun c' => { c' with uf := u } := by
  unfold memberApplyK
  split <;> (try split) <;> rfl

theorem memberFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : MemberC) (u : List w8),
    memberFold (some { c with uf := u }) ks =
      (memberFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [memberFold, List.foldl_cons, Option.bind_some]
    rw [memberApplyK_setuf]
    cases h : memberApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (memberApplyK · p)) none ks = none :=
        memberFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [memberFold] at this
      exact this

theorem memberDecodeInto_nil (c : MemberC) : memberDecodeInto c [] = some c := by
  simp [memberDecodeInto, Wire.decode_nil, memberFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem memberDecodeInto_step (c : MemberC) (bs : List w8) (hne : bs ≠ []) :
    memberDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match memberStep c num wt r with
          | none => none
          | some (c', r') => memberDecodeInto c' r' := by
  unfold memberDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold memberStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : memberApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode memberSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberFold, List.foldl_cons, ha]
            have := memberFold_none p.1
            simp only [memberFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode memberSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberFold, List.foldl_cons, ha]
            have hu := memberApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (memberApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode memberSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [memberFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : memberFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def memberUfValid (c : MemberC) : Prop :=
  ufWire memberSchema c.uf

theorem memberRecs_ok (c : MemberC) (hs : memberSize c < 2 ^ 63) :
    ∀ p ∈ memberRecs c, Wire.RecOk memberSchema p := by
  intro p hp
  rcases c with ⟨x, e, ks, ks2, b, u⟩
  simp only [memberRecs, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, memberSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [memberSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, memberSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [memberSize] at hs
    unfold bytesRecSize at this
    omega
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks2 k hk
    simp only [memberSize] at hs
    unfold bytesRecSize at this
    omega
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, memberSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp

theorem memberFold_append (oc : Option MemberC) (a b : List (Nat × Wire.FVal)) :
    memberFold oc (a ++ b) = memberFold (memberFold oc a) b := by
  simp [memberFold, List.foldl_append]

/-- The `peerURLs` elements' records, each valid UTF-8, appended in order. -/
theorem memberFold_bytesRep3 (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : MemberC, memberFold (some c) (bytesRepF 3 ks) = some { c with peerURLs := c.peerURLs ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with peerURLs := c.peerURLs ++ [k] }
    simp only [memberFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- The `clientURLs` elements' records, each valid UTF-8, appended in order. -/
theorem memberFold_bytesRep4 (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : MemberC, memberFold (some c) (bytesRepF 4 ks) = some { c with clientURLs := c.clientURLs ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with clientURLs := c.clientURLs ++ [k] }
    simp only [memberFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `Member`'s encoding back to it**, its strings valid UTF-8. -/
theorem memberDecodeC_enc (c : MemberC) (hu : memberUfValid c)
    (he : memberStrValid c) (hs : memberSize c < 2 ^ 63) :
    memberDecodeC (memberEnc c) = some c := by
  have hu0 := hu
  rw [memberDecodeC, memberDecodeInto, memberEnc,
    Wire.decode_encode (memberRecs_ok c hs) hu0]
  rcases c with ⟨x, e, ks, ks2, b, u⟩
  obtain ⟨he2, he3, he4⟩ := he
  simp only at he2 he3 he4
  simp only [Option.bind_some, memberRecs, memberFold_append]
  have e1 : ∀ c0 : MemberC, memberFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with id := if x = 0 then c0.id else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [memberFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, memberFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        memberApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e2 : ∀ c0 : MemberC, memberFold (some c0) (lenF 2 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [memberFold]
    · simp only [hd, ite_false, memberFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        memberApplyK, he2, ite_true]
  have e5 : ∀ c0 : MemberC, memberFold (some c0) (boolF 5 b) =
      some { c0 with isLearner := if b then true else c0.isLearner } := by
    intro c0
    unfold boolF
    cases b <;> simp [memberFold, memberApplyK]
  rw [e1, e2, memberFold_bytesRep3 ks he3, memberFold_bytesRep4 ks2 he4, e5]
  have hn := memberIteNil e
  cases b <;> simp only [Option.map_some, memberEmpty, List.nil_append, memberIte0, hn, Bool.false_eq_true,
    ite_false, ite_true]

theorem memberStep_drop {c c' : MemberC} {num wt : Nat} {bs r : List w8}
    (h : memberStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold memberStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : memberApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_member (num wt : Nat) :
    Wire.known memberSchema num wt = true ↔
      ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2) ∨ ((num = 1 ∨ num = 5) ∧ wt = 0) := by
  simp only [Wire.known, memberSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem memberStep_len (c : MemberC) (num : Nat) (hn : num = 2 ∨ num = 3 ∨ num = 4) (bs : List w8) :
    memberStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (memberApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold memberStep
  have : Wire.known memberSchema num 2 = true := (known_member num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem memberStep_var (c : MemberC) (num : Nat) (hn : num = 1 ∨ num = 5) (bs : List w8) :
    memberStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (memberApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold memberStep
  have : Wire.known memberSchema num 0 = true := (known_member num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem memberStep_unknown (c : MemberC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2) ∨ ((num = 1 ∨ num = 5) ∧ wt = 0))) :
    memberStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold memberStep
  have : Wire.known memberSchema num wt = false := by
    cases hk : Wire.known memberSchema num wt
    · rfl
    · exact absurd ((known_member num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem memberStep_size {c c1 : MemberC} {num wt : Nat} {r r1 : List w8}
    (h : memberStep c num wt r = some (c1, r1)) :
    memberSize c1 + r1.length ≤ memberSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 2) ∨ ((num = 1 ∨ num = 5) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [memberStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl
        · simp only [memberApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [memberSize, List.length_drop]
            omega
          · simp at h
        all_goals
          simp only [memberApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [memberSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
            omega
          · simp at h
    · rw [memberStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl <;>
          simp only [memberApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [memberSize] <;> (repeat' split) <;> omega
  · rw [memberStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [memberSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem memberDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : MemberC), bs.length ≤ n →
    memberDecodeInto c bs = some c' → memberSize c' ≤ memberSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [memberDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [memberDecodeInto_nil] at h
      cases h; simp
    rw [memberDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : memberStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := memberStep_size hst
        have hsuf := (memberStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `Member` is no bigger than its bytes.** -/
theorem memberDecodeC_size {bs : List w8} {c : MemberC} (h : memberDecodeC bs = some c) :
    memberSize c ≤ bs.length := by
  have := memberDecodeInto_size bs.length bs memberEmpty c (Nat.le_refl _) h
  simpa [memberSize, memberEmpty, varSize, bytesRepSize, EtcdPb.lenSize] using this

theorem memberApplyK_valid {c c1 : MemberC} {p : Nat × Wire.FVal}
    (hc : memberStrValid c) (h : memberApplyK c p = some c1) : memberStrValid c1 := by
  unfold memberStrValid at hc ⊢
  obtain ⟨h2, h3, h4⟩ := hc
  unfold memberApplyK at h
  split at h
  · cases h; exact ⟨h2, h3, h4⟩
  · split at h
    · cases h; exact ⟨by assumption, h3, h4⟩
    · cases h
  · split at h
    · cases h
      refine ⟨h2, ?_, h4⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h3 s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · split at h
    · cases h
      refine ⟨h2, h3, ?_⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h4 s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact ⟨h2, h3, h4⟩
  · cases h; exact ⟨h2, h3, h4⟩

theorem memberFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberC),
    memberStrValid c → memberFold (some c) ks = some c' → memberStrValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [memberFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [memberFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberApplyK c p with
    | none =>
      rw [h1] at h
      have := memberFold_none ks
      simp only [memberFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (memberApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its strings are UTF-8. -/
theorem memberDecodeC_valid {bs : List w8} {c : MemberC} (h : memberDecodeC bs = some c) :
    memberUfValid c ∧ memberStrValid c := by
  unfold memberDecodeC memberDecodeInto at h
  cases hd : Wire.decode memberSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberFold (some memberEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := memberFold_valid p.1 memberEmpty c'
        (by simp [memberStrValid, memberEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [memberEmpty, memberUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## A singular `Member` field decoded into (`MemberAddResponse`'s `member`) -/

/-- **Bytes decoded into a `Member` keep its unknown fields valid.** -/
theorem memberDecodeInto_uf {bs : List w8} {c c' : MemberC} (hc : ufWire memberSchema c.uf)
    (h : memberDecodeInto c bs = some c') : ufWire memberSchema c'.uf := by
  unfold memberDecodeInto at h
  cases hd : Wire.decode memberSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

/-- **Bytes decoded into a `Member` keep its strings valid UTF-8.** -/
theorem memberDecodeInto_valid {bs : List w8} {c c' : MemberC} (hc : memberStrValid c)
    (h : memberDecodeInto c bs = some c') : memberStrValid c' := by
  unfold memberDecodeInto at h
  cases hd : Wire.decode memberSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact memberFold_valid p.1 c c1 hc hf

theorem memberDecodeInto_size' {c c' : MemberC} {bs : List w8} (h : memberDecodeInto c bs = some c') :
    memberSize c' ≤ memberSize c + bs.length := memberDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem memberSize_empty : memberSize memberEmpty = 0 := by
  simp [memberSize, memberEmpty, varSize, EtcdPb.lenSize, bytesRepSize]

theorem memberStrValid_empty : memberStrValid memberEmpty := by
  simp [memberStrValid, memberEmpty, utf8Valid]

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-zero `ID`, non-empty `name`
or true `isLearner` of `src` overwrites `c`'s, `src`'s elements appended, `src`'s unknown fields appended. -/
def memberMergeC (c src : MemberC) : MemberC :=
  ⟨if src.id = 0 then c.id else src.id, if src.name = [] then c.name else src.name,
   c.peerURLs ++ src.peerURLs, c.clientURLs ++ src.clientURLs, src.isLearner || c.isLearner, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Member{}`) holds exactly `src`. -/
theorem memberMergeC_empty (src : MemberC) : memberMergeC memberEmpty src = src := by
  rcases src with ⟨x, e, ks, ks2, b, u⟩
  simp only [memberMergeC, memberEmpty, List.nil_append, memberIte0, memberIteNil, Bool.or_false]

/-! ### A repeated `Member` field (`memberRep*`, as `LeaseLeasesResponse`'s `leaseStatusRep*`: the repeated `Member` fields of the Cluster responses) -/

/-- A repeated `Member` field numbered `num`: one record per element, in order. -/
def memberRepF (num : Nat) (ks : List MemberC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (memberEnc k))

/-- One element's record size. -/
def memberRecSize (k : MemberC) : Nat := 1 + varintSize (memberSize k) + memberSize k

/-- A repeated `Member` field's size (a small field number: a one-byte tag). -/
def memberRepSize (ks : List MemberC) : Nat := (ks.map memberRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def memberRec (num : Nat) (k : MemberC) : List w8 := Wire.tag num 2 ++ (varintEnc (memberSize k) ++ memberEnc k)

theorem encFields_memberRepF (num : Nat) (ks : List MemberC) :
    Wire.encFields (memberRepF num ks) = ks.flatMap (memberRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [memberRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      memberRec, memberEnc_length]

theorem memberRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : MemberC) : (memberRec num k).length = memberRecSize k := by
  simp [memberRec, memberRecSize, Wire.tag_length_small _ _ h, memberEnc_length, varintSize]
  omega

theorem flatMap_memberRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List MemberC) :
    (ks.flatMap (memberRec num)).length = memberRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, memberRec_length num h, memberRepSize, List.map_cons,
      List.sum_cons]

theorem memberRepSize_take_succ (ks : List MemberC) (j : Nat) (k : MemberC) (hk : ks[j]? = some k) :
    memberRepSize (ks.take (j + 1)) = memberRepSize (ks.take j) + memberRecSize k := by
  unfold memberRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_memberRec_take_succ (num : Nat) (ks : List MemberC) (j : Nat) (k : MemberC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (memberRec num) = (ks.take j).flatMap (memberRec num) ++ memberRec num k := by
  rw [List.take_succ, hk]
  simp

theorem memberRepSize_mem_le (ks : List MemberC) (k : MemberC) (hk : k ∈ ks) : memberRecSize k ≤ memberRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [memberRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem memberRepSize_append (ks : List MemberC) (k : MemberC) : memberRepSize (ks ++ [k]) = memberRepSize ks + memberRecSize k := by
  simp [memberRepSize]

theorem memberRecSize_of_mem_le (ks : List MemberC) (j : Nat) (k : MemberC) (hk : ks[j]? = some k) :
    memberRecSize k ≤ memberRepSize ks :=
  memberRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem memberRepSize_take_le (ks : List MemberC) (j : Nat) : memberRepSize (ks.take j) ≤ memberRepSize ks := by
  unfold memberRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

end EtcdPb
end EtcdGrove
end Perennial
