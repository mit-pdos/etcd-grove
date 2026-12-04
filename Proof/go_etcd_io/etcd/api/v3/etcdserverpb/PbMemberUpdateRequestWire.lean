/-
**The wire format of an `etcdserverpb.MemberUpdateRequest`** (#37 S4.3 batch H, 2026-12-04, pb37-h-s43m;
QuePaxa's `PbDecisions_DecidedSlotWire.lean` without its second `int64`): `ID`, `peerURLs`.

`api/etcdserverpb/rpc.proto` (proto3): `uint64 ID = 1; repeated string peerURLs = 2;`.

A `uint64` is written iff non-zero (its tag and varint); the repeated string element by element, each
UTF-8-checked on both sides (QuePaxa's `PbDecideRequestWire.lean`). So a content marshals iff every element is
valid UTF-8, and the round trip `memberUpdReqDecodeC_enc` takes it.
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

/-- **A `MemberUpdateRequest`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure MemberUpdReqC where
  id : w64
  peerURLs : List (List w8)
  uf : List w8

/-- **protobuf's size of a `MemberUpdateRequest`.** -/
def memberUpdReqSize (c : MemberUpdReqC) : Nat :=
  varSize c.id + bytesRepSize c.peerURLs + c.uf.length

def memberUpdReqRecs (c : MemberUpdReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.id) ++ bytesRepF 2 c.peerURLs

/-- **The bytes protobuf-go writes for a `MemberUpdateRequest` holding `c`** (its elements valid UTF-8). -/
def memberUpdReqEnc (c : MemberUpdReqC) : List w8 := Wire.encode (memberUpdReqRecs c) c.uf

theorem memberUpdReqEnc_length (c : MemberUpdReqC) : (memberUpdReqEnc c).length = memberUpdReqSize c := by
  unfold memberUpdReqEnc memberUpdReqRecs memberUpdReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 2 (by decide)]
  rw [varF_length_w64 1 (by decide)]

/-- **`memberUpdReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem memberUpdReqEnc_unfold (c : MemberUpdReqC) :
    memberUpdReqEnc c =
      (if c.id = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.id)) ++
      c.peerURLs.flatMap (bytesRec 2) ++ c.uf := by
  unfold memberUpdReqEnc memberUpdReqRecs Wire.encode
  rw [Wire.encFields_append, encFields_varF_w64, encFields_bytesRepF]

theorem memberUpdReqRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- A proto3 scalar's copy (a non-zero value overwrites the zero one): the value itself. -/
theorem memberUpdReqIte0 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  split
  · rename_i h; exact h.symm
  · rfl

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: a scalar overwritten, an element
appended if valid UTF-8), or `none` where it is not UTF-8. -/
def memberUpdReqApplyK (c : MemberUpdReqC) (p : Nat × Wire.FVal) : Option MemberUpdReqC :=
  match p with
  | (1, .varint n) => some { c with id := BitVec.ofNat 64 n }
  | (2, .len bs) => if utf8Valid bs then some { c with peerURLs := c.peerURLs ++ [bs] } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def memberUpdReqFold (oc : Option MemberUpdReqC) (ks : List (Nat × Wire.FVal)) : Option MemberUpdReqC :=
  ks.foldl (fun oc p => oc.bind (memberUpdReqApplyK · p)) oc

/-- **`bs` decoded into a `MemberUpdateRequest` holding `c`** (merging), or `none` where it errs. -/
def memberUpdReqDecodeInto (c : MemberUpdReqC) (bs : List w8) : Option MemberUpdReqC :=
  (Wire.decode memberUpdReqSchema bs).bind fun p =>
    (memberUpdReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def memberUpdReqEmpty : MemberUpdReqC := ⟨0, [], []⟩

/-- **`proto.Unmarshal` into a `MemberUpdateRequest`.** -/
def memberUpdReqDecodeC (bs : List w8) : Option MemberUpdReqC := memberUpdReqDecodeInto memberUpdReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def memberUpdReqStep (c : MemberUpdReqC) (num wt : Nat) (bs : List w8) : Option (MemberUpdReqC × List w8) :=
  if Wire.known memberUpdReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (memberUpdReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem memberUpdReqFold_none (ks : List (Nat × Wire.FVal)) : memberUpdReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [memberUpdReqFold] using ih

theorem memberUpdReqApplyK_uf {c c' : MemberUpdReqC} {p : Nat × Wire.FVal}
    (h : memberUpdReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold memberUpdReqApplyK at h
  split at h <;> (try split at h) <;> (first | (cases h; rfl) | cases h)

theorem memberUpdReqApplyK_setuf (c : MemberUpdReqC) (u : List w8) (p : Nat × Wire.FVal) :
    memberUpdReqApplyK { c with uf := u } p =
      (memberUpdReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold memberUpdReqApplyK
  split <;> (try split) <;> rfl

theorem memberUpdReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : MemberUpdReqC) (u : List w8),
    memberUpdReqFold (some { c with uf := u }) ks =
      (memberUpdReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [memberUpdReqFold, List.foldl_cons, Option.bind_some]
    rw [memberUpdReqApplyK_setuf]
    cases h : memberUpdReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (memberUpdReqApplyK · p)) none ks = none :=
        memberUpdReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [memberUpdReqFold] at this
      exact this

theorem memberUpdReqDecodeInto_nil (c : MemberUpdReqC) : memberUpdReqDecodeInto c [] = some c := by
  simp [memberUpdReqDecodeInto, Wire.decode_nil, memberUpdReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem memberUpdReqDecodeInto_step (c : MemberUpdReqC) (bs : List w8) (hne : bs ≠ []) :
    memberUpdReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match memberUpdReqStep c num wt r with
          | none => none
          | some (c', r') => memberUpdReqDecodeInto c' r' := by
  unfold memberUpdReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold memberUpdReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : memberUpdReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode memberUpdReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberUpdReqFold, List.foldl_cons, ha]
            have := memberUpdReqFold_none p.1
            simp only [memberUpdReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode memberUpdReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberUpdReqFold, List.foldl_cons, ha]
            have hu := memberUpdReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (memberUpdReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode memberUpdReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [memberUpdReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : memberUpdReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def memberUpdReqUfValid (c : MemberUpdReqC) : Prop :=
  ufWire memberUpdReqSchema c.uf

theorem memberUpdReqRecs_ok (c : MemberUpdReqC) (hs : memberUpdReqSize c < 2 ^ 63) :
    ∀ p ∈ memberUpdReqRecs c, Wire.RecOk memberUpdReqSchema p := by
  intro p hp
  rcases c with ⟨x, ks, u⟩
  simp only [memberUpdReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, memberUpdReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberUpdReqSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [memberUpdReqSize] at hs
    unfold bytesRecSize at this
    omega

theorem memberUpdReqFold_append (oc : Option MemberUpdReqC) (a b : List (Nat × Wire.FVal)) :
    memberUpdReqFold oc (a ++ b) = memberUpdReqFold (memberUpdReqFold oc a) b := by
  simp [memberUpdReqFold, List.foldl_append]

/-- The elements' records, each valid UTF-8, appended in order. -/
theorem memberUpdReqFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : MemberUpdReqC, memberUpdReqFold (some c) (bytesRepF 2 ks) = some { c with peerURLs := c.peerURLs ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberUpdReqFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with peerURLs := c.peerURLs ++ [k] }
    simp only [memberUpdReqFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberUpdReqApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `MemberUpdateRequest`'s encoding back to it**, its elements valid UTF-8. -/
theorem memberUpdReqDecodeC_enc (c : MemberUpdReqC) (hu : memberUpdReqUfValid c)
    (he : ∀ s ∈ c.peerURLs, utf8Valid s = true) (hs : memberUpdReqSize c < 2 ^ 63) :
    memberUpdReqDecodeC (memberUpdReqEnc c) = some c := by
  have hu0 := hu
  rw [memberUpdReqDecodeC, memberUpdReqDecodeInto, memberUpdReqEnc,
    Wire.decode_encode (memberUpdReqRecs_ok c hs) hu0]
  rcases c with ⟨x, ks, u⟩
  simp only at he
  simp only [Option.bind_some, memberUpdReqRecs, memberUpdReqFold_append]
  have e1 : ∀ c0 : MemberUpdReqC, memberUpdReqFold (some c0) (varF 1 (uint.nat x)) =
      some { c0 with id := if x = 0 then c0.id else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [memberUpdReqFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, memberUpdReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        memberUpdReqApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, memberUpdReqFold_bytesRep ks he]
  simp only [Option.map_some, memberUpdReqEmpty, List.nil_append, memberUpdReqIte0]

theorem memberUpdReqStep_drop {c c' : MemberUpdReqC} {num wt : Nat} {bs r : List w8}
    (h : memberUpdReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold memberUpdReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : memberUpdReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_memberUpdReq (num wt : Nat) :
    Wire.known memberUpdReqSchema num wt = true ↔ (num = 2 ∧ wt = 2) ∨ (num = 1 ∧ wt = 0) := by
  simp only [Wire.known, memberUpdReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem memberUpdReqStep_len (c : MemberUpdReqC) (num : Nat) (hn : num = 2) (bs : List w8) :
    memberUpdReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (memberUpdReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold memberUpdReqStep
  have : Wire.known memberUpdReqSchema num 2 = true := (known_memberUpdReq num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem memberUpdReqStep_var (c : MemberUpdReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    memberUpdReqStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (memberUpdReqApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold memberUpdReqStep
  have : Wire.known memberUpdReqSchema num 0 = true := (known_memberUpdReq num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem memberUpdReqStep_unknown (c : MemberUpdReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 2 ∧ wt = 2) ∨ (num = 1 ∧ wt = 0))) :
    memberUpdReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold memberUpdReqStep
  have : Wire.known memberUpdReqSchema num wt = false := by
    cases hk : Wire.known memberUpdReqSchema num wt
    · rfl
    · exact absurd ((known_memberUpdReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem memberUpdReqStep_size {c c1 : MemberUpdReqC} {num wt : Nat} {r r1 : List w8}
    (h : memberUpdReqStep c num wt r = some (c1, r1)) :
    memberUpdReqSize c1 + r1.length ≤ memberUpdReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 2 ∧ wt = 2) ∨ (num = 1 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [memberUpdReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [memberUpdReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [memberUpdReqSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
          omega
        · simp at h
    · rw [memberUpdReqStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        subst hn
        simp only [memberUpdReqApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [memberUpdReqSize]
        (repeat' split) <;> omega
  · rw [memberUpdReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [memberUpdReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem memberUpdReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : MemberUpdReqC), bs.length ≤ n →
    memberUpdReqDecodeInto c bs = some c' → memberUpdReqSize c' ≤ memberUpdReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [memberUpdReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [memberUpdReqDecodeInto_nil] at h
      cases h; simp
    rw [memberUpdReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : memberUpdReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := memberUpdReqStep_size hst
        have hsuf := (memberUpdReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `MemberUpdateRequest` is no bigger than its bytes.** -/
theorem memberUpdReqDecodeC_size {bs : List w8} {c : MemberUpdReqC} (h : memberUpdReqDecodeC bs = some c) :
    memberUpdReqSize c ≤ bs.length := by
  have := memberUpdReqDecodeInto_size bs.length bs memberUpdReqEmpty c (Nat.le_refl _) h
  simpa [memberUpdReqSize, memberUpdReqEmpty, varSize, bytesRepSize] using this

/-- Every element is UTF-8. -/
def memberUpdReqSubValid (c : MemberUpdReqC) : Prop := ∀ s ∈ c.peerURLs, utf8Valid s = true

theorem memberUpdReqApplyK_valid {c c1 : MemberUpdReqC} {p : Nat × Wire.FVal}
    (hc : memberUpdReqSubValid c) (h : memberUpdReqApplyK c p = some c1) : memberUpdReqSubValid c1 := by
  unfold memberUpdReqApplyK at h
  split at h
  · cases h; exact hc
  · split at h
    · cases h
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hc s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact hc

theorem memberUpdReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberUpdReqC),
    memberUpdReqSubValid c → memberUpdReqFold (some c) ks = some c' → memberUpdReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [memberUpdReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [memberUpdReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberUpdReqApplyK c p with
    | none =>
      rw [h1] at h
      have := memberUpdReqFold_none ks
      simp only [memberUpdReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (memberUpdReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its elements are UTF-8. -/
theorem memberUpdReqDecodeC_valid {bs : List w8} {c : MemberUpdReqC} (h : memberUpdReqDecodeC bs = some c) :
    memberUpdReqUfValid c ∧ ∀ s ∈ c.peerURLs, utf8Valid s = true := by
  unfold memberUpdReqDecodeC memberUpdReqDecodeInto at h
  cases hd : Wire.decode memberUpdReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberUpdReqFold (some memberUpdReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := memberUpdReqFold_valid p.1 memberUpdReqEmpty c'
        (by intro s hs; simp [memberUpdReqEmpty] at hs) hf
      refine ⟨?_, hv⟩
      simpa [memberUpdReqEmpty, memberUpdReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-zero scalar of `src`
overwrites `c`'s, `src`'s elements appended, `src`'s unknown fields appended. -/
def memberUpdReqMergeC (c src : MemberUpdReqC) : MemberUpdReqC :=
  ⟨if src.id = 0 then c.id else src.id, c.peerURLs ++ src.peerURLs,
   c.uf ++ src.uf⟩

/-- A clone (`src` merged into `MemberUpdateRequest{}`) holds exactly `src`. -/
theorem memberUpdReqMergeC_empty (src : MemberUpdReqC) : memberUpdReqMergeC memberUpdReqEmpty src = src := by
  rcases src with ⟨x, ks, u⟩
  simp only [memberUpdReqMergeC, memberUpdReqEmpty, List.nil_append, memberUpdReqIte0]

end EtcdPb
end EtcdGrove
end Perennial
