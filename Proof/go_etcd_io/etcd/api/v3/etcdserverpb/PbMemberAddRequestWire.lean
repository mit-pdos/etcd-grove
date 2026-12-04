/-
**The wire format of an `etcdserverpb.MemberAddRequest`** (#37 S4.3 batch H, 2026-12-04, pb37-h-s43m;
`PbMemberWire.lean` without its `ID`, `name` and `clientURLs`): `peerURLs`, `isLearner`.

`api/etcdserverpb/rpc.proto` (proto3): `repeated string peerURLs = 1; bool isLearner = 2;`.

The repeated string is written element by element, each UTF-8-checked on both sides (QuePaxa's
`PbDecideRequestWire.lean`); the `bool` iff true (its tag and `1`). So a content marshals iff every element is
valid UTF-8 (`memberAddReqStrValid`), and the round trip `memberAddReqDecodeC_enc` takes it.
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

/-- **A `MemberAddRequest`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure MemberAddReqC where
  peerURLs : List (List w8)
  isLearner : Bool
  uf : List w8

/-- **protobuf's size of a `MemberAddRequest`.** -/
def memberAddReqSize (c : MemberAddReqC) : Nat :=
  bytesRepSize c.peerURLs + (if c.isLearner then 2 else 0) + c.uf.length

def memberAddReqRecs (c : MemberAddReqC) : List (Nat × Wire.FVal) :=
  bytesRepF 1 c.peerURLs ++ boolF 2 c.isLearner

/-- **The strings are valid UTF-8** (every element): a content marshals iff they are. -/
def memberAddReqStrValid (c : MemberAddReqC) : Prop :=
  ∀ s ∈ c.peerURLs, utf8Valid s = true

/-- **The bytes protobuf-go writes for a `MemberAddRequest` holding `c`** (its elements valid UTF-8). -/
def memberAddReqEnc (c : MemberAddReqC) : List w8 := Wire.encode (memberAddReqRecs c) c.uf

theorem memberAddReqEnc_length (c : MemberAddReqC) : (memberAddReqEnc c).length = memberAddReqSize c := by
  unfold memberAddReqEnc memberAddReqRecs memberAddReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 1 (by decide)]
  rw [boolF_length 2 (by decide)]

/-- **`memberAddReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem memberAddReqEnc_unfold (c : MemberAddReqC) :
    memberAddReqEnc c =
      c.peerURLs.flatMap (bytesRec 1) ++
      (if c.isLearner then Wire.tag 2 0 ++ varintEnc 1 else []) ++ c.uf := by
  have h5 : Wire.encFields (boolF 2 c.isLearner) = (if c.isLearner then Wire.tag 2 0 ++ varintEnc 1 else []) := by
    unfold boolF
    cases c.isLearner <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold memberAddReqEnc memberAddReqRecs Wire.encode
  rw [Wire.encFields_append, encFields_bytesRepF, h5]

theorem memberAddReqRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the `bool` overwritten, an
element appended if valid UTF-8), or `none` where it is not UTF-8. -/
def memberAddReqApplyK (c : MemberAddReqC) (p : Nat × Wire.FVal) : Option MemberAddReqC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with peerURLs := c.peerURLs ++ [bs] } else none
  | (2, .varint n) => some { c with isLearner := decide (n ≠ 0) }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def memberAddReqFold (oc : Option MemberAddReqC) (ks : List (Nat × Wire.FVal)) : Option MemberAddReqC :=
  ks.foldl (fun oc p => oc.bind (memberAddReqApplyK · p)) oc

/-- **`bs` decoded into a `MemberAddRequest` holding `c`** (merging), or `none` where it errs. -/
def memberAddReqDecodeInto (c : MemberAddReqC) (bs : List w8) : Option MemberAddReqC :=
  (Wire.decode memberAddReqSchema bs).bind fun p =>
    (memberAddReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def memberAddReqEmpty : MemberAddReqC := ⟨[], false, []⟩

/-- **`proto.Unmarshal` into a `MemberAddRequest`.** -/
def memberAddReqDecodeC (bs : List w8) : Option MemberAddReqC := memberAddReqDecodeInto memberAddReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def memberAddReqStep (c : MemberAddReqC) (num wt : Nat) (bs : List w8) : Option (MemberAddReqC × List w8) :=
  if Wire.known memberAddReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (memberAddReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem memberAddReqFold_none (ks : List (Nat × Wire.FVal)) : memberAddReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [memberAddReqFold] using ih

theorem memberAddReqApplyK_uf {c c' : MemberAddReqC} {p : Nat × Wire.FVal}
    (h : memberAddReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold memberAddReqApplyK at h
  split at h <;> (try split at h) <;> (first | (cases h; rfl) | cases h)

theorem memberAddReqApplyK_setuf (c : MemberAddReqC) (u : List w8) (p : Nat × Wire.FVal) :
    memberAddReqApplyK { c with uf := u } p =
      (memberAddReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold memberAddReqApplyK
  split <;> (try split) <;> rfl

theorem memberAddReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : MemberAddReqC) (u : List w8),
    memberAddReqFold (some { c with uf := u }) ks =
      (memberAddReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [memberAddReqFold, List.foldl_cons, Option.bind_some]
    rw [memberAddReqApplyK_setuf]
    cases h : memberAddReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (memberAddReqApplyK · p)) none ks = none :=
        memberAddReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [memberAddReqFold] at this
      exact this

theorem memberAddReqDecodeInto_nil (c : MemberAddReqC) : memberAddReqDecodeInto c [] = some c := by
  simp [memberAddReqDecodeInto, Wire.decode_nil, memberAddReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem memberAddReqDecodeInto_step (c : MemberAddReqC) (bs : List w8) (hne : bs ≠ []) :
    memberAddReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match memberAddReqStep c num wt r with
          | none => none
          | some (c', r') => memberAddReqDecodeInto c' r' := by
  unfold memberAddReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold memberAddReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : memberAddReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode memberAddReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberAddReqFold, List.foldl_cons, ha]
            have := memberAddReqFold_none p.1
            simp only [memberAddReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode memberAddReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, memberAddReqFold, List.foldl_cons, ha]
            have hu := memberAddReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (memberAddReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode memberAddReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [memberAddReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : memberAddReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def memberAddReqUfValid (c : MemberAddReqC) : Prop :=
  ufWire memberAddReqSchema c.uf

theorem memberAddReqRecs_ok (c : MemberAddReqC) (hs : memberAddReqSize c < 2 ^ 63) :
    ∀ p ∈ memberAddReqRecs c, Wire.RecOk memberAddReqSchema p := by
  intro p hp
  rcases c with ⟨ks, b, u⟩
  simp only [memberAddReqRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, memberAddReqSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [memberAddReqSize] at hs
    unfold bytesRecSize at this
    omega
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, memberAddReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp

theorem memberAddReqFold_append (oc : Option MemberAddReqC) (a b : List (Nat × Wire.FVal)) :
    memberAddReqFold oc (a ++ b) = memberAddReqFold (memberAddReqFold oc a) b := by
  simp [memberAddReqFold, List.foldl_append]

/-- The `peerURLs` elements' records, each valid UTF-8, appended in order. -/
theorem memberAddReqFold_bytesRep (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : MemberAddReqC, memberAddReqFold (some c) (bytesRepF 1 ks) = some { c with peerURLs := c.peerURLs ++ ks } := by
  induction ks with
  | nil => intro c; simp [memberAddReqFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with peerURLs := c.peerURLs ++ [k] }
    simp only [memberAddReqFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      memberAddReqApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `MemberAddRequest`'s encoding back to it**, its strings valid UTF-8. -/
theorem memberAddReqDecodeC_enc (c : MemberAddReqC) (hu : memberAddReqUfValid c)
    (he : memberAddReqStrValid c) (hs : memberAddReqSize c < 2 ^ 63) :
    memberAddReqDecodeC (memberAddReqEnc c) = some c := by
  have hu0 := hu
  rw [memberAddReqDecodeC, memberAddReqDecodeInto, memberAddReqEnc,
    Wire.decode_encode (memberAddReqRecs_ok c hs) hu0]
  rcases c with ⟨ks, b, u⟩
  unfold memberAddReqStrValid at he
  simp only at he
  simp only [Option.bind_some, memberAddReqRecs, memberAddReqFold_append]
  have e5 : ∀ c0 : MemberAddReqC, memberAddReqFold (some c0) (boolF 2 b) =
      some { c0 with isLearner := if b then true else c0.isLearner } := by
    intro c0
    unfold boolF
    cases b <;> simp [memberAddReqFold, memberAddReqApplyK]
  rw [memberAddReqFold_bytesRep ks he, e5]
  cases b <;> simp only [Option.map_some, memberAddReqEmpty, List.nil_append, Bool.false_eq_true,
    ite_false, ite_true]

theorem memberAddReqStep_drop {c c' : MemberAddReqC} {num wt : Nat} {bs r : List w8}
    (h : memberAddReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold memberAddReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : memberAddReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_memberAddReq (num wt : Nat) :
    Wire.known memberAddReqSchema num wt = true ↔ (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) := by
  simp only [Wire.known, memberAddReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem memberAddReqStep_len (c : MemberAddReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    memberAddReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (memberAddReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold memberAddReqStep
  have : Wire.known memberAddReqSchema num 2 = true := (known_memberAddReq num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem memberAddReqStep_var (c : MemberAddReqC) (num : Nat) (hn : num = 2) (bs : List w8) :
    memberAddReqStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (memberAddReqApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold memberAddReqStep
  have : Wire.known memberAddReqSchema num 0 = true := (known_memberAddReq num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem memberAddReqStep_unknown (c : MemberAddReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0))) :
    memberAddReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold memberAddReqStep
  have : Wire.known memberAddReqSchema num wt = false := by
    cases hk : Wire.known memberAddReqSchema num wt
    · rfl
    · exact absurd ((known_memberAddReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem memberAddReqStep_size {c c1 : MemberAddReqC} {num wt : Nat} {r r1 : List w8}
    (h : memberAddReqStep c num wt r = some (c1, r1)) :
    memberAddReqSize c1 + r1.length ≤ memberAddReqSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 2) ∨ (num = 2 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [memberAddReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        simp only [memberAddReqApplyK] at h
        split at h
        · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [memberAddReqSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
          omega
        · simp at h
    · rw [memberAddReqStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        subst hn
        simp only [memberAddReqApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [memberAddReqSize]
        (repeat' split) <;> omega
  · rw [memberAddReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [memberAddReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem memberAddReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : MemberAddReqC), bs.length ≤ n →
    memberAddReqDecodeInto c bs = some c' → memberAddReqSize c' ≤ memberAddReqSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [memberAddReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [memberAddReqDecodeInto_nil] at h
      cases h; simp
    rw [memberAddReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : memberAddReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := memberAddReqStep_size hst
        have hsuf := (memberAddReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `MemberAddRequest` is no bigger than its bytes.** -/
theorem memberAddReqDecodeC_size {bs : List w8} {c : MemberAddReqC} (h : memberAddReqDecodeC bs = some c) :
    memberAddReqSize c ≤ bs.length := by
  have := memberAddReqDecodeInto_size bs.length bs memberAddReqEmpty c (Nat.le_refl _) h
  simpa [memberAddReqSize, memberAddReqEmpty, varSize, bytesRepSize, EtcdPb.lenSize] using this

theorem memberAddReqApplyK_valid {c c1 : MemberAddReqC} {p : Nat × Wire.FVal}
    (hc : memberAddReqStrValid c) (h : memberAddReqApplyK c p = some c1) : memberAddReqStrValid c1 := by
  unfold memberAddReqStrValid at hc ⊢
  unfold memberAddReqApplyK at h
  split at h
  · split at h
    · cases h
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hc s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact hc
  · cases h; exact hc

theorem memberAddReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : MemberAddReqC),
    memberAddReqStrValid c → memberAddReqFold (some c) ks = some c' → memberAddReqStrValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [memberAddReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [memberAddReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : memberAddReqApplyK c p with
    | none =>
      rw [h1] at h
      have := memberAddReqFold_none ks
      simp only [memberAddReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (memberAddReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its strings are UTF-8. -/
theorem memberAddReqDecodeC_valid {bs : List w8} {c : MemberAddReqC} (h : memberAddReqDecodeC bs = some c) :
    memberAddReqUfValid c ∧ memberAddReqStrValid c := by
  unfold memberAddReqDecodeC memberAddReqDecodeInto at h
  cases hd : Wire.decode memberAddReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : memberAddReqFold (some memberAddReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := memberAddReqFold_valid p.1 memberAddReqEmpty c'
        (by simp [memberAddReqStrValid, memberAddReqEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [memberAddReqEmpty, memberAddReqUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a true `isLearner` of `src`
overwrites `c`'s, `src`'s elements appended, `src`'s unknown fields appended. -/
def memberAddReqMergeC (c src : MemberAddReqC) : MemberAddReqC :=
  ⟨c.peerURLs ++ src.peerURLs, src.isLearner || c.isLearner, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `MemberAddRequest{}`) holds exactly `src`. -/
theorem memberAddReqMergeC_empty (src : MemberAddReqC) : memberAddReqMergeC memberAddReqEmpty src = src := by
  rcases src with ⟨ks, b, u⟩
  simp only [memberAddReqMergeC, memberAddReqEmpty, List.nil_append, Bool.or_false]

end EtcdPb
end EtcdGrove
end Perennial
