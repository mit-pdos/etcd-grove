/-
**The wire format of a `membershippb.Attributes`** (#37 IRR step 1, 2026-12-04; `etcdserverpb.Member`'s wire file
without `ID`, `clientURLs` and `isLearner`, its `name` field 1 and its `peerURLs` the repeated `client_urls`, field 2):
`name` (a proto3 `string`) and `client_urls` (a repeated `string`).

`api/membershippb/membership.proto` (proto3):
`string name = 1;  repeated string client_urls = 2;`

The strings, as `Member`'s: written as `bytes` records (the singular one iff non-empty, each element always), checked
valid UTF-8 on both sides (`attrsApplyK`'s `none`). So a content marshals iff its strings are valid UTF-8
(`attrsStrValid`), and the round trip `attrsDecodeC_enc` takes it. The decoded size is at most the bytes
(`attrsDecodeC_size`).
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

/-- **A `Attributes`'s wire content**: the scalars, the elements' bytes in order and the unknown
fields' bytes. -/
structure AttrsC where
  name : List w8
  clientUrls : List (List w8)
  uf : List w8

/-- **protobuf's size of a `Attributes`.** -/
def attrsSize (c : AttrsC) : Nat :=
  EtcdPb.lenSize c.name + bytesRepSize c.clientUrls + c.uf.length

def attrsRecs (c : AttrsC) : List (Nat × Wire.FVal) :=
  lenF 1 c.name ++ bytesRepF 2 c.clientUrls

/-- **The strings are valid UTF-8** (the `name` and every element): a content marshals iff they are. -/
def attrsStrValid (c : AttrsC) : Prop :=
  utf8Valid c.name = true ∧ (∀ s ∈ c.clientUrls, utf8Valid s = true)

/-- **The bytes protobuf-go writes for a `Attributes` holding `c`** (its elements valid UTF-8). -/
def attrsEnc (c : AttrsC) : List w8 := Wire.encode (attrsRecs c) c.uf

theorem attrsEnc_length (c : AttrsC) : (attrsEnc c).length = attrsSize c := by
  unfold attrsEnc attrsRecs attrsSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 2 (by decide)]
  rw [lenF_length 1 (by decide)]

/-- **`attrsEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem attrsEnc_unfold (c : AttrsC) :
    attrsEnc c =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
      c.clientUrls.flatMap (bytesRec 2) ++ c.uf := by
  have h2 : Wire.encFields (lenF 1 c.name) =
      (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) := by
    unfold lenF
    by_cases hd : c.name = []
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg hd]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold attrsEnc attrsRecs Wire.encode
  rw [Wire.encFields_append, h2, encFields_bytesRepF]

theorem attrsStrRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- A proto3 scalar's copy (a non-zero value overwrites the zero one): the value itself. -/
theorem attrsIte0 (x : w64) : (if x = 0 then (0 : w64) else x) = x := by
  split
  · rename_i h; exact h.symm
  · rfl

/-- A proto3 string's copy (a non-empty value overwrites the empty one): the value itself. -/
theorem attrsIteNil (e : List w8) : (if e = [] then ([] : List w8) else e) = e := by
  split
  · rename_i h; exact h.symm
  · rfl

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the string
overwritten, an element appended; a string or element only if valid UTF-8), or `none` where it is not UTF-8. -/
def attrsApplyK (c : AttrsC) (p : Nat × Wire.FVal) : Option AttrsC :=
  match p with
  | (1, .len bs) => if utf8Valid bs then some { c with name := bs } else none
  | (2, .len bs) => if utf8Valid bs then some { c with clientUrls := c.clientUrls ++ [bs] } else none
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def attrsFold (oc : Option AttrsC) (ks : List (Nat × Wire.FVal)) : Option AttrsC :=
  ks.foldl (fun oc p => oc.bind (attrsApplyK · p)) oc

/-- **`bs` decoded into a `Attributes` holding `c`** (merging), or `none` where it errs. -/
def attrsDecodeInto (c : AttrsC) (bs : List w8) : Option AttrsC :=
  (Wire.decode attrsSchema bs).bind fun p =>
    (attrsFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def attrsEmpty : AttrsC := ⟨[], [], []⟩

/-- **`proto.Unmarshal` into a `Attributes`.** -/
def attrsDecodeC (bs : List w8) : Option AttrsC := attrsDecodeInto attrsEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def attrsStep (c : AttrsC) (num wt : Nat) (bs : List w8) : Option (AttrsC × List w8) :=
  if Wire.known attrsSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (attrsApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem attrsFold_none (ks : List (Nat × Wire.FVal)) : attrsFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [attrsFold] using ih

theorem attrsApplyK_uf {c c' : AttrsC} {p : Nat × Wire.FVal}
    (h : attrsApplyK c p = some c') : c'.uf = c.uf := by
  unfold attrsApplyK at h
  split at h <;> (try split at h) <;> (first | (cases h; rfl) | cases h)

theorem attrsApplyK_setuf (c : AttrsC) (u : List w8) (p : Nat × Wire.FVal) :
    attrsApplyK { c with uf := u } p =
      (attrsApplyK c p).map fun c' => { c' with uf := u } := by
  unfold attrsApplyK
  split <;> (try split) <;> rfl

theorem attrsFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AttrsC) (u : List w8),
    attrsFold (some { c with uf := u }) ks =
      (attrsFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [attrsFold, List.foldl_cons, Option.bind_some]
    rw [attrsApplyK_setuf]
    cases h : attrsApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (attrsApplyK · p)) none ks = none :=
        attrsFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [attrsFold] at this
      exact this

theorem attrsDecodeInto_nil (c : AttrsC) : attrsDecodeInto c [] = some c := by
  simp [attrsDecodeInto, Wire.decode_nil, attrsFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem attrsDecodeInto_step (c : AttrsC) (bs : List w8) (hne : bs ≠ []) :
    attrsDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match attrsStep c num wt r with
          | none => none
          | some (c', r') => attrsDecodeInto c' r' := by
  unfold attrsDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold attrsStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : attrsApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode attrsSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, attrsFold, List.foldl_cons, ha]
            have := attrsFold_none p.1
            simp only [attrsFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode attrsSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, attrsFold, List.foldl_cons, ha]
            have hu := attrsApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (attrsApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode attrsSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [attrsFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : attrsFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def attrsUfValid (c : AttrsC) : Prop :=
  ufWire attrsSchema c.uf

theorem attrsRecs_ok (c : AttrsC) (hs : attrsSize c < 2 ^ 63) :
    ∀ p ∈ attrsRecs c, Wire.RecOk attrsSchema p := by
  intro p hp
  rcases c with ⟨e, ks, u⟩
  simp only [attrsRecs, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      have := length_le_lenSize e
      simp only [attrsSize] at hs
      exact ⟨by simp, by simp, by simp [Wire.known, attrsSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, attrsSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [attrsSize] at hs
    unfold bytesRecSize at this
    omega

theorem attrsFold_append (oc : Option AttrsC) (a b : List (Nat × Wire.FVal)) :
    attrsFold oc (a ++ b) = attrsFold (attrsFold oc a) b := by
  simp [attrsFold, List.foldl_append]

/-- The `clientUrls` elements' records, each valid UTF-8, appended in order. -/
theorem attrsFold_bytesRep2 (ks : List (List w8)) (he : ∀ s ∈ ks, utf8Valid s = true) :
    ∀ c : AttrsC, attrsFold (some c) (bytesRepF 2 ks) = some { c with clientUrls := c.clientUrls ++ ks } := by
  induction ks with
  | nil => intro c; simp [attrsFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have hk : utf8Valid k = true := he k (List.mem_cons_self ..)
    have := ih (fun s hs => he s (List.mem_cons_of_mem _ hs)) { c with clientUrls := c.clientUrls ++ [k] }
    simp only [attrsFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      attrsApplyK, hk, ↓reduceIte] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `Attributes`'s encoding back to it**, its strings valid UTF-8. -/
theorem attrsDecodeC_enc (c : AttrsC) (hu : attrsUfValid c)
    (he : attrsStrValid c) (hs : attrsSize c < 2 ^ 63) :
    attrsDecodeC (attrsEnc c) = some c := by
  have hu0 := hu
  rw [attrsDecodeC, attrsDecodeInto, attrsEnc,
    Wire.decode_encode (attrsRecs_ok c hs) hu0]
  rcases c with ⟨e, ks, u⟩
  obtain ⟨he2, he3⟩ := he
  simp only at he2 he3
  simp only [Option.bind_some, attrsRecs, attrsFold_append]
  have e2 : ∀ c0 : AttrsC, attrsFold (some c0) (lenF 1 e) =
      some { c0 with name := if e = [] then c0.name else e } := by
    intro c0
    unfold lenF
    by_cases hd : e = []
    · subst hd; simp [attrsFold]
    · simp only [hd, ite_false, attrsFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        attrsApplyK, he2, ite_true]
  rw [e2, attrsFold_bytesRep2 ks he3]
  have hn := attrsIteNil e
  simp only [Option.map_some, attrsEmpty, List.nil_append, hn]

theorem attrsStep_drop {c c' : AttrsC} {num wt : Nat} {bs r : List w8}
    (h : attrsStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold attrsStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : attrsApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_attrs (num wt : Nat) :
    Wire.known attrsSchema num wt = true ↔
      (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, attrsSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem attrsStep_len (c : AttrsC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    attrsStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (attrsApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold attrsStep
  have : Wire.known attrsSchema num 2 = true := (known_attrs num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem attrsStep_unknown (c : AttrsC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    attrsStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold attrsStep
  have : Wire.known attrsSchema num wt = false := by
    cases hk : Wire.known attrsSchema num wt
    · rfl
    · exact absurd ((known_attrs num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem attrsStep_size {c c1 : AttrsC} {num wt : Nat} {r r1 : List w8}
    (h : attrsStep c num wt r = some (c1, r1)) :
    attrsSize c1 + r1.length ≤ attrsSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [attrsStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [attrsApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [attrsSize, List.length_drop]
            omega
          · simp at h
        all_goals
          simp only [attrsApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [attrsSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
            omega
          · simp at h
  · rw [attrsStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [attrsSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem attrsDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AttrsC), bs.length ≤ n →
    attrsDecodeInto c bs = some c' → attrsSize c' ≤ attrsSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [attrsDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [attrsDecodeInto_nil] at h
      cases h; simp
    rw [attrsDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : attrsStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := attrsStep_size hst
        have hsuf := (attrsStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `Attributes` is no bigger than its bytes.** -/
theorem attrsDecodeC_size {bs : List w8} {c : AttrsC} (h : attrsDecodeC bs = some c) :
    attrsSize c ≤ bs.length := by
  have := attrsDecodeInto_size bs.length bs attrsEmpty c (Nat.le_refl _) h
  simpa [attrsSize, attrsEmpty, varSize, bytesRepSize, EtcdPb.lenSize] using this

theorem attrsApplyK_valid {c c1 : AttrsC} {p : Nat × Wire.FVal}
    (hc : attrsStrValid c) (h : attrsApplyK c p = some c1) : attrsStrValid c1 := by
  unfold attrsStrValid at hc ⊢
  obtain ⟨h2, h3⟩ := hc
  unfold attrsApplyK at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, h3⟩
    · cases h
  · split at h
    · cases h
      refine ⟨h2, ?_⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h3 s hs
      · rw [List.mem_singleton.1 hs]; assumption
    · cases h
  · cases h; exact ⟨h2, h3⟩

theorem attrsFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AttrsC),
    attrsStrValid c → attrsFold (some c) ks = some c' → attrsStrValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [attrsFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [attrsFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : attrsApplyK c p with
    | none =>
      rw [h1] at h
      have := attrsFold_none ks
      simp only [attrsFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (attrsApplyK_valid hc h1) h

/-- **The decoded content's unknown fields are as the decoder leaves them**, and its strings are UTF-8. -/
theorem attrsDecodeC_valid {bs : List w8} {c : AttrsC} (h : attrsDecodeC bs = some c) :
    attrsUfValid c ∧ attrsStrValid c := by
  unfold attrsDecodeC attrsDecodeInto at h
  cases hd : Wire.decode attrsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : attrsFold (some attrsEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := attrsFold_valid p.1 attrsEmpty c'
        (by simp [attrsStrValid, attrsEmpty, utf8Valid]) hf
      refine ⟨?_, hv⟩
      simpa [attrsEmpty, attrsUfValid] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## A singular `Attributes` field decoded into (`ClusterMemberAttrSetRequest`'s `member_attributes`) -/

/-- **Bytes decoded into a `Attributes` keep its unknown fields valid.** -/
theorem attrsDecodeInto_uf {bs : List w8} {c c' : AttrsC} (hc : ufWire attrsSchema c.uf)
    (h : attrsDecodeInto c bs = some c') : ufWire attrsSchema c'.uf := by
  unfold attrsDecodeInto at h
  cases hd : Wire.decode attrsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : attrsFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

/-- **Bytes decoded into a `Attributes` keep its strings valid UTF-8.** -/
theorem attrsDecodeInto_valid {bs : List w8} {c c' : AttrsC} (hc : attrsStrValid c)
    (h : attrsDecodeInto c bs = some c') : attrsStrValid c' := by
  unfold attrsDecodeInto at h
  cases hd : Wire.decode attrsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : attrsFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      exact attrsFold_valid p.1 c c1 hc hf

theorem attrsDecodeInto_size' {c c' : AttrsC} {bs : List w8} (h : attrsDecodeInto c bs = some c') :
    attrsSize c' ≤ attrsSize c + bs.length := attrsDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem attrsSize_empty : attrsSize attrsEmpty = 0 := by
  simp [attrsSize, attrsEmpty, varSize, EtcdPb.lenSize, bytesRepSize]

theorem attrsStrValid_empty : attrsStrValid attrsEmpty := by
  simp [attrsStrValid, attrsEmpty, utf8Valid]

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): a non-empty `name` of `src`
overwrites `c`'s, `src`'s elements appended, `src`'s unknown fields appended. -/
def attrsMergeC (c src : AttrsC) : AttrsC :=
  ⟨if src.name = [] then c.name else src.name, c.clientUrls ++ src.clientUrls, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Attributes{}`) holds exactly `src`. -/
theorem attrsMergeC_empty (src : AttrsC) : attrsMergeC attrsEmpty src = src := by
  rcases src with ⟨e, ks, u⟩
  simp only [attrsMergeC, attrsEmpty, List.nil_append, attrsIteNil]

end EtcdPb
end EtcdGrove
end Perennial
