/-
**The wire format of an `etcdserverpb.DeleteRangeResponse`** (#37 S4.3, 2026-12-03; by the S4.1 recipe, from
`PbCompactionResponseWire.lean` with a varint and a **repeated message field**): `header` (a `ResponseHeader`),
`deleted` (`int64`), `prev_kvs` (`repeated mvccpb.KeyValue`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  int64 deleted = 2;  repeated mvccpb.KeyValue prev_kvs = 3;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`prevKvs`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `DeleteRangeResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure DelRangeRespC where
  header : Option HdrC
  deleted : w64
  prevKvs : List KvC
  uf : List w8

/-! ### A repeated `KeyValue` field (`kvRep*`, shared with `RangeResponse`) -/

/-- A repeated `KeyValue` field numbered `num`: one record per element, in order. -/
def kvRepF (num : Nat) (ks : List KvC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (kvEnc k))

/-- One element's record size. -/
def kvRecSize (k : KvC) : Nat := 1 + varintSize (kvSize k) + kvSize k

/-- A repeated `KeyValue` field's size (a small field number: a one-byte tag). -/
def kvRepSize (ks : List KvC) : Nat := (ks.map kvRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def kvRec (num : Nat) (k : KvC) : List w8 := Wire.tag num 2 ++ (varintEnc (kvSize k) ++ kvEnc k)

theorem encFields_kvRepF (num : Nat) (ks : List KvC) :
    Wire.encFields (kvRepF num ks) = ks.flatMap (kvRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [kvRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      kvRec, kvEnc_length]

theorem kvRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : KvC) : (kvRec num k).length = kvRecSize k := by
  simp [kvRec, kvRecSize, Wire.tag_length_small _ _ h, kvEnc_length, varintSize]
  omega

theorem flatMap_kvRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List KvC) :
    (ks.flatMap (kvRec num)).length = kvRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, kvRec_length num h, kvRepSize, List.map_cons,
      List.sum_cons]

theorem kvRepSize_take_succ (ks : List KvC) (j : Nat) (k : KvC) (hk : ks[j]? = some k) :
    kvRepSize (ks.take (j + 1)) = kvRepSize (ks.take j) + kvRecSize k := by
  unfold kvRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_kvRec_take_succ (num : Nat) (ks : List KvC) (j : Nat) (k : KvC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (kvRec num) = (ks.take j).flatMap (kvRec num) ++ kvRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `DeleteRangeResponse`.** -/
def delRangeRespSize (c : DelRangeRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize c.deleted + kvRepSize c.prevKvs + c.uf.length

def delRangeRespRecs (c : DelRangeRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat c.deleted) ++ kvRepF 3 c.prevKvs

/-- **The bytes protobuf-go writes for a `DeleteRangeResponse` holding `c`.** -/
def delRangeRespEnc (c : DelRangeRespC) : List w8 := Wire.encode (delRangeRespRecs c) c.uf

theorem delRangeRespEnc_length (c : DelRangeRespC) : (delRangeRespEnc c).length = delRangeRespSize c := by
  unfold delRangeRespEnc delRangeRespRecs delRangeRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_kvRepF,
    flatMap_kvRec_length 3 (by decide)]
  rw [varF_length 2 (by decide)]
  have hx : (uint.nat c.deleted = 0) ↔ c.deleted = 0 := uint_nat_eq_zero c.deleted
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]
  unfold varSize
  by_cases hd : c.deleted = 0
  · simp [hd]
  · simp only [hd, show ¬ uint.nat c.deleted = 0 from fun h => hd (hx.1 h), ite_false]

/-- **`delRangeRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem delRangeRespEnc_unfold (c : DelRangeRespC) :
    delRangeRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.deleted = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.deleted)) ++
      c.prevKvs.flatMap (kvRec 3) ++ c.uf := by
  have hx : (uint.nat c.deleted = 0) ↔ c.deleted = 0 := uint_nat_eq_zero c.deleted
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h2 : Wire.encFields (varF 2 (uint.nat c.deleted)) =
      (if c.deleted = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.deleted)) := by
    unfold varF
    by_cases hd : c.deleted = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat c.deleted = 0 from fun h => hd (hx.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold delRangeRespEnc delRangeRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, h1, h2, encFields_kvRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def delRangeRespApplyK (c : DelRangeRespC) (p : Nat × Wire.FVal) : Option DelRangeRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with deleted := BitVec.ofNat 64 n }
  | (3, .len bs) => (kvDecodeInto kvEmpty bs).map fun k => { c with prevKvs := c.prevKvs ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def delRangeRespFold (oc : Option DelRangeRespC) (ks : List (Nat × Wire.FVal)) : Option DelRangeRespC :=
  ks.foldl (fun oc p => oc.bind (delRangeRespApplyK · p)) oc

/-- **`bs` decoded into a `DeleteRangeResponse` holding `c`** (merging), or `none` where it errs. -/
def delRangeRespDecodeInto (c : DelRangeRespC) (bs : List w8) : Option DelRangeRespC :=
  (Wire.decode delRangeRespSchema bs).bind fun p =>
    (delRangeRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def delRangeRespEmpty : DelRangeRespC := ⟨none, 0, [], []⟩

/-- **`proto.Unmarshal` into a `DeleteRangeResponse`.** -/
def delRangeRespDecodeC (bs : List w8) : Option DelRangeRespC := delRangeRespDecodeInto delRangeRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def delRangeRespStep (c : DelRangeRespC) (num wt : Nat) (bs : List w8) : Option (DelRangeRespC × List w8) :=
  if Wire.known delRangeRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (delRangeRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem delRangeRespFold_none (ks : List (Nat × Wire.FVal)) : delRangeRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [delRangeRespFold] using ih

theorem delRangeRespApplyK_uf {c c' : DelRangeRespC} {p : Nat × Wire.FVal} (h : delRangeRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold delRangeRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem delRangeRespApplyK_setuf (c : DelRangeRespC) (u : List w8) (p : Nat × Wire.FVal) :
    delRangeRespApplyK { c with uf := u } p = (delRangeRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold delRangeRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · cases kvDecodeInto _ _ <;> rfl
  · rfl

theorem delRangeRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : DelRangeRespC) (u : List w8),
    delRangeRespFold (some { c with uf := u }) ks = (delRangeRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [delRangeRespFold, List.foldl_cons, Option.bind_some]
    rw [delRangeRespApplyK_setuf]
    cases h : delRangeRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (delRangeRespApplyK · p)) none ks = none := delRangeRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [delRangeRespFold] at this
      exact this

theorem delRangeRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DelRangeRespC),
    delRangeRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [delRangeRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [delRangeRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : delRangeRespApplyK c p with
    | none =>
      rw [h1] at h
      have := delRangeRespFold_none ks
      simp only [delRangeRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, delRangeRespApplyK_uf h1]

theorem delRangeRespDecodeInto_nil (c : DelRangeRespC) : delRangeRespDecodeInto c [] = some c := by
  simp [delRangeRespDecodeInto, Wire.decode_nil, delRangeRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem delRangeRespDecodeInto_step (c : DelRangeRespC) (bs : List w8) (hne : bs ≠ []) :
    delRangeRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match delRangeRespStep c num wt r with
          | none => none
          | some (c', r') => delRangeRespDecodeInto c' r' := by
  unfold delRangeRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold delRangeRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : delRangeRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode delRangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, delRangeRespFold, List.foldl_cons, ha]
            have := delRangeRespFold_none p.1
            simp only [delRangeRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode delRangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, delRangeRespFold, List.foldl_cons, ha]
            have hu := delRangeRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (delRangeRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode delRangeRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [delRangeRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : delRangeRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def delRangeRespUfValid (c : DelRangeRespC) : Prop :=
  ufWire delRangeRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.prevKvs, ufWire kvSchema k.uf)

theorem kvRepSize_mem_le (ks : List KvC) (k : KvC) (hk : k ∈ ks) : kvRecSize k ≤ kvRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [kvRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem delRangeRespRecs_ok (c : DelRangeRespC) (hs : delRangeRespSize c < 2 ^ 63) :
    ∀ p ∈ delRangeRespRecs c, Wire.RecOk delRangeRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, ks, u⟩
  simp only [delRangeRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, delRangeRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [delRangeRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, delRangeRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [kvRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, delRangeRespSchema, Wire.FVal.wt], ?_⟩
    show (kvEnc k).length < 2 ^ 64
    rw [kvEnc_length]
    have := kvRepSize_mem_le ks k hk
    simp only [delRangeRespSize] at hs
    unfold kvRecSize at this
    omega

theorem delRangeRespFold_append (oc : Option DelRangeRespC) (a b : List (Nat × Wire.FVal)) :
    delRangeRespFold oc (a ++ b) = delRangeRespFold (delRangeRespFold oc a) b := by
  simp [delRangeRespFold, List.foldl_append]

theorem delRangeRespFold_kvRep (ks : List KvC) (hk : ∀ k ∈ ks, kvDecodeInto kvEmpty (kvEnc k) = some k) :
    ∀ c : DelRangeRespC, delRangeRespFold (some c) (kvRepF 3 ks) = some { c with prevKvs := c.prevKvs ++ ks } := by
  induction ks with
  | nil => intro c; simp [delRangeRespFold, kvRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with prevKvs := c.prevKvs ++ [k] }
    simp only [delRangeRespFold, kvRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      delRangeRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `DeleteRangeResponse`'s encoding back to it.** -/
theorem delRangeRespDecodeC_enc (c : DelRangeRespC) (hu : delRangeRespUfValid c) (hs : delRangeRespSize c < 2 ^ 63) :
    delRangeRespDecodeC (delRangeRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [delRangeRespDecodeC, delRangeRespDecodeInto, delRangeRespEnc,
    Wire.decode_encode (delRangeRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.prevKvs, kvDecodeInto kvEmpty (kvEnc k) = some k := by
    intro k hk
    have := kvRepSize_mem_le c.prevKvs k hk
    simp only [delRangeRespSize] at hs
    unfold kvRecSize at this
    exact kvDecodeInto_enc k (hu2 k hk) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
  rcases c with ⟨h, x, ks, u⟩
  simp only [Option.bind_some, delRangeRespRecs, delRangeRespFold_append]
  have e1 : delRangeRespFold (some delRangeRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { delRangeRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [delRangeRespFold, delRangeRespApplyK, delRangeRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : DelRangeRespC, delRangeRespFold (some c0) (varF 2 (uint.nat x)) =
      some { c0 with deleted := if x = 0 then c0.deleted else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [delRangeRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, delRangeRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        delRangeRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2, delRangeRespFold_kvRep ks hks]
  simp only [Option.map_some, Option.some.injEq, delRangeRespEmpty, List.nil_append]
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, ite_false]

theorem delRangeRespStep_drop {c c' : DelRangeRespC} {num wt : Nat} {bs r : List w8}
    (h : delRangeRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold delRangeRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : delRangeRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_delRangeResp (num wt : Nat) :
    Wire.known delRangeRespSchema num wt = true ↔ ((num = 1 ∨ num = 3) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0) := by
  simp only [Wire.known, delRangeRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem delRangeRespStep_len (c : DelRangeRespC) (num : Nat) (hn : num = 1 ∨ num = 3) (bs : List w8) :
    delRangeRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (delRangeRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold delRangeRespStep
  have : Wire.known delRangeRespSchema num 2 = true := (known_delRangeResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem delRangeRespStep_var (c : DelRangeRespC) (bs : List w8) :
    delRangeRespStep c 2 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with deleted := BitVec.ofNat 64 p.1 }, p.2) := by
  unfold delRangeRespStep
  have : Wire.known delRangeRespSchema 2 0 = true := (known_delRangeResp 2 0).2 (Or.inr ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem delRangeRespStep_unknown (c : DelRangeRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 3) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0))) :
    delRangeRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold delRangeRespStep
  have : Wire.known delRangeRespSchema num wt = false := by
    cases hk : Wire.known delRangeRespSchema num wt
    · rfl
    · exact absurd ((known_delRangeResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoding at a depth (`PbModelDecode(b, depth)` at every depth)

The generated `PbModelDecodeField` decodes a sub-message's bytes by its `PbModelDecode` at `depth - 1`, which fails at
depth 0 (`ResponseHeader`'s and `KeyValue`'s specs): at depth 1 a sub-message's record fails. `delRangeRespDecodeD d` is
`PbModelDecode(b, d)` (`none` at 0), `delRangeRespStepD d` `PbModelDecodeField` at `d + 1`; from depth 2 on they are the
depth-free `delRangeRespDecodeInto`, `delRangeRespStep` (`delRangeRespDecodeD_succ_succ`, `delRangeRespStepD_succ`). -/

/-- **A known record merged at depth `d`** (`PbModelDecodeField` at `d + 1`): a sub-message's record fails at
`d = 0` (its `PbModelDecode` at depth 0); otherwise `delRangeRespApplyK`. -/
def delRangeRespApplyKD (d : Nat) (c : DelRangeRespC) (p : Nat × Wire.FVal) : Option DelRangeRespC :=
  match p with
  | (1, .len _) | (3, .len _) => if d = 0 then none else delRangeRespApplyK c p
  | _ => delRangeRespApplyK c p

def delRangeRespFoldD (d : Nat) (oc : Option DelRangeRespC) (ks : List (Nat × Wire.FVal)) : Option DelRangeRespC :=
  ks.foldl (fun oc p => oc.bind (delRangeRespApplyKD d · p)) oc

/-- **`bs` decoded into a `DeleteRangeResponse` holding `c`** (merging), its sub-messages at depth `d`. -/
def delRangeRespDecodeW (d : Nat) (c : DelRangeRespC) (bs : List w8) : Option DelRangeRespC :=
  (Wire.decode delRangeRespSchema bs).bind fun p =>
    (delRangeRespFoldD d (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- **`PbModelDecode(b, d)` of a `DeleteRangeResponse` holding `c`**: `none` at depth 0 or where it errs. -/
def delRangeRespDecodeD : Nat → DelRangeRespC → List w8 → Option DelRangeRespC
  | 0, _, _ => none
  | d + 1, c, bs => delRangeRespDecodeW d c bs

/-- One record's value (`DeleteRangeResponse.PbModelDecodeField` at depth `d + 1`). -/
def delRangeRespStepD (d : Nat) (c : DelRangeRespC) (num wt : Nat) (bs : List w8) : Option (DelRangeRespC × List w8) :=
  if Wire.known delRangeRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (delRangeRespApplyKD d c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem delRangeRespApplyKD_pos {d : Nat} (hd : d ≠ 0) (c : DelRangeRespC) (p : Nat × Wire.FVal) :
    delRangeRespApplyKD d c p = delRangeRespApplyK c p := by
  unfold delRangeRespApplyKD
  split <;> simp [hd]

theorem delRangeRespApplyKD_other (d : Nat) (c : DelRangeRespC) (num : Nat) (v : Wire.FVal)
    (h : ¬ ((num = 1 ∨ num = 3) ∧ v.wt = 2)) : delRangeRespApplyKD d c (num, v) = delRangeRespApplyK c (num, v) := by
  unfold delRangeRespApplyKD
  split <;> simp_all [Wire.FVal.wt]

theorem delRangeRespApplyKD_some {d : Nat} {c c' : DelRangeRespC} {p : Nat × Wire.FVal} (h : delRangeRespApplyKD d c p = some c') :
    delRangeRespApplyK c p = some c' := by
  by_cases hd : d = 0
  · unfold delRangeRespApplyKD at h
    split at h <;> simp_all
  · rwa [delRangeRespApplyKD_pos hd] at h

theorem delRangeRespApplyKD_uf {d : Nat} {c c' : DelRangeRespC} {p : Nat × Wire.FVal} (h : delRangeRespApplyKD d c p = some c') :
    c'.uf = c.uf := delRangeRespApplyK_uf (delRangeRespApplyKD_some h)

theorem delRangeRespApplyKD_setuf (d : Nat) (c : DelRangeRespC) (u : List w8) (p : Nat × Wire.FVal) :
    delRangeRespApplyKD d { c with uf := u } p = (delRangeRespApplyKD d c p).map fun c' => { c' with uf := u } := by
  by_cases hd : d = 0
  · unfold delRangeRespApplyKD
    split <;> simp_all [delRangeRespApplyK_setuf]
  · simp only [delRangeRespApplyKD_pos hd]
    exact delRangeRespApplyK_setuf c u p

theorem delRangeRespFoldD_none (d : Nat) (ks : List (Nat × Wire.FVal)) : delRangeRespFoldD d none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [delRangeRespFoldD] using ih

theorem delRangeRespFoldD_setuf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : DelRangeRespC) (u : List w8),
    delRangeRespFoldD d (some { c with uf := u }) ks = (delRangeRespFoldD d (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [delRangeRespFoldD, List.foldl_cons, Option.bind_some]
    rw [delRangeRespApplyKD_setuf]
    cases h : delRangeRespApplyKD d c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (delRangeRespApplyKD d · p)) none ks = none := delRangeRespFoldD_none d ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [delRangeRespFoldD] at this
      exact this

theorem delRangeRespFoldD_uf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DelRangeRespC),
    delRangeRespFoldD d (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [delRangeRespFoldD] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [delRangeRespFoldD, List.foldl_cons, Option.bind_some] at h
    cases h1 : delRangeRespApplyKD d c p with
    | none =>
      rw [h1] at h
      have := delRangeRespFoldD_none d ks
      simp only [delRangeRespFoldD] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, delRangeRespApplyKD_uf h1]

theorem delRangeRespDecodeW_nil (d : Nat) (c : DelRangeRespC) : delRangeRespDecodeW d c [] = some c := by
  simp [delRangeRespDecodeW, Wire.decode_nil, delRangeRespFoldD]

theorem delRangeRespDecodeW_step (d : Nat) (c : DelRangeRespC) (bs : List w8) (hne : bs ≠ []) :
    delRangeRespDecodeW d c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match delRangeRespStepD d c num wt r with
          | none => none
          | some (c', r') => delRangeRespDecodeW d c' r' := by
  unfold delRangeRespDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold delRangeRespStepD
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : delRangeRespApplyKD d c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode delRangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, delRangeRespFoldD, List.foldl_cons, ha]
            have := delRangeRespFoldD_none d p.1
            simp only [delRangeRespFoldD] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode delRangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, delRangeRespFoldD, List.foldl_cons, ha]
            have hu := delRangeRespApplyKD_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (delRangeRespApplyKD d · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode delRangeRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [delRangeRespFoldD_setuf d p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : delRangeRespFoldD d (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

theorem delRangeRespStepD_drop (d : Nat) {c c' : DelRangeRespC} {num wt : Nat} {bs r : List w8}
    (h : delRangeRespStepD d c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold delRangeRespStepD at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : delRangeRespApplyKD d c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem delRangeRespApplyKD_succ (d : Nat) : delRangeRespApplyKD (d + 1) = delRangeRespApplyK := by
  funext c p
  exact delRangeRespApplyKD_pos (Nat.succ_ne_zero d) c p

theorem delRangeRespDecodeW_succ (d : Nat) : delRangeRespDecodeW (d + 1) = delRangeRespDecodeInto := by
  funext c bs
  simp only [delRangeRespDecodeW, delRangeRespDecodeInto, delRangeRespFoldD, delRangeRespFold, delRangeRespApplyKD_succ]

/-- **From depth 2 on, the depth-free decoder.** -/
theorem delRangeRespDecodeD_succ_succ (d : Nat) (c : DelRangeRespC) (bs : List w8) : delRangeRespDecodeD (d + 2) c bs = delRangeRespDecodeInto c bs := by
  simp only [delRangeRespDecodeD, delRangeRespDecodeW_succ]

theorem delRangeRespStepD_succ (d : Nat) : delRangeRespStepD (d + 1) = delRangeRespStep := by
  funext c num wt bs
  simp only [delRangeRespStepD, delRangeRespStep, delRangeRespApplyKD_succ]

/-- **Any record but a sub-message's**, as at any depth. -/
theorem delRangeRespStepD_other (d : Nat) (c : DelRangeRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 3) ∧ wt = 2)) : delRangeRespStepD d c num wt bs = delRangeRespStep c num wt bs := by
  unfold delRangeRespStepD delRangeRespStep
  split
  · cases hk : Wire.readKnown wt bs with
    | none => rfl
    | some q =>
      obtain ⟨v, r⟩ := q
      have hw : v.wt = wt := by
        unfold Wire.readKnown at hk
        split at hk <;> simp at hk <;> obtain ⟨_, -, rfl⟩ := hk <;> rfl
      simp only
      rw [delRangeRespApplyKD_other d c num v (by rw [hw]; exact h)]
  · rfl

theorem delRangeRespStepD_len (d : Nat) (c : DelRangeRespC) (num : Nat) (hn : num = 1 ∨ num = 3) (bs : List w8) :
    delRangeRespStepD d c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (delRangeRespApplyKD d c (num, .len body)).map fun c' => (c', r) := by
  unfold delRangeRespStepD
  have : Wire.known delRangeRespSchema num 2 = true := (known_delRangeResp num 2).2 (by omega)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem delRangeRespApplyKD_zero (c : DelRangeRespC) (num : Nat) (hn : num = 1 ∨ num = 3) (body : List w8) :
    delRangeRespApplyKD 0 c (num, .len body) = none := by
  unfold delRangeRespApplyKD
  rcases hn with rfl | rfl <;> rfl

/-! ## The decoded content's validity and size -/

theorem kvRepSize_append (ks : List KvC) (k : KvC) : kvRepSize (ks ++ [k]) = kvRepSize ks + kvRecSize k := by
  simp [kvRepSize]

theorem delRangeRespStep_size {c c1 : DelRangeRespC} {num wt : Nat} {r r1 : List w8}
    (h : delRangeRespStep c num wt r = some (c1, r1)) :
    delRangeRespSize c1 + r1.length ≤ delRangeRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 3) ∧ wt = 2) ∨ (num = 2 ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨rfl, rfl⟩
    · rw [delRangeRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [delRangeRespApplyK] at h
          cases hd : hdrDecodeInto (c.header.getD hdrEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some h' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hdrDecodeInto_size' hd
            rw [hbl] at h1
            have hE : hdrSize hdrEmpty = 0 := by simp [hdrSize, hdrEmpty, varSize]
            have h1' : hdrSize h' ≤ (c.header.map hdrSize).getD 0 + m := by
              cases hh : c.header with
              | none =>
                rw [hh] at h1; simp only [Option.getD_none, hE] at h1
                simp only [Option.map_none, Option.getD_none]; omega
              | some h0 =>
                rw [hh] at h1; simp only [Option.getD_some] at h1
                simp only [Option.map_some, Option.getD_some]; omega
            have h2 := optLenSize_le _ _ m h1'
            simp only [delRangeRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [delRangeRespApplyK] at h
          cases hd : kvDecodeInto kvEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := kvDecodeInto_size' hd
            rw [hbl] at h1
            have hE : kvSize kvEmpty = 0 := by simp [kvSize, kvEmpty, varSize, EtcdPb.lenSize]
            rw [hE] at h1
            have h2 := varintSize_mono m (kvSize k') (by omega)
            simp only [delRangeRespSize, kvRepSize_append, kvRecSize, List.length_drop]
            omega
    · rw [delRangeRespStep_var c r] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        simp only [delRangeRespSize]
        omega
  · rw [delRangeRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [delRangeRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem delRangeRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : DelRangeRespC), bs.length ≤ n →
    delRangeRespDecodeInto c bs = some c' → delRangeRespSize c' ≤ delRangeRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [delRangeRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [delRangeRespDecodeInto_nil] at h
      cases h; simp
    rw [delRangeRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : delRangeRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := delRangeRespStep_size hst
        have hsuf := (delRangeRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `DeleteRangeResponse` is no bigger than its bytes.** -/
theorem delRangeRespDecodeC_size {bs : List w8} {c : DelRangeRespC} (h : delRangeRespDecodeC bs = some c) :
    delRangeRespSize c ≤ bs.length := by
  have := delRangeRespDecodeInto_size bs.length bs delRangeRespEmpty c (Nat.le_refl _) h
  simpa [delRangeRespSize, delRangeRespEmpty, optLenSize, varSize, kvRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def delRangeRespSubValid (c : DelRangeRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.prevKvs, ufWire kvSchema k.uf)

theorem delRangeRespApplyK_valid {c c1 : DelRangeRespC} {p : Nat × Wire.FVal} (hc : delRangeRespSubValid c)
    (h : delRangeRespApplyK c p = some c1) : delRangeRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold delRangeRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hu2⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · cases h; exact ⟨hu1, hu2⟩
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact kvDecodeInto_uf .nil hd
  · cases h; exact ⟨hu1, hu2⟩

theorem delRangeRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : DelRangeRespC), delRangeRespSubValid c →
    delRangeRespFold (some c) ks = some c' → delRangeRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [delRangeRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [delRangeRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : delRangeRespApplyK c p with
    | none =>
      rw [h1] at h
      have := delRangeRespFold_none ks
      simp only [delRangeRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (delRangeRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem delRangeRespDecodeC_valid {bs : List w8} {c : DelRangeRespC} (h : delRangeRespDecodeC bs = some c) :
    delRangeRespUfValid c := by
  unfold delRangeRespDecodeC delRangeRespDecodeInto at h
  cases hd : Wire.decode delRangeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : delRangeRespFold (some delRangeRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := delRangeRespFold_valid p.1 delRangeRespEmpty c' (by simp [delRangeRespSubValid, delRangeRespEmpty]) hf
      refine ⟨?_, hv.1, hv.2⟩
      simpa [delRangeRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])


theorem delRangeRespFoldD_some (d : Nat) (ks : List (Nat × Wire.FVal)) :
    ∀ oc x, delRangeRespFoldD d oc ks = some x → delRangeRespFold oc ks = some x := by
  induction ks with
  | nil => intro oc x h; exact h
  | cons p ks ih =>
    intro oc x h
    simp only [delRangeRespFoldD, delRangeRespFold, List.foldl_cons] at h ⊢
    cases oc with
    | none =>
      have := delRangeRespFoldD_none d ks
      simp only [delRangeRespFoldD] at this
      simp [this] at h
    | some c =>
      simp only [Option.bind_some] at h ⊢
      cases ha : delRangeRespApplyKD d c p with
      | none =>
        rw [ha] at h
        have := delRangeRespFoldD_none d ks
        simp only [delRangeRespFoldD] at this
        rw [this] at h; cases h
      | some c1 =>
        rw [ha] at h
        rw [delRangeRespApplyKD_some ha]
        exact ih _ _ h

/-- **What `PbModelDecode` at a depth decodes, the depth-free decoder decodes** (it fails more, never
differently). -/
theorem delRangeRespDecodeD_some {d : Nat} {c x : _} {bs : List w8} (h : delRangeRespDecodeD d c bs = some x) :
    delRangeRespDecodeInto c bs = some x := by
  rcases d with _ | d
  · simp [delRangeRespDecodeD] at h
  simp only [delRangeRespDecodeD, delRangeRespDecodeW] at h
  unfold delRangeRespDecodeInto
  cases hd : Wire.decode delRangeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h ⊢
    cases hf : delRangeRespFoldD d (some c) p.1 with
    | none => simp [hf] at h
    | some y =>
      rw [hf] at h
      rw [delRangeRespFoldD_some d p.1 _ _ hf]
      exact h

/-! ## The depth a `DeleteRangeResponse` needs -/

/-- **The nesting of a `DeleteRangeResponse`**, itself included: 2 if it holds a sub-message, else 1 (the decoder's depth it
needs, `delRangeRespDecodeD_enc`). -/
def delRangeRespDepth (c : DelRangeRespC) : Nat := if c.header.isSome || !c.prevKvs.isEmpty then 2 else 1

theorem delRangeRespFoldD_other (d : Nat) (ks : List (Nat × Wire.FVal))
    (hn : ∀ p ∈ ks, ¬ ((p.1 = 1 ∨ p.1 = 3) ∧ p.2.wt = 2)) :
    ∀ oc, delRangeRespFoldD d oc ks = delRangeRespFold oc ks := by
  induction ks with
  | nil => intro oc; rfl
  | cons p ks ih =>
    intro oc
    simp only [delRangeRespFoldD, delRangeRespFold, List.foldl_cons] at ih ⊢
    have e : (fun c => delRangeRespApplyKD d c p) = (fun c => delRangeRespApplyK c p) := by
      funext c
      obtain ⟨n, v⟩ := p
      exact delRangeRespApplyKD_other d c n v (hn _ (List.mem_cons_self ..))
    rw [show oc.bind (delRangeRespApplyKD d · p) = oc.bind (delRangeRespApplyK · p) from congrArg _ e]
    exact ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) _

theorem delRangeRespRecs_other (c : DelRangeRespC) (h : (c.header.isSome || !c.prevKvs.isEmpty) = false) :
    ∀ p ∈ delRangeRespRecs c, ¬ ((p.1 = 1 ∨ p.1 = 3) ∧ p.2.wt = 2) := by
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_false',
    List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  intro p hp
  simp only [delRangeRespRecs, h1, h2, Wire.optF, kvRepF, List.map_nil, List.nil_append, List.append_nil,
    List.mem_append] at hp
  first
    | (simp at hp)
    | (have := mem_varF_fst hp; omega)
    | (rcases hp with hp | hp <;> first | (have := mem_boolF_fst hp; omega) | (have := mem_varF_fst hp; omega))

/-- **`PbModelDecode` at a depth its nesting allows decodes the encoding back.** -/
theorem delRangeRespDecodeD_enc (d : Nat) (c : DelRangeRespC) (hu : delRangeRespUfValid c) (hs : delRangeRespSize c < 2 ^ 63) (hd : delRangeRespDepth c ≤ d) :
    delRangeRespDecodeD d delRangeRespEmpty (delRangeRespEnc c) = some c := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by unfold delRangeRespDepth at hd; split at hd <;> omega⟩
  rcases d with _ | d
  · have hh : (c.header.isSome || !c.prevKvs.isEmpty) = false := by
      unfold delRangeRespDepth at hd
      cases hx : (c.header.isSome || !c.prevKvs.isEmpty) <;> simp_all
    have e := delRangeRespDecodeC_enc c hu hs
    simp only [delRangeRespDecodeC, delRangeRespDecodeInto] at e
    simp only [delRangeRespDecodeD, delRangeRespDecodeW]
    rw [← e]
    unfold delRangeRespEnc
    rw [Wire.decode_encode (delRangeRespRecs_ok c hs) hu.1]
    simp only [Option.bind_some]
    rw [delRangeRespFoldD_other 0 _ (delRangeRespRecs_other c hh)]
  · rw [show d + 1 + 1 = d + 2 from rfl, delRangeRespDecodeD_succ_succ]
    exact delRangeRespDecodeC_enc c hu hs

end EtcdPb
end EtcdGrove
end Perennial
