/-
**The wire format of an `etcdserverpb.RangeResponse`** (#37 S4.3, 2026-12-03; by the S4.1 recipe, from
`PbDeleteRangeResponseWire.lean`: a repeated message field, then two scalars): `header` (a
`ResponseHeader`), `kvs` (`repeated mvccpb.KeyValue`), `more` (`bool`), `count` (`int64`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated mvccpb.KeyValue kvs = 2;  bool more = 3;  int64 count = 4;`

The repeated field as `DeleteRangeResponse`'s `prev_kvs` (`kvRepF`, `kvRec`, ... are that file's).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `RangeResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure RangeRespC where
  header : Option HdrC
  kvs : List KvC
  more : Bool
  count : w64
  uf : List w8

/-- **protobuf's size of a `RangeResponse`.** -/
def rangeRespSize (c : RangeRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + kvRepSize c.kvs + (if c.more then 2 else 0) + varSize c.count +
    c.uf.length

def rangeRespRecs (c : RangeRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ kvRepF 2 c.kvs ++ boolF 3 c.more ++
    varF 4 (uint.nat c.count)

/-- **The bytes protobuf-go writes for a `RangeResponse` holding `c`.** -/
def rangeRespEnc (c : RangeRespC) : List w8 := Wire.encode (rangeRespRecs c) c.uf

theorem rangeRespEnc_length (c : RangeRespC) : (rangeRespEnc c).length = rangeRespSize c := by
  unfold rangeRespEnc rangeRespRecs rangeRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_kvRepF,
    flatMap_kvRec_length 2 (by decide)]
  rw [boolF_length 3 (by decide), varF_length 4 (by decide)]
  have hx : (uint.nat c.count = 0) ↔ c.count = 0 := uint_nat_eq_zero c.count
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]
  unfold varSize
  by_cases hd : c.count = 0
  · simp [hd]
  · simp only [hd, show ¬ uint.nat c.count = 0 from fun h => hd (hx.1 h), ite_false]

/-- **`rangeRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem rangeRespEnc_unfold (c : RangeRespC) :
    rangeRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.kvs.flatMap (kvRec 2) ++
      (if c.more then Wire.tag 3 0 ++ varintEnc 1 else []) ++
      (if c.count = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.count)) ++ c.uf := by
  have hx : (uint.nat c.count = 0) ↔ c.count = 0 := uint_nat_eq_zero c.count
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  have h3 : Wire.encFields (boolF 3 c.more) = (if c.more then Wire.tag 3 0 ++ varintEnc 1 else []) := by
    unfold boolF
    cases c.more <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h4 : Wire.encFields (varF 4 (uint.nat c.count)) =
      (if c.count = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.count)) := by
    unfold varF
    by_cases hd : c.count = 0
    · simp [hd, Wire.encFields]
    · rw [if_neg hd, if_neg (show ¬ uint.nat c.count = 0 from fun h => hd (hx.1 h))]
      simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  unfold rangeRespEnc rangeRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, h1, encFields_kvRepF, h3, h4]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def rangeRespApplyK (c : RangeRespC) (p : Nat × Wire.FVal) : Option RangeRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (kvDecodeInto kvEmpty bs).map fun k => { c with kvs := c.kvs ++ [k] }
  | (3, .varint n) => some { c with more := decide (n ≠ 0) }
  | (4, .varint n) => some { c with count := BitVec.ofNat 64 n }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def rangeRespFold (oc : Option RangeRespC) (ks : List (Nat × Wire.FVal)) : Option RangeRespC :=
  ks.foldl (fun oc p => oc.bind (rangeRespApplyK · p)) oc

/-- **`bs` decoded into a `RangeResponse` holding `c`** (merging), or `none` where it errs. -/
def rangeRespDecodeInto (c : RangeRespC) (bs : List w8) : Option RangeRespC :=
  (Wire.decode rangeRespSchema bs).bind fun p =>
    (rangeRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def rangeRespEmpty : RangeRespC := ⟨none, [], false, 0, []⟩

/-- **`proto.Unmarshal` into a `RangeResponse`.** -/
def rangeRespDecodeC (bs : List w8) : Option RangeRespC := rangeRespDecodeInto rangeRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def rangeRespStep (c : RangeRespC) (num wt : Nat) (bs : List w8) : Option (RangeRespC × List w8) :=
  if Wire.known rangeRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (rangeRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem rangeRespFold_none (ks : List (Nat × Wire.FVal)) : rangeRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [rangeRespFold] using ih

theorem rangeRespApplyK_uf {c c' : RangeRespC} {p : Nat × Wire.FVal} (h : rangeRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold rangeRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem rangeRespApplyK_setuf (c : RangeRespC) (u : List w8) (p : Nat × Wire.FVal) :
    rangeRespApplyK { c with uf := u } p = (rangeRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold rangeRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases kvDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · rfl

theorem rangeRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : RangeRespC) (u : List w8),
    rangeRespFold (some { c with uf := u }) ks = (rangeRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [rangeRespFold, List.foldl_cons, Option.bind_some]
    rw [rangeRespApplyK_setuf]
    cases h : rangeRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (rangeRespApplyK · p)) none ks = none := rangeRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [rangeRespFold] at this
      exact this

theorem rangeRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : RangeRespC),
    rangeRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [rangeRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [rangeRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : rangeRespApplyK c p with
    | none =>
      rw [h1] at h
      have := rangeRespFold_none ks
      simp only [rangeRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, rangeRespApplyK_uf h1]

theorem rangeRespDecodeInto_nil (c : RangeRespC) : rangeRespDecodeInto c [] = some c := by
  simp [rangeRespDecodeInto, Wire.decode_nil, rangeRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem rangeRespDecodeInto_step (c : RangeRespC) (bs : List w8) (hne : bs ≠ []) :
    rangeRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match rangeRespStep c num wt r with
          | none => none
          | some (c', r') => rangeRespDecodeInto c' r' := by
  unfold rangeRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold rangeRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : rangeRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode rangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, rangeRespFold, List.foldl_cons, ha]
            have := rangeRespFold_none p.1
            simp only [rangeRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode rangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, rangeRespFold, List.foldl_cons, ha]
            have hu := rangeRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (rangeRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode rangeRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [rangeRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : rangeRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def rangeRespUfValid (c : RangeRespC) : Prop :=
  ufWire rangeRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.kvs, ufWire kvSchema k.uf)

theorem rangeRespRecs_ok (c : RangeRespC) (hs : rangeRespSize c < 2 ^ 63) :
    ∀ p ∈ rangeRespRecs c, Wire.RecOk rangeRespSchema p := by
  intro p hp
  rcases c with ⟨h, ks, mo, x, u⟩
  simp only [rangeRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, rangeRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [rangeRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [kvRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, rangeRespSchema, Wire.FVal.wt], ?_⟩
    show (kvEnc k).length < 2 ^ 64
    rw [kvEnc_length]
    have := kvRepSize_mem_le ks k hk
    simp only [rangeRespSize] at hs
    unfold kvRecSize at this
    omega
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, rangeRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, rangeRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem rangeRespFold_append (oc : Option RangeRespC) (a b : List (Nat × Wire.FVal)) :
    rangeRespFold oc (a ++ b) = rangeRespFold (rangeRespFold oc a) b := by
  simp [rangeRespFold, List.foldl_append]

theorem rangeRespFold_kvRep (ks : List KvC) (hk : ∀ k ∈ ks, kvDecodeInto kvEmpty (kvEnc k) = some k) :
    ∀ c : RangeRespC, rangeRespFold (some c) (kvRepF 2 ks) = some { c with kvs := c.kvs ++ ks } := by
  induction ks with
  | nil => intro c; simp [rangeRespFold, kvRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with kvs := c.kvs ++ [k] }
    simp only [rangeRespFold, kvRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      rangeRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `RangeResponse`'s encoding back to it.** -/
theorem rangeRespDecodeC_enc (c : RangeRespC) (hu : rangeRespUfValid c) (hs : rangeRespSize c < 2 ^ 63) :
    rangeRespDecodeC (rangeRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [rangeRespDecodeC, rangeRespDecodeInto, rangeRespEnc,
    Wire.decode_encode (rangeRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.kvs, kvDecodeInto kvEmpty (kvEnc k) = some k := by
    intro k hk
    have := kvRepSize_mem_le c.kvs k hk
    simp only [rangeRespSize] at hs
    unfold kvRecSize at this
    exact kvDecodeInto_enc k (hu2 k hk) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
  rcases c with ⟨h, ks, mo, x, u⟩
  simp only [Option.bind_some, rangeRespRecs, rangeRespFold_append]
  have e1 : rangeRespFold (some rangeRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { rangeRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [rangeRespFold, rangeRespApplyK, rangeRespEmpty, this, Wire.optF]
  have e3 : ∀ c0 : RangeRespC, rangeRespFold (some c0) (boolF 3 mo) =
      some { c0 with more := if mo then true else c0.more } := by
    intro c0
    unfold boolF
    cases mo <;> simp [rangeRespFold, rangeRespApplyK]
  have e4 : ∀ c0 : RangeRespC, rangeRespFold (some c0) (varF 4 (uint.nat x)) =
      some { c0 with count := if x = 0 then c0.count else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [rangeRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, rangeRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        rangeRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, rangeRespFold_kvRep ks hks, e3, e4]
  simp only [Option.map_some, Option.some.injEq, rangeRespEmpty, List.nil_append]
  by_cases hx : x = 0
  · subst hx; cases mo <;> simp
  · cases mo <;> simp only [hx, ite_false, ite_true, Bool.false_eq_true]

theorem rangeRespStep_drop {c c' : RangeRespC} {num wt : Nat} {bs r : List w8}
    (h : rangeRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold rangeRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : rangeRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_rangeResp (num wt : Nat) :
    Wire.known rangeRespSchema num wt = true ↔ ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4) ∧ wt = 0) := by
  simp only [Wire.known, rangeRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem rangeRespStep_len (c : RangeRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    rangeRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (rangeRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold rangeRespStep
  have : Wire.known rangeRespSchema num 2 = true := (known_rangeResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem rangeRespStep_var (c : RangeRespC) (num : Nat) (hn : num = 3 ∨ num = 4) (bs : List w8) :
    rangeRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (rangeRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold rangeRespStep
  have : Wire.known rangeRespSchema num 0 = true := (known_rangeResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem rangeRespStep_unknown (c : RangeRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4) ∧ wt = 0))) :
    rangeRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold rangeRespStep
  have : Wire.known rangeRespSchema num wt = false := by
    cases hk : Wire.known rangeRespSchema num wt
    · rfl
    · exact absurd ((known_rangeResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoding at a depth (`PbModelDecode(b, depth)` at every depth)

The generated `PbModelDecodeField` decodes a sub-message's bytes by its `PbModelDecode` at `depth - 1`, which fails at
depth 0 (`ResponseHeader`'s and `KeyValue`'s specs): at depth 1 a sub-message's record fails. `rangeRespDecodeD d` is
`PbModelDecode(b, d)` (`none` at 0), `rangeRespStepD d` `PbModelDecodeField` at `d + 1`; from depth 2 on they are the
depth-free `rangeRespDecodeInto`, `rangeRespStep` (`rangeRespDecodeD_succ_succ`, `rangeRespStepD_succ`). -/

/-- **A known record merged at depth `d`** (`PbModelDecodeField` at `d + 1`): a sub-message's record fails at
`d = 0` (its `PbModelDecode` at depth 0); otherwise `rangeRespApplyK`. -/
def rangeRespApplyKD (d : Nat) (c : RangeRespC) (p : Nat × Wire.FVal) : Option RangeRespC :=
  match p with
  | (1, .len _) | (2, .len _) => if d = 0 then none else rangeRespApplyK c p
  | _ => rangeRespApplyK c p

def rangeRespFoldD (d : Nat) (oc : Option RangeRespC) (ks : List (Nat × Wire.FVal)) : Option RangeRespC :=
  ks.foldl (fun oc p => oc.bind (rangeRespApplyKD d · p)) oc

/-- **`bs` decoded into a `RangeResponse` holding `c`** (merging), its sub-messages at depth `d`. -/
def rangeRespDecodeW (d : Nat) (c : RangeRespC) (bs : List w8) : Option RangeRespC :=
  (Wire.decode rangeRespSchema bs).bind fun p =>
    (rangeRespFoldD d (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- **`PbModelDecode(b, d)` of a `RangeResponse` holding `c`**: `none` at depth 0 or where it errs. -/
def rangeRespDecodeD : Nat → RangeRespC → List w8 → Option RangeRespC
  | 0, _, _ => none
  | d + 1, c, bs => rangeRespDecodeW d c bs

/-- One record's value (`RangeResponse.PbModelDecodeField` at depth `d + 1`). -/
def rangeRespStepD (d : Nat) (c : RangeRespC) (num wt : Nat) (bs : List w8) : Option (RangeRespC × List w8) :=
  if Wire.known rangeRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (rangeRespApplyKD d c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem rangeRespApplyKD_pos {d : Nat} (hd : d ≠ 0) (c : RangeRespC) (p : Nat × Wire.FVal) :
    rangeRespApplyKD d c p = rangeRespApplyK c p := by
  unfold rangeRespApplyKD
  split <;> simp [hd]

theorem rangeRespApplyKD_other (d : Nat) (c : RangeRespC) (num : Nat) (v : Wire.FVal)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ v.wt = 2)) : rangeRespApplyKD d c (num, v) = rangeRespApplyK c (num, v) := by
  unfold rangeRespApplyKD
  split <;> simp_all [Wire.FVal.wt]

theorem rangeRespApplyKD_some {d : Nat} {c c' : RangeRespC} {p : Nat × Wire.FVal} (h : rangeRespApplyKD d c p = some c') :
    rangeRespApplyK c p = some c' := by
  by_cases hd : d = 0
  · unfold rangeRespApplyKD at h
    split at h <;> simp_all
  · rwa [rangeRespApplyKD_pos hd] at h

theorem rangeRespApplyKD_uf {d : Nat} {c c' : RangeRespC} {p : Nat × Wire.FVal} (h : rangeRespApplyKD d c p = some c') :
    c'.uf = c.uf := rangeRespApplyK_uf (rangeRespApplyKD_some h)

theorem rangeRespApplyKD_setuf (d : Nat) (c : RangeRespC) (u : List w8) (p : Nat × Wire.FVal) :
    rangeRespApplyKD d { c with uf := u } p = (rangeRespApplyKD d c p).map fun c' => { c' with uf := u } := by
  by_cases hd : d = 0
  · unfold rangeRespApplyKD
    split <;> simp_all [rangeRespApplyK_setuf]
  · simp only [rangeRespApplyKD_pos hd]
    exact rangeRespApplyK_setuf c u p

theorem rangeRespFoldD_none (d : Nat) (ks : List (Nat × Wire.FVal)) : rangeRespFoldD d none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [rangeRespFoldD] using ih

theorem rangeRespFoldD_setuf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : RangeRespC) (u : List w8),
    rangeRespFoldD d (some { c with uf := u }) ks = (rangeRespFoldD d (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [rangeRespFoldD, List.foldl_cons, Option.bind_some]
    rw [rangeRespApplyKD_setuf]
    cases h : rangeRespApplyKD d c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (rangeRespApplyKD d · p)) none ks = none := rangeRespFoldD_none d ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [rangeRespFoldD] at this
      exact this

theorem rangeRespFoldD_uf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c c' : RangeRespC),
    rangeRespFoldD d (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [rangeRespFoldD] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [rangeRespFoldD, List.foldl_cons, Option.bind_some] at h
    cases h1 : rangeRespApplyKD d c p with
    | none =>
      rw [h1] at h
      have := rangeRespFoldD_none d ks
      simp only [rangeRespFoldD] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, rangeRespApplyKD_uf h1]

theorem rangeRespDecodeW_nil (d : Nat) (c : RangeRespC) : rangeRespDecodeW d c [] = some c := by
  simp [rangeRespDecodeW, Wire.decode_nil, rangeRespFoldD]

theorem rangeRespDecodeW_step (d : Nat) (c : RangeRespC) (bs : List w8) (hne : bs ≠ []) :
    rangeRespDecodeW d c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match rangeRespStepD d c num wt r with
          | none => none
          | some (c', r') => rangeRespDecodeW d c' r' := by
  unfold rangeRespDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold rangeRespStepD
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : rangeRespApplyKD d c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode rangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, rangeRespFoldD, List.foldl_cons, ha]
            have := rangeRespFoldD_none d p.1
            simp only [rangeRespFoldD] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode rangeRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, rangeRespFoldD, List.foldl_cons, ha]
            have hu := rangeRespApplyKD_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (rangeRespApplyKD d · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode rangeRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [rangeRespFoldD_setuf d p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : rangeRespFoldD d (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

theorem rangeRespStepD_drop (d : Nat) {c c' : RangeRespC} {num wt : Nat} {bs r : List w8}
    (h : rangeRespStepD d c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold rangeRespStepD at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : rangeRespApplyKD d c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem rangeRespApplyKD_succ (d : Nat) : rangeRespApplyKD (d + 1) = rangeRespApplyK := by
  funext c p
  exact rangeRespApplyKD_pos (Nat.succ_ne_zero d) c p

theorem rangeRespDecodeW_succ (d : Nat) : rangeRespDecodeW (d + 1) = rangeRespDecodeInto := by
  funext c bs
  simp only [rangeRespDecodeW, rangeRespDecodeInto, rangeRespFoldD, rangeRespFold, rangeRespApplyKD_succ]

/-- **From depth 2 on, the depth-free decoder.** -/
theorem rangeRespDecodeD_succ_succ (d : Nat) (c : RangeRespC) (bs : List w8) : rangeRespDecodeD (d + 2) c bs = rangeRespDecodeInto c bs := by
  simp only [rangeRespDecodeD, rangeRespDecodeW_succ]

theorem rangeRespStepD_succ (d : Nat) : rangeRespStepD (d + 1) = rangeRespStep := by
  funext c num wt bs
  simp only [rangeRespStepD, rangeRespStep, rangeRespApplyKD_succ]

/-- **Any record but a sub-message's**, as at any depth. -/
theorem rangeRespStepD_other (d : Nat) (c : RangeRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) : rangeRespStepD d c num wt bs = rangeRespStep c num wt bs := by
  unfold rangeRespStepD rangeRespStep
  split
  · cases hk : Wire.readKnown wt bs with
    | none => rfl
    | some q =>
      obtain ⟨v, r⟩ := q
      have hw : v.wt = wt := by
        unfold Wire.readKnown at hk
        split at hk <;> simp at hk <;> obtain ⟨_, -, rfl⟩ := hk <;> rfl
      simp only
      rw [rangeRespApplyKD_other d c num v (by rw [hw]; exact h)]
  · rfl

theorem rangeRespStepD_len (d : Nat) (c : RangeRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    rangeRespStepD d c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (rangeRespApplyKD d c (num, .len body)).map fun c' => (c', r) := by
  unfold rangeRespStepD
  have : Wire.known rangeRespSchema num 2 = true := (known_rangeResp num 2).2 (by omega)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem rangeRespApplyKD_zero (c : RangeRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (body : List w8) :
    rangeRespApplyKD 0 c (num, .len body) = none := by
  unfold rangeRespApplyKD
  rcases hn with rfl | rfl <;> rfl

/-! ## The decoded content's validity and size -/

theorem rangeRespStep_size {c c1 : RangeRespC} {num wt : Nat} {r r1 : List w8}
    (h : rangeRespStep c num wt r = some (c1, r1)) :
    rangeRespSize c1 + r1.length ≤ rangeRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 2) ∧ wt = 2) ∨ ((num = 3 ∨ num = 4) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [rangeRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [rangeRespApplyK] at h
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
            simp only [rangeRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [rangeRespApplyK] at h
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
            simp only [rangeRespSize, kvRepSize_append, kvRecSize, List.length_drop]
            omega
    · rw [rangeRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl <;>
          simp only [rangeRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [rangeRespSize] <;> (repeat' split) <;> omega
  · rw [rangeRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [rangeRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem rangeRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : RangeRespC), bs.length ≤ n →
    rangeRespDecodeInto c bs = some c' → rangeRespSize c' ≤ rangeRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [rangeRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [rangeRespDecodeInto_nil] at h
      cases h; simp
    rw [rangeRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : rangeRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := rangeRespStep_size hst
        have hsuf := (rangeRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `RangeResponse` is no bigger than its bytes.** -/
theorem rangeRespDecodeC_size {bs : List w8} {c : RangeRespC} (h : rangeRespDecodeC bs = some c) :
    rangeRespSize c ≤ bs.length := by
  have := rangeRespDecodeInto_size bs.length bs rangeRespEmpty c (Nat.le_refl _) h
  simpa [rangeRespSize, rangeRespEmpty, optLenSize, varSize, kvRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def rangeRespSubValid (c : RangeRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.kvs, ufWire kvSchema k.uf)

theorem rangeRespApplyK_valid {c c1 : RangeRespC} {p : Nat × Wire.FVal} (hc : rangeRespSubValid c)
    (h : rangeRespApplyK c p = some c1) : rangeRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold rangeRespApplyK at h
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
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨hu1, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact kvDecodeInto_uf .nil hd
  · cases h; exact ⟨hu1, hu2⟩
  · cases h; exact ⟨hu1, hu2⟩
  · cases h; exact ⟨hu1, hu2⟩

theorem rangeRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : RangeRespC), rangeRespSubValid c →
    rangeRespFold (some c) ks = some c' → rangeRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [rangeRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [rangeRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : rangeRespApplyK c p with
    | none =>
      rw [h1] at h
      have := rangeRespFold_none ks
      simp only [rangeRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (rangeRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem rangeRespDecodeC_valid {bs : List w8} {c : RangeRespC} (h : rangeRespDecodeC bs = some c) :
    rangeRespUfValid c := by
  unfold rangeRespDecodeC rangeRespDecodeInto at h
  cases hd : Wire.decode rangeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : rangeRespFold (some rangeRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := rangeRespFold_valid p.1 rangeRespEmpty c' (by simp [rangeRespSubValid, rangeRespEmpty]) hf
      refine ⟨?_, hv.1, hv.2⟩
      simpa [rangeRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])


theorem rangeRespFoldD_some (d : Nat) (ks : List (Nat × Wire.FVal)) :
    ∀ oc x, rangeRespFoldD d oc ks = some x → rangeRespFold oc ks = some x := by
  induction ks with
  | nil => intro oc x h; exact h
  | cons p ks ih =>
    intro oc x h
    simp only [rangeRespFoldD, rangeRespFold, List.foldl_cons] at h ⊢
    cases oc with
    | none =>
      have := rangeRespFoldD_none d ks
      simp only [rangeRespFoldD] at this
      simp [this] at h
    | some c =>
      simp only [Option.bind_some] at h ⊢
      cases ha : rangeRespApplyKD d c p with
      | none =>
        rw [ha] at h
        have := rangeRespFoldD_none d ks
        simp only [rangeRespFoldD] at this
        rw [this] at h; cases h
      | some c1 =>
        rw [ha] at h
        rw [rangeRespApplyKD_some ha]
        exact ih _ _ h

/-- **What `PbModelDecode` at a depth decodes, the depth-free decoder decodes** (it fails more, never
differently). -/
theorem rangeRespDecodeD_some {d : Nat} {c x : _} {bs : List w8} (h : rangeRespDecodeD d c bs = some x) :
    rangeRespDecodeInto c bs = some x := by
  rcases d with _ | d
  · simp [rangeRespDecodeD] at h
  simp only [rangeRespDecodeD, rangeRespDecodeW] at h
  unfold rangeRespDecodeInto
  cases hd : Wire.decode rangeRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h ⊢
    cases hf : rangeRespFoldD d (some c) p.1 with
    | none => simp [hf] at h
    | some y =>
      rw [hf] at h
      rw [rangeRespFoldD_some d p.1 _ _ hf]
      exact h

/-! ## The depth a `RangeResponse` needs -/

/-- **The nesting of a `RangeResponse`**, itself included: 2 if it holds a sub-message, else 1 (the decoder's depth it
needs, `rangeRespDecodeD_enc`). -/
def rangeRespDepth (c : RangeRespC) : Nat := if c.header.isSome || !c.kvs.isEmpty then 2 else 1

theorem rangeRespFoldD_other (d : Nat) (ks : List (Nat × Wire.FVal))
    (hn : ∀ p ∈ ks, ¬ ((p.1 = 1 ∨ p.1 = 2) ∧ p.2.wt = 2)) :
    ∀ oc, rangeRespFoldD d oc ks = rangeRespFold oc ks := by
  induction ks with
  | nil => intro oc; rfl
  | cons p ks ih =>
    intro oc
    simp only [rangeRespFoldD, rangeRespFold, List.foldl_cons] at ih ⊢
    have e : (fun c => rangeRespApplyKD d c p) = (fun c => rangeRespApplyK c p) := by
      funext c
      obtain ⟨n, v⟩ := p
      exact rangeRespApplyKD_other d c n v (hn _ (List.mem_cons_self ..))
    rw [show oc.bind (rangeRespApplyKD d · p) = oc.bind (rangeRespApplyK · p) from congrArg _ e]
    exact ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) _

theorem rangeRespRecs_other (c : RangeRespC) (h : (c.header.isSome || !c.kvs.isEmpty) = false) :
    ∀ p ∈ rangeRespRecs c, ¬ ((p.1 = 1 ∨ p.1 = 2) ∧ p.2.wt = 2) := by
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_false',
    List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  intro p hp
  simp only [rangeRespRecs, h1, h2, Wire.optF, kvRepF, List.map_nil, List.nil_append, List.append_nil,
    List.mem_append] at hp
  first
    | (simp at hp)
    | (have := mem_varF_fst hp; omega)
    | (rcases hp with hp | hp <;> first | (have := mem_boolF_fst hp; omega) | (have := mem_varF_fst hp; omega))

/-- **`PbModelDecode` at a depth its nesting allows decodes the encoding back.** -/
theorem rangeRespDecodeD_enc (d : Nat) (c : RangeRespC) (hu : rangeRespUfValid c) (hs : rangeRespSize c < 2 ^ 63) (hd : rangeRespDepth c ≤ d) :
    rangeRespDecodeD d rangeRespEmpty (rangeRespEnc c) = some c := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by unfold rangeRespDepth at hd; split at hd <;> omega⟩
  rcases d with _ | d
  · have hh : (c.header.isSome || !c.kvs.isEmpty) = false := by
      unfold rangeRespDepth at hd
      cases hx : (c.header.isSome || !c.kvs.isEmpty) <;> simp_all
    have e := rangeRespDecodeC_enc c hu hs
    simp only [rangeRespDecodeC, rangeRespDecodeInto] at e
    simp only [rangeRespDecodeD, rangeRespDecodeW]
    rw [← e]
    unfold rangeRespEnc
    rw [Wire.decode_encode (rangeRespRecs_ok c hs) hu.1]
    simp only [Option.bind_some]
    rw [rangeRespFoldD_other 0 _ (rangeRespRecs_other c hh)]
  · rw [show d + 1 + 1 = d + 2 from rfl, rangeRespDecodeD_succ_succ]
    exact rangeRespDecodeC_enc c hu hs

end EtcdPb
end EtcdGrove
end Perennial
