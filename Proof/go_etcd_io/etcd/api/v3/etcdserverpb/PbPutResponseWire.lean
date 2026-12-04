/-
**The wire format of an `etcdserverpb.PutResponse`** (#37 S4.1, 2026-12-03): a message with two message
fields, `header` (a `ResponseHeader`, `PbRespHeaderWire.lean`) and `prev_kv` (an `mvccpb.KeyValue`,
`mvccpb/PbKeyValueWire.lean`).

`api/etcdserverpb/rpc.proto` (proto3): `ResponseHeader header = 1;  mvccpb.KeyValue prev_kv = 2;`

A message field is written iff its pointer is non-nil (an empty message included: its tag and a zero
length), as its tag, its size as a varint and its encoding (`codec_field.go`'s `appendMessageInfo`). The
decoder decodes every occurrence of a message field into the same sub-message, allocated at the first
(`consumeMessageInfo`: the occurrences merge), and keeps every other record in the unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `PutResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure PutRespC where
  header : Option HdrC
  prevKv : Option KvC
  uf : List w8

/-- An optional message field's size, from its sub-message's size. -/
def optLenSize : Option Nat → Nat
  | none => 0
  | some n => 1 + varintSize n + n

/-- **protobuf's size of a `PutResponse`.** -/
def putRespSize (c : PutRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + optLenSize (c.prevKv.map kvSize) + c.uf.length

def putRespRecs (c : PutRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ Wire.optF 2 (fun k => .len (kvEnc k)) c.prevKv

/-- **The bytes protobuf-go writes for a `PutResponse` holding `c`.** -/
def putRespEnc (c : PutRespC) : List w8 := Wire.encode (putRespRecs c) c.uf

theorem putRespEnc_length (c : PutRespC) : (putRespEnc c).length = putRespSize c := by
  rcases c with ⟨h, k, u⟩
  unfold putRespEnc putRespRecs putRespSize
  cases h <;> cases k <;>
    simp [Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, hdrEnc_length, kvEnc_length, varintSize] <;> omega

/-- **`putRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem putRespEnc_unfold (c : PutRespC) :
    putRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (match c.prevKv with
        | none => [] | some k => Wire.tag 2 2 ++ (varintEnc (kvSize k) ++ kvEnc k)) ++ c.uf := by
  rcases c with ⟨h, k, u⟩
  cases h <;> cases k <;>
    simp [putRespEnc, putRespRecs, Wire.encode, Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt,
      Wire.FVal.payload, hdrEnc_length, kvEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s two known cases: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def putRespApplyK (c : PutRespC) (p : Nat × Wire.FVal) : Option PutRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (kvDecodeInto (c.prevKv.getD kvEmpty) bs).map fun k => { c with prevKv := some k }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def putRespFold (oc : Option PutRespC) (ks : List (Nat × Wire.FVal)) : Option PutRespC :=
  ks.foldl (fun oc p => oc.bind (putRespApplyK · p)) oc

/-- **`bs` decoded into a `PutResponse` holding `c`** (merging), or `none` where it errs. -/
def putRespDecodeInto (c : PutRespC) (bs : List w8) : Option PutRespC :=
  (Wire.decode putRespSchema bs).bind fun p =>
    (putRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def putRespEmpty : PutRespC := ⟨none, none, []⟩

/-- **`proto.Unmarshal` into a `PutResponse`.** -/
def putRespDecodeC (bs : List w8) : Option PutRespC := putRespDecodeInto putRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def putRespStep (c : PutRespC) (num wt : Nat) (bs : List w8) : Option (PutRespC × List w8) :=
  if Wire.known putRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (putRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem putRespFold_none (ks : List (Nat × Wire.FVal)) : putRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [putRespFold] using ih

theorem putRespApplyK_uf {c c' : PutRespC} {p : Nat × Wire.FVal} (h : putRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold putRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem putRespApplyK_setuf (c : PutRespC) (u : List w8) (p : Nat × Wire.FVal) :
    putRespApplyK { c with uf := u } p = (putRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold putRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases kvDecodeInto _ _ <;> rfl
  · rfl

theorem putRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : PutRespC) (u : List w8),
    putRespFold (some { c with uf := u }) ks = (putRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [putRespFold, List.foldl_cons, Option.bind_some]
    rw [putRespApplyK_setuf]
    cases h : putRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (putRespApplyK · p)) none ks = none := putRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [putRespFold] at this
      exact this

theorem putRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : PutRespC),
    putRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [putRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [putRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : putRespApplyK c p with
    | none =>
      rw [h1] at h
      have := putRespFold_none ks
      simp only [putRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, putRespApplyK_uf h1]

theorem putRespDecodeInto_nil (c : PutRespC) : putRespDecodeInto c [] = some c := by
  simp [putRespDecodeInto, Wire.decode_nil, putRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem putRespDecodeInto_step (c : PutRespC) (bs : List w8) (hne : bs ≠ []) :
    putRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match putRespStep c num wt r with
          | none => none
          | some (c', r') => putRespDecodeInto c' r' := by
  unfold putRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold putRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : putRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode putRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, putRespFold, List.foldl_cons, ha]
            have := putRespFold_none p.1
            simp only [putRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode putRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, putRespFold, List.foldl_cons, ha]
            have hu := putRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (putRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode putRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [putRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : putRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def putRespUfValid (c : PutRespC) : Prop :=
  ufWire putRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k, c.prevKv = some k → ufWire kvSchema k.uf)

theorem putRespRecs_ok (c : PutRespC) (hs : putRespSize c < 2 ^ 63) :
    ∀ p ∈ putRespRecs c, Wire.RecOk putRespSchema p := by
  intro p hp
  rcases c with ⟨h, k, u⟩
  simp only [putRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, putRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [putRespSize, Option.map_some, optLenSize] at hs
      omega
  · cases k with
    | none => simp at hp
    | some k =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, putRespSchema, Wire.FVal.wt], ?_⟩
      show (kvEnc k).length < 2 ^ 64
      rw [kvEnc_length]
      simp only [putRespSize, Option.map_some, optLenSize] at hs
      omega

/-- **`proto.Unmarshal` decodes a `PutResponse`'s encoding back to it.** -/
theorem putRespDecodeC_enc (c : PutRespC) (hu : putRespUfValid c) (hs : putRespSize c < 2 ^ 63) :
    putRespDecodeC (putRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [putRespDecodeC, putRespDecodeInto, putRespEnc, Wire.decode_encode (putRespRecs_ok c hs) hu0]
  rcases c with ⟨h, k, u⟩
  simp only [Option.bind_some]
  have hsz := hs
  simp only [putRespSize] at hsz
  cases h <;> cases k <;> simp only [putRespRecs, Wire.optF, List.nil_append, List.append_nil]
  · simp [putRespFold, putRespEmpty]
  · rename_i k
    have hk : (kvSize k) < 2 ^ 63 := by simp [optLenSize] at hsz; omega
    have := kvDecodeInto_enc k (hu2 k rfl) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
    simp [putRespFold, putRespApplyK, putRespEmpty, this]
  · rename_i h
    have := hdrDecodeInto_enc h (hu1 h rfl)
    simp [putRespFold, putRespApplyK, putRespEmpty, this]
  · rename_i h k
    have hk : (kvSize k) < 2 ^ 63 := by simp [optLenSize] at hsz; omega
    have e1 := hdrDecodeInto_enc h (hu1 h rfl)
    have e2 := kvDecodeInto_enc k (hu2 k rfl) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
    simp [putRespFold, putRespApplyK, putRespEmpty, e1, e2]

theorem putRespStep_drop {c c' : PutRespC} {num wt : Nat} {bs r : List w8}
    (h : putRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold putRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : putRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_putResp (num wt : Nat) :
    Wire.known putRespSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, putRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem putRespStep_len (c : PutRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    putRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (putRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold putRespStep
  have : Wire.known putRespSchema num 2 = true := (known_putResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem putRespStep_unknown (c : PutRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    putRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold putRespStep
  have : Wire.known putRespSchema num wt = false := by
    cases hk : Wire.known putRespSchema num wt
    · rfl
    · exact absurd ((known_putResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoding at a depth (`PbModelDecode(b, depth)` at every depth)

The generated `PbModelDecodeField` decodes a sub-message's bytes by its `PbModelDecode` at `depth - 1`, which fails at
depth 0 (`ResponseHeader`'s and `KeyValue`'s specs): at depth 1 a sub-message's record fails. `putRespDecodeD d` is
`PbModelDecode(b, d)` (`none` at 0), `putRespStepD d` `PbModelDecodeField` at `d + 1`; from depth 2 on they are the
depth-free `putRespDecodeInto`, `putRespStep` (`putRespDecodeD_succ_succ`, `putRespStepD_succ`). -/

/-- **A known record merged at depth `d`** (`PbModelDecodeField` at `d + 1`): a sub-message's record fails at
`d = 0` (its `PbModelDecode` at depth 0); otherwise `putRespApplyK`. -/
def putRespApplyKD (d : Nat) (c : PutRespC) (p : Nat × Wire.FVal) : Option PutRespC :=
  match p with
  | (1, .len _) | (2, .len _) => if d = 0 then none else putRespApplyK c p
  | _ => putRespApplyK c p

def putRespFoldD (d : Nat) (oc : Option PutRespC) (ks : List (Nat × Wire.FVal)) : Option PutRespC :=
  ks.foldl (fun oc p => oc.bind (putRespApplyKD d · p)) oc

/-- **`bs` decoded into a `PutResponse` holding `c`** (merging), its sub-messages at depth `d`. -/
def putRespDecodeW (d : Nat) (c : PutRespC) (bs : List w8) : Option PutRespC :=
  (Wire.decode putRespSchema bs).bind fun p =>
    (putRespFoldD d (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

/-- **`PbModelDecode(b, d)` of a `PutResponse` holding `c`**: `none` at depth 0 or where it errs. -/
def putRespDecodeD : Nat → PutRespC → List w8 → Option PutRespC
  | 0, _, _ => none
  | d + 1, c, bs => putRespDecodeW d c bs

/-- One record's value (`PutResponse.PbModelDecodeField` at depth `d + 1`). -/
def putRespStepD (d : Nat) (c : PutRespC) (num wt : Nat) (bs : List w8) : Option (PutRespC × List w8) :=
  if Wire.known putRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (putRespApplyKD d c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem putRespApplyKD_pos {d : Nat} (hd : d ≠ 0) (c : PutRespC) (p : Nat × Wire.FVal) :
    putRespApplyKD d c p = putRespApplyK c p := by
  unfold putRespApplyKD
  split <;> simp [hd]

theorem putRespApplyKD_other (d : Nat) (c : PutRespC) (num : Nat) (v : Wire.FVal)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ v.wt = 2)) : putRespApplyKD d c (num, v) = putRespApplyK c (num, v) := by
  unfold putRespApplyKD
  split <;> simp_all [Wire.FVal.wt]

theorem putRespApplyKD_some {d : Nat} {c c' : PutRespC} {p : Nat × Wire.FVal} (h : putRespApplyKD d c p = some c') :
    putRespApplyK c p = some c' := by
  by_cases hd : d = 0
  · unfold putRespApplyKD at h
    split at h <;> simp_all
  · rwa [putRespApplyKD_pos hd] at h

theorem putRespApplyKD_uf {d : Nat} {c c' : PutRespC} {p : Nat × Wire.FVal} (h : putRespApplyKD d c p = some c') :
    c'.uf = c.uf := putRespApplyK_uf (putRespApplyKD_some h)

theorem putRespApplyKD_setuf (d : Nat) (c : PutRespC) (u : List w8) (p : Nat × Wire.FVal) :
    putRespApplyKD d { c with uf := u } p = (putRespApplyKD d c p).map fun c' => { c' with uf := u } := by
  by_cases hd : d = 0
  · unfold putRespApplyKD
    split <;> simp_all [putRespApplyK_setuf]
  · simp only [putRespApplyKD_pos hd]
    exact putRespApplyK_setuf c u p

theorem putRespFoldD_none (d : Nat) (ks : List (Nat × Wire.FVal)) : putRespFoldD d none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [putRespFoldD] using ih

theorem putRespFoldD_setuf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c : PutRespC) (u : List w8),
    putRespFoldD d (some { c with uf := u }) ks = (putRespFoldD d (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [putRespFoldD, List.foldl_cons, Option.bind_some]
    rw [putRespApplyKD_setuf]
    cases h : putRespApplyKD d c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (putRespApplyKD d · p)) none ks = none := putRespFoldD_none d ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [putRespFoldD] at this
      exact this

theorem putRespFoldD_uf (d : Nat) (ks : List (Nat × Wire.FVal)) : ∀ (c c' : PutRespC),
    putRespFoldD d (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [putRespFoldD] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [putRespFoldD, List.foldl_cons, Option.bind_some] at h
    cases h1 : putRespApplyKD d c p with
    | none =>
      rw [h1] at h
      have := putRespFoldD_none d ks
      simp only [putRespFoldD] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, putRespApplyKD_uf h1]

theorem putRespDecodeW_nil (d : Nat) (c : PutRespC) : putRespDecodeW d c [] = some c := by
  simp [putRespDecodeW, Wire.decode_nil, putRespFoldD]

theorem putRespDecodeW_step (d : Nat) (c : PutRespC) (bs : List w8) (hne : bs ≠ []) :
    putRespDecodeW d c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match putRespStepD d c num wt r with
          | none => none
          | some (c', r') => putRespDecodeW d c' r' := by
  unfold putRespDecodeW
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold putRespStepD
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : putRespApplyKD d c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode putRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, putRespFoldD, List.foldl_cons, ha]
            have := putRespFoldD_none d p.1
            simp only [putRespFoldD] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode putRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, putRespFoldD, List.foldl_cons, ha]
            have hu := putRespApplyKD_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (putRespApplyKD d · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode putRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [putRespFoldD_setuf d p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : putRespFoldD d (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

theorem putRespStepD_drop (d : Nat) {c c' : PutRespC} {num wt : Nat} {bs r : List w8}
    (h : putRespStepD d c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold putRespStepD at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : putRespApplyKD d c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem putRespApplyKD_succ (d : Nat) : putRespApplyKD (d + 1) = putRespApplyK := by
  funext c p
  exact putRespApplyKD_pos (Nat.succ_ne_zero d) c p

theorem putRespDecodeW_succ (d : Nat) : putRespDecodeW (d + 1) = putRespDecodeInto := by
  funext c bs
  simp only [putRespDecodeW, putRespDecodeInto, putRespFoldD, putRespFold, putRespApplyKD_succ]

/-- **From depth 2 on, the depth-free decoder.** -/
theorem putRespDecodeD_succ_succ (d : Nat) (c : PutRespC) (bs : List w8) : putRespDecodeD (d + 2) c bs = putRespDecodeInto c bs := by
  simp only [putRespDecodeD, putRespDecodeW_succ]

theorem putRespStepD_succ (d : Nat) : putRespStepD (d + 1) = putRespStep := by
  funext c num wt bs
  simp only [putRespStepD, putRespStep, putRespApplyKD_succ]

/-- **Any record but a sub-message's**, as at any depth. -/
theorem putRespStepD_other (d : Nat) (c : PutRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) : putRespStepD d c num wt bs = putRespStep c num wt bs := by
  unfold putRespStepD putRespStep
  split
  · cases hk : Wire.readKnown wt bs with
    | none => rfl
    | some q =>
      obtain ⟨v, r⟩ := q
      have hw : v.wt = wt := by
        unfold Wire.readKnown at hk
        split at hk <;> simp at hk <;> obtain ⟨_, -, rfl⟩ := hk <;> rfl
      simp only
      rw [putRespApplyKD_other d c num v (by rw [hw]; exact h)]
  · rfl

theorem putRespStepD_len (d : Nat) (c : PutRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    putRespStepD d c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (putRespApplyKD d c (num, .len body)).map fun c' => (c', r) := by
  unfold putRespStepD
  have : Wire.known putRespSchema num 2 = true := (known_putResp num 2).2 (by omega)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem putRespApplyKD_zero (c : PutRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (body : List w8) :
    putRespApplyKD 0 c (num, .len body) = none := by
  unfold putRespApplyKD
  rcases hn with rfl | rfl <;> rfl

/-! ## The decoded content's validity and size -/

theorem hdrDecodeInto_size' {c c' : HdrC} {bs : List w8} (h : hdrDecodeInto c bs = some c') :
    hdrSize c' ≤ hdrSize c + bs.length := hdrDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

theorem kvDecodeInto_size' {c c' : KvC} {bs : List w8} (h : kvDecodeInto c bs = some c') :
    kvSize c' ≤ kvSize c + bs.length := kvDecodeInto_size bs.length bs c c' (Nat.le_refl _) h

/-- `varintSize (128 * x) = varintSize x + 1` for a non-zero `x`. -/
theorem varintSize_mul128 (x : Nat) (hx : 1 ≤ x) : varintSize (128 * x) = varintSize x + 1 := by
  unfold varintSize
  rw [Wire.varintEnc_ge128 (by omega)]
  simp only [List.length_cons]
  rw [show 128 * x / 128 = x by omega]

theorem varintSize_two (x : Nat) : varintSize (2 * x) ≤ varintSize x + 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have := varintSize_mono (128 * x) (2 * x) (by omega)
    rw [varintSize_mul128 x (by omega)] at this
    exact this

theorem varintSize_add_le (a b : Nat) : varintSize (a + b) ≤ varintSize a + varintSize b := by
  have ha := varintSize_pos1 a
  have hb := varintSize_pos1 b
  by_cases h : a ≤ b
  · have h1 := varintSize_mono (2 * b) (a + b) (by omega)
    have h2 := varintSize_two b
    omega
  · have h1 := varintSize_mono (2 * a) (a + b) (by omega)
    have h2 := varintSize_two a
    omega

/-- A sub-message's cost grows by at most the bytes of its occurrence. -/
theorem optLenSize_le (o : Option Nat) (s' m : Nat) (hs : s' ≤ o.getD 0 + m) :
    optLenSize (some s') ≤ optLenSize o + varintSize m + m + 1 := by
  cases o with
  | none =>
    simp only [Option.getD_none] at hs
    have := varintSize_mono m s' (by omega)
    simp only [optLenSize]; omega
  | some s =>
    simp only [Option.getD_some] at hs
    have h1 := varintSize_mono (s + m) s' hs
    have h2 := varintSize_add_le s m
    simp only [optLenSize]; omega

theorem putRespStep_size {c c1 : PutRespC} {num wt : Nat} {r r1 : List w8}
    (h : putRespStep c num wt r = some (c1, r1)) :
    putRespSize c1 + r1.length ≤ putRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    rw [putRespStep_len c num hn] at h
    cases hl : Wire.readLen r with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨body, r'⟩ := p
      simp only [hl] at h
      obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
      obtain ⟨hs, -⟩ := readVarint_size hv
      have hbl : (r0.take m).length = m := by simp; omega
      rcases hn with rfl | rfl
      · simp only [putRespApplyK] at h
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
          simp only [putRespSize, Option.map_some, List.length_drop]
          omega
      · simp only [putRespApplyK] at h
        cases hd : kvDecodeInto (c.prevKv.getD kvEmpty) (r0.take m) with
        | none => simp [hd] at h
        | some k' =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := kvDecodeInto_size' hd
          rw [hbl] at h1
          have hE : kvSize kvEmpty = 0 := by simp [kvSize, kvEmpty, varSize, lenSize]
          have h1' : kvSize k' ≤ (c.prevKv.map kvSize).getD 0 + m := by
            cases hh : c.prevKv with
            | none =>
              rw [hh] at h1; simp only [Option.getD_none, hE] at h1
              simp only [Option.map_none, Option.getD_none]; omega
            | some k0 =>
              rw [hh] at h1; simp only [Option.getD_some] at h1
              simp only [Option.map_some, Option.getD_some]; omega
          have h2 := optLenSize_le _ _ m h1'
          simp only [putRespSize, Option.map_some, List.length_drop]
          omega
  · rw [putRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [putRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem putRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : PutRespC), bs.length ≤ n →
    putRespDecodeInto c bs = some c' → putRespSize c' ≤ putRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [putRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [putRespDecodeInto_nil] at h
      cases h; simp
    rw [putRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : putRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := putRespStep_size hst
        have hsuf := (putRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `PutResponse` is no bigger than its bytes.** -/
theorem putRespDecodeC_size {bs : List w8} {c : PutRespC} (h : putRespDecodeC bs = some c) :
    putRespSize c ≤ bs.length := by
  have := putRespDecodeInto_size bs.length bs putRespEmpty c (Nat.le_refl _) h
  simpa [putRespSize, putRespEmpty, optLenSize] using this

/-- The sub-messages' unknown fields are valid. -/
def putRespSubValid (c : PutRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k, c.prevKv = some k → ufWire kvSchema k.uf)

theorem putRespApplyK_valid {c c1 : PutRespC} {p : Nat × Wire.FVal} (hc : putRespSubValid c)
    (h : putRespApplyK c p = some c1) : putRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold putRespApplyK at h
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
    simp only [Option.some.injEq] at hx
    subst hx
    refine kvDecodeInto_uf ?_ hd
    cases hh : c.prevKv with
    | none => exact .nil
    | some k0 => exact hu2 k0 hh
  · cases h; exact ⟨hu1, hu2⟩

theorem putRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : PutRespC), putRespSubValid c →
    putRespFold (some c) ks = some c' → putRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [putRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [putRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : putRespApplyK c p with
    | none =>
      rw [h1] at h
      have := putRespFold_none ks
      simp only [putRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (putRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem putRespDecodeC_valid {bs : List w8} {c : PutRespC} (h : putRespDecodeC bs = some c) :
    putRespUfValid c := by
  unfold putRespDecodeC putRespDecodeInto at h
  cases hd : Wire.decode putRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : putRespFold (some putRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := putRespFold_valid p.1 putRespEmpty c' ⟨by simp [putRespEmpty], by simp [putRespEmpty]⟩ hf
      refine ⟨?_, hv.1, hv.2⟩
      simpa [putRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])


theorem putRespFoldD_some (d : Nat) (ks : List (Nat × Wire.FVal)) :
    ∀ oc x, putRespFoldD d oc ks = some x → putRespFold oc ks = some x := by
  induction ks with
  | nil => intro oc x h; exact h
  | cons p ks ih =>
    intro oc x h
    simp only [putRespFoldD, putRespFold, List.foldl_cons] at h ⊢
    cases oc with
    | none =>
      have := putRespFoldD_none d ks
      simp only [putRespFoldD] at this
      simp [this] at h
    | some c =>
      simp only [Option.bind_some] at h ⊢
      cases ha : putRespApplyKD d c p with
      | none =>
        rw [ha] at h
        have := putRespFoldD_none d ks
        simp only [putRespFoldD] at this
        rw [this] at h; cases h
      | some c1 =>
        rw [ha] at h
        rw [putRespApplyKD_some ha]
        exact ih _ _ h

/-- **What `PbModelDecode` at a depth decodes, the depth-free decoder decodes** (it fails more, never
differently). -/
theorem putRespDecodeD_some {d : Nat} {c x : _} {bs : List w8} (h : putRespDecodeD d c bs = some x) :
    putRespDecodeInto c bs = some x := by
  rcases d with _ | d
  · simp [putRespDecodeD] at h
  simp only [putRespDecodeD, putRespDecodeW] at h
  unfold putRespDecodeInto
  cases hd : Wire.decode putRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h ⊢
    cases hf : putRespFoldD d (some c) p.1 with
    | none => simp [hf] at h
    | some y =>
      rw [hf] at h
      rw [putRespFoldD_some d p.1 _ _ hf]
      exact h

/-! ## The depth a `PutResponse` needs -/

/-- **The nesting of a `PutResponse`**, itself included: 2 if it holds a sub-message, else 1 (the decoder's depth it
needs, `putRespDecodeD_enc`). -/
def putRespDepth (c : PutRespC) : Nat := if c.header.isSome || c.prevKv.isSome then 2 else 1

theorem putRespFoldD_other (d : Nat) (ks : List (Nat × Wire.FVal))
    (hn : ∀ p ∈ ks, ¬ ((p.1 = 1 ∨ p.1 = 2) ∧ p.2.wt = 2)) :
    ∀ oc, putRespFoldD d oc ks = putRespFold oc ks := by
  induction ks with
  | nil => intro oc; rfl
  | cons p ks ih =>
    intro oc
    simp only [putRespFoldD, putRespFold, List.foldl_cons] at ih ⊢
    have e : (fun c => putRespApplyKD d c p) = (fun c => putRespApplyK c p) := by
      funext c
      obtain ⟨n, v⟩ := p
      exact putRespApplyKD_other d c n v (hn _ (List.mem_cons_self ..))
    rw [show oc.bind (putRespApplyKD d · p) = oc.bind (putRespApplyK · p) from congrArg _ e]
    exact ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) _

theorem mem_boolF_fst {n : Nat} {b : Bool} {p : Nat × Wire.FVal} (h : p ∈ boolF n b) : p.1 = n := by
  unfold boolF at h; split at h <;> simp_all

theorem mem_varF_fst {n v : Nat} {p : Nat × Wire.FVal} (h : p ∈ varF n v) : p.1 = n := by
  unfold varF at h; split at h <;> simp_all

theorem putRespRecs_other (c : PutRespC) (h : (c.header.isSome || c.prevKv.isSome) = false) :
    ∀ p ∈ putRespRecs c, ¬ ((p.1 = 1 ∨ p.1 = 2) ∧ p.2.wt = 2) := by
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_false',
    List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  intro p hp
  simp only [putRespRecs, h1, h2, Wire.optF, List.map_nil, List.nil_append, List.append_nil,
    List.mem_append] at hp
  first
    | (simp at hp)
    | (have := mem_varF_fst hp; omega)
    | (rcases hp with hp | hp <;> first | (have := mem_boolF_fst hp; omega) | (have := mem_varF_fst hp; omega))

/-- **`PbModelDecode` at a depth its nesting allows decodes the encoding back.** -/
theorem putRespDecodeD_enc (d : Nat) (c : PutRespC) (hu : putRespUfValid c) (hs : putRespSize c < 2 ^ 63) (hd : putRespDepth c ≤ d) :
    putRespDecodeD d putRespEmpty (putRespEnc c) = some c := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by unfold putRespDepth at hd; split at hd <;> omega⟩
  rcases d with _ | d
  · have hh : (c.header.isSome || c.prevKv.isSome) = false := by
      unfold putRespDepth at hd
      cases hx : (c.header.isSome || c.prevKv.isSome) <;> simp_all
    have e := putRespDecodeC_enc c hu hs
    simp only [putRespDecodeC, putRespDecodeInto] at e
    simp only [putRespDecodeD, putRespDecodeW]
    rw [← e]
    unfold putRespEnc
    rw [Wire.decode_encode (putRespRecs_ok c hs) hu.1]
    simp only [Option.bind_some]
    rw [putRespFoldD_other 0 _ (putRespRecs_other c hh)]
  · rw [show d + 1 + 1 = d + 2 from rfl, putRespDecodeD_succ_succ]
    exact putRespDecodeC_enc c hu hs

end EtcdPb
end EtcdGrove
end Perennial
