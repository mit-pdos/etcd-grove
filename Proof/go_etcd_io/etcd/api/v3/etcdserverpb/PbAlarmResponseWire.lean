/-
**The wire format of an `etcdserverpb.AlarmResponse`** (#37 S4.3 batch I, 2026-12-04;
`PbLeaseLeasesResponseWire.lean` with `AlarmMember` elements; an element's enum can re-encode in twice its varint, so
the decoded size is at most twice the bytes, as `WatchResponse`'s `Event`s):
`header` (a `ResponseHeader`), `alarms` (`repeated AlarmMember`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated AlarmMember alarms = 2;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`alarms`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `AlarmResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure AlarmRespC where
  header : Option HdrC
  alarms : List AlarmMemC
  uf : List w8

/-! ### A repeated `AlarmMember` field (`alarmMemRep*`, as `DeleteRangeResponse`'s `kvRep*`) -/

/-- A repeated `AlarmMember` field numbered `num`: one record per element, in order. -/
def alarmMemRepF (num : Nat) (ks : List AlarmMemC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (alarmMemEnc k))

/-- One element's record size. -/
def alarmMemRecSize (k : AlarmMemC) : Nat := 1 + varintSize (alarmMemSize k) + alarmMemSize k

/-- A repeated `AlarmMember` field's size (a small field number: a one-byte tag). -/
def alarmMemRepSize (ks : List AlarmMemC) : Nat := (ks.map alarmMemRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def alarmMemRec (num : Nat) (k : AlarmMemC) : List w8 := Wire.tag num 2 ++ (varintEnc (alarmMemSize k) ++ alarmMemEnc k)

theorem encFields_alarmMemRepF (num : Nat) (ks : List AlarmMemC) :
    Wire.encFields (alarmMemRepF num ks) = ks.flatMap (alarmMemRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [alarmMemRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      alarmMemRec, alarmMemEnc_length]

theorem alarmMemRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : AlarmMemC) : (alarmMemRec num k).length = alarmMemRecSize k := by
  simp [alarmMemRec, alarmMemRecSize, Wire.tag_length_small _ _ h, alarmMemEnc_length, varintSize]
  omega

theorem flatMap_alarmMemRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List AlarmMemC) :
    (ks.flatMap (alarmMemRec num)).length = alarmMemRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, alarmMemRec_length num h, alarmMemRepSize, List.map_cons,
      List.sum_cons]

theorem alarmMemRepSize_take_succ (ks : List AlarmMemC) (j : Nat) (k : AlarmMemC) (hk : ks[j]? = some k) :
    alarmMemRepSize (ks.take (j + 1)) = alarmMemRepSize (ks.take j) + alarmMemRecSize k := by
  unfold alarmMemRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_alarmMemRec_take_succ (num : Nat) (ks : List AlarmMemC) (j : Nat) (k : AlarmMemC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (alarmMemRec num) = (ks.take j).flatMap (alarmMemRec num) ++ alarmMemRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `AlarmResponse`.** -/
def alarmRespSize (c : AlarmRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + alarmMemRepSize c.alarms + c.uf.length

def alarmRespRecs (c : AlarmRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ alarmMemRepF 2 c.alarms

/-- **The bytes protobuf-go writes for a `AlarmResponse` holding `c`.** -/
def alarmRespEnc (c : AlarmRespC) : List w8 := Wire.encode (alarmRespRecs c) c.uf

theorem alarmRespEnc_length (c : AlarmRespC) : (alarmRespEnc c).length = alarmRespSize c := by
  unfold alarmRespEnc alarmRespRecs alarmRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_alarmMemRepF,
    flatMap_alarmMemRec_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`alarmRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem alarmRespEnc_unfold (c : AlarmRespC) :
    alarmRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.alarms.flatMap (alarmMemRec 2) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold alarmRespEnc alarmRespRecs Wire.encode
  rw [Wire.encFields_append, h1, encFields_alarmMemRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def alarmRespApplyK (c : AlarmRespC) (p : Nat × Wire.FVal) : Option AlarmRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (alarmMemDecodeInto alarmMemEmpty bs).map fun k => { c with alarms := c.alarms ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def alarmRespFold (oc : Option AlarmRespC) (ks : List (Nat × Wire.FVal)) : Option AlarmRespC :=
  ks.foldl (fun oc p => oc.bind (alarmRespApplyK · p)) oc

/-- **`bs` decoded into a `AlarmResponse` holding `c`** (merging), or `none` where it errs. -/
def alarmRespDecodeInto (c : AlarmRespC) (bs : List w8) : Option AlarmRespC :=
  (Wire.decode alarmRespSchema bs).bind fun p =>
    (alarmRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def alarmRespEmpty : AlarmRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `AlarmResponse`.** -/
def alarmRespDecodeC (bs : List w8) : Option AlarmRespC := alarmRespDecodeInto alarmRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def alarmRespStep (c : AlarmRespC) (num wt : Nat) (bs : List w8) : Option (AlarmRespC × List w8) :=
  if Wire.known alarmRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (alarmRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem alarmRespFold_none (ks : List (Nat × Wire.FVal)) : alarmRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [alarmRespFold] using ih

theorem alarmRespApplyK_uf {c c' : AlarmRespC} {p : Nat × Wire.FVal} (h : alarmRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold alarmRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem alarmRespApplyK_setuf (c : AlarmRespC) (u : List w8) (p : Nat × Wire.FVal) :
    alarmRespApplyK { c with uf := u } p = (alarmRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold alarmRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases alarmMemDecodeInto _ _ <;> rfl
  · rfl

theorem alarmRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : AlarmRespC) (u : List w8),
    alarmRespFold (some { c with uf := u }) ks = (alarmRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [alarmRespFold, List.foldl_cons, Option.bind_some]
    rw [alarmRespApplyK_setuf]
    cases h : alarmRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (alarmRespApplyK · p)) none ks = none := alarmRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [alarmRespFold] at this
      exact this

theorem alarmRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AlarmRespC),
    alarmRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [alarmRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [alarmRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : alarmRespApplyK c p with
    | none =>
      rw [h1] at h
      have := alarmRespFold_none ks
      simp only [alarmRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, alarmRespApplyK_uf h1]

theorem alarmRespDecodeInto_nil (c : AlarmRespC) : alarmRespDecodeInto c [] = some c := by
  simp [alarmRespDecodeInto, Wire.decode_nil, alarmRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem alarmRespDecodeInto_step (c : AlarmRespC) (bs : List w8) (hne : bs ≠ []) :
    alarmRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match alarmRespStep c num wt r with
          | none => none
          | some (c', r') => alarmRespDecodeInto c' r' := by
  unfold alarmRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold alarmRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : alarmRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode alarmRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, alarmRespFold, List.foldl_cons, ha]
            have := alarmRespFold_none p.1
            simp only [alarmRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode alarmRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, alarmRespFold, List.foldl_cons, ha]
            have hu := alarmRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (alarmRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode alarmRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [alarmRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : alarmRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def alarmRespUfValid (c : AlarmRespC) : Prop :=
  ufWire alarmRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.alarms, ufWire alarmMemSchema k.uf)

theorem alarmMemRepSize_mem_le (ks : List AlarmMemC) (k : AlarmMemC) (hk : k ∈ ks) : alarmMemRecSize k ≤ alarmMemRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [alarmMemRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem alarmRespRecs_ok (c : AlarmRespC) (hs : alarmRespSize c < 2 ^ 63) :
    ∀ p ∈ alarmRespRecs c, Wire.RecOk alarmRespSchema p := by
  intro p hp
  rcases c with ⟨h, ks, u⟩
  simp only [alarmRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, alarmRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [alarmRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [alarmMemRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, alarmRespSchema, Wire.FVal.wt], ?_⟩
    show (alarmMemEnc k).length < 2 ^ 64
    rw [alarmMemEnc_length]
    have := alarmMemRepSize_mem_le ks k hk
    simp only [alarmRespSize] at hs
    unfold alarmMemRecSize at this
    omega

theorem alarmRespFold_append (oc : Option AlarmRespC) (a b : List (Nat × Wire.FVal)) :
    alarmRespFold oc (a ++ b) = alarmRespFold (alarmRespFold oc a) b := by
  simp [alarmRespFold, List.foldl_append]

theorem alarmRespFold_alarmMemRep (ks : List AlarmMemC) (hk : ∀ k ∈ ks, alarmMemDecodeInto alarmMemEmpty (alarmMemEnc k) = some k) :
    ∀ c : AlarmRespC, alarmRespFold (some c) (alarmMemRepF 2 ks) = some { c with alarms := c.alarms ++ ks } := by
  induction ks with
  | nil => intro c; simp [alarmRespFold, alarmMemRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with alarms := c.alarms ++ [k] }
    simp only [alarmRespFold, alarmMemRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      alarmRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `AlarmResponse`'s encoding back to it.** -/
theorem alarmRespDecodeC_enc (c : AlarmRespC) (hu : alarmRespUfValid c) (hs : alarmRespSize c < 2 ^ 63) :
    alarmRespDecodeC (alarmRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [alarmRespDecodeC, alarmRespDecodeInto, alarmRespEnc,
    Wire.decode_encode (alarmRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.alarms, alarmMemDecodeInto alarmMemEmpty (alarmMemEnc k) = some k := by
    intro k hk
    have := alarmMemRepSize_mem_le c.alarms k hk
    simp only [alarmRespSize] at hs
    unfold alarmMemRecSize at this
    exact alarmMemDecodeC_enc k (hu2 k hk)
  rcases c with ⟨h, ks, u⟩
  simp only [Option.bind_some, alarmRespRecs, alarmRespFold_append]
  have e1 : alarmRespFold (some alarmRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { alarmRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [alarmRespFold, alarmRespApplyK, alarmRespEmpty, this, Wire.optF]
  rw [e1, alarmRespFold_alarmMemRep ks hks]
  simp only [Option.map_some, Option.some.injEq, alarmRespEmpty, List.nil_append]

theorem alarmRespStep_drop {c c' : AlarmRespC} {num wt : Nat} {bs r : List w8}
    (h : alarmRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold alarmRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : alarmRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_alarmResp (num wt : Nat) :
    Wire.known alarmRespSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, alarmRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem alarmRespStep_len (c : AlarmRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    alarmRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (alarmRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold alarmRespStep
  have : Wire.known alarmRespSchema num 2 = true := (known_alarmResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem alarmRespStep_unknown (c : AlarmRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    alarmRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold alarmRespStep
  have : Wire.known alarmRespSchema num wt = false := by
    cases hk : Wire.known alarmRespSchema num wt
    · rfl
    · exact absurd ((known_alarmResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem alarmMemRepSize_append (ks : List AlarmMemC) (k : AlarmMemC) : alarmMemRepSize (ks ++ [k]) = alarmMemRepSize ks + alarmMemRecSize k := by
  simp [alarmMemRepSize]

/-- An element decoded from `m` bytes: its record at most twice them, with its tag and length (its enum's
re-encoding can be twice its varint: `alarmMemDecodeInto_size`). -/
theorem alarmResp_memRec_le (k : AlarmMemC) (m : Nat) (h : alarmMemSize k ≤ 2 * m) :
    alarmMemRecSize k ≤ 2 * (varintSize m + m) + 1 := by
  have h1 := varintSize_mono (2 * m) (alarmMemSize k) h
  have h2 := varintSize_two m
  have h3 := varintSize_pos1 m
  unfold alarmMemRecSize
  omega

/-- **One record**: the content's size grows by at most twice the bytes it consumed. -/
theorem alarmRespStep_size {c c1 : AlarmRespC} {num wt : Nat} {r r1 : List w8}
    (h : alarmRespStep c num wt r = some (c1, r1)) :
    alarmRespSize c1 + 2 * r1.length ≤ alarmRespSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [alarmRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [alarmRespApplyK] at h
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
            simp only [alarmRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [alarmRespApplyK] at h
          cases hd : alarmMemDecodeInto alarmMemEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := alarmMemDecodeInto_size (r0.take m).length (r0.take m) alarmMemEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            rw [alarmMemSize_empty] at h1
            have h2 := alarmResp_memRec_le k' m (by omega)
            simp only [alarmRespSize, alarmMemRepSize_append, List.length_drop]
            omega
  · rw [alarmRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [alarmRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem alarmRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : AlarmRespC), bs.length ≤ n →
    alarmRespDecodeInto c bs = some c' → alarmRespSize c' ≤ alarmRespSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [alarmRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [alarmRespDecodeInto_nil] at h
      cases h; simp
    rw [alarmRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : alarmRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := alarmRespStep_size hst
        have hsuf := (alarmRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `AlarmResponse` is no bigger than twice its bytes.** -/
theorem alarmRespDecodeC_size {bs : List w8} {c : AlarmRespC} (h : alarmRespDecodeC bs = some c) :
    alarmRespSize c ≤ 2 * bs.length := by
  have := alarmRespDecodeInto_size bs.length bs alarmRespEmpty c (Nat.le_refl _) h
  simpa [alarmRespSize, alarmRespEmpty, optLenSize, alarmMemRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def alarmRespSubValid (c : AlarmRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.alarms, ufWire alarmMemSchema k.uf)

theorem alarmRespApplyK_valid {c c1 : AlarmRespC} {p : Nat × Wire.FVal} (hc : alarmRespSubValid c)
    (h : alarmRespApplyK c p = some c1) : alarmRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold alarmRespApplyK at h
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
    · exact alarmMemDecodeC_uf hd
  · cases h; exact ⟨hu1, hu2⟩

theorem alarmRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : AlarmRespC), alarmRespSubValid c →
    alarmRespFold (some c) ks = some c' → alarmRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [alarmRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [alarmRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : alarmRespApplyK c p with
    | none =>
      rw [h1] at h
      have := alarmRespFold_none ks
      simp only [alarmRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (alarmRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem alarmRespDecodeC_valid {bs : List w8} {c : AlarmRespC} (h : alarmRespDecodeC bs = some c) :
    alarmRespUfValid c := by
  unfold alarmRespDecodeC alarmRespDecodeInto at h
  cases hd : Wire.decode alarmRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : alarmRespFold (some alarmRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := alarmRespFold_valid p.1 alarmRespEmpty c' (by simp [alarmRespSubValid, alarmRespEmpty]) hf
      refine ⟨?_, hv.1, hv.2⟩
      simpa [alarmRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
