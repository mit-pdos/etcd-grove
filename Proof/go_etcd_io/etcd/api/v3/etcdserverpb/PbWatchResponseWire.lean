/-
**The wire format of an `etcdserverpb.WatchResponse`** (#37 S4.3 batch G, 2026-12-04; by the S4.1 recipe:
`PbLeaseTimeToLiveResponseWire.lean`'s header, varints and a repeated field last, `PbRangeResponseWire.lean`'s
`bool`s and repeated message field, `PbAuthenticateResponseWire.lean`'s string): `header` (a `ResponseHeader`),
`watch_id` (`int64`), `created`, `canceled` (`bool`), `compact_revision` (`int64`), `cancel_reason` (a proto3
`string`), `fragment` (`bool`), `events` (`repeated mvccpb.Event`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  int64 watch_id = 2;  bool created = 3;  bool canceled = 4;
int64 compact_revision = 5;  string cancel_reason = 6;  bool fragment = 7;  repeated mvccpb.Event events = 11;`

The string is UTF-8-checked on both sides (as `AuthenticateResponse`'s `token`: a content **marshals** iff it is
valid UTF-8, the decoder refuses any other). The repeated field is written element by element, each as its own
record (`codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new `Event` per record, decoded
from the record's bytes alone (`consumeMessageSliceInfo`). An `Event`'s enum can re-encode into twice the bytes it
was read from (`PbEventWire.lean`'s header), so the decoded size is bounded by twice the input
(`watchRespDecodeC_size`), as `Event`'s and `WatchRequest`'s.

The decoder is modelled depth-free (`watchRespDecodeInto`): the generated `PbModelDecode` decodes an `Event` at
`depth - 1`, whose spec takes `2 ≤ depth`, so `WatchResponse`'s takes `3 ≤ depth` (as `LeaseTimeToLiveResponse`'s
takes `2 ≤ depth`); `proto.Unmarshal`'s 10000 meets it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEventWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- **A `WatchResponse`'s wire content**: the header's presence and content, the scalars, the string's bytes,
the events' contents in order, and the unknown fields' bytes. -/
structure WatchRespC where
  header : Option HdrC
  watchId : w64
  created : Bool
  canceled : Bool
  compactRevision : w64
  cancelReason : List w8
  fragment : Bool
  events : List EventC
  uf : List w8

/-! ### A repeated `Event` field (`eventRep*`) -/

/-- A repeated `Event` field numbered `num`: one record per element, in order. -/
def eventRepF (num : Nat) (es : List EventC) : List (Nat × Wire.FVal) := es.map fun e => (num, .len (eventEnc e))

/-- One element's record size. -/
def eventRecSize (e : EventC) : Nat := 1 + varintSize (eventSize e) + eventSize e

/-- A repeated `Event` field's size (a small field number: a one-byte tag). -/
def eventRepSize (es : List EventC) : Nat := (es.map eventRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def eventRec (num : Nat) (e : EventC) : List w8 := Wire.tag num 2 ++ (varintEnc (eventSize e) ++ eventEnc e)

theorem encFields_eventRepF (num : Nat) (es : List EventC) :
    Wire.encFields (eventRepF num es) = es.flatMap (eventRec num) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [eventRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      eventRec, eventEnc_length]

theorem eventRec_length (num : Nat) (h : num * 8 + 2 < 128) (e : EventC) :
    (eventRec num e).length = eventRecSize e := by
  simp [eventRec, eventRecSize, Wire.tag_length_small _ _ h, eventEnc_length, varintSize]
  omega

theorem flatMap_eventRec_length (num : Nat) (h : num * 8 + 2 < 128) (es : List EventC) :
    (es.flatMap (eventRec num)).length = eventRepSize es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, ih, eventRec_length num h, eventRepSize, List.map_cons,
      List.sum_cons]

theorem eventRepSize_take_succ (es : List EventC) (j : Nat) (e : EventC) (he : es[j]? = some e) :
    eventRepSize (es.take (j + 1)) = eventRepSize (es.take j) + eventRecSize e := by
  unfold eventRepSize
  rw [List.take_succ, he]
  simp

theorem flatMap_eventRec_take_succ (num : Nat) (es : List EventC) (j : Nat) (e : EventC)
    (he : es[j]? = some e) :
    (es.take (j + 1)).flatMap (eventRec num) = (es.take j).flatMap (eventRec num) ++ eventRec num e := by
  rw [List.take_succ, he]
  simp

theorem eventRepSize_append (es : List EventC) (e : EventC) :
    eventRepSize (es ++ [e]) = eventRepSize es + eventRecSize e := by
  simp [eventRepSize]

theorem eventRepSize_mem_le (es : List EventC) (e : EventC) (he : e ∈ es) : eventRecSize e ≤ eventRepSize es := by
  induction es with
  | nil => cases he
  | cons e' es ih =>
    simp only [eventRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 he with rfl | he
    · omega
    · have := ih he; omega

theorem eventRepSize_take_le (es : List EventC) (j : Nat) : eventRepSize (es.take j) ≤ eventRepSize es := by
  unfold eventRepSize
  conv => rhs; rw [← List.take_append_drop j es]
  rw [List.map_append, List.sum_append]; omega

/-- **protobuf's size of a `WatchResponse`.** -/
def watchRespSize (c : WatchRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize c.watchId + (if c.created then 2 else 0) +
    (if c.canceled then 2 else 0) + varSize c.compactRevision + EtcdPb.lenSize c.cancelReason +
    (if c.fragment then 2 else 0) + eventRepSize c.events + c.uf.length

def watchRespRecs (c : WatchRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat c.watchId) ++ boolF 3 c.created ++
    boolF 4 c.canceled ++ varF 5 (uint.nat c.compactRevision) ++ lenF 6 c.cancelReason ++
    boolF 7 c.fragment ++ eventRepF 11 c.events

/-- **The bytes protobuf-go writes for a `WatchResponse` holding `c`** (for a valid string). -/
def watchRespEnc (c : WatchRespC) : List w8 := Wire.encode (watchRespRecs c) c.uf

theorem watchRespEnc_length (c : WatchRespC) : (watchRespEnc c).length = watchRespSize c := by
  unfold watchRespEnc watchRespRecs watchRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_eventRepF,
    flatMap_eventRec_length 11 (by decide)]
  rw [varF_length_w64 2 (by decide), varF_length_w64 5 (by decide), boolF_length 3 (by decide),
    boolF_length 4 (by decide), boolF_length 7 (by decide), lenF_length 6 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

theorem encFields_boolF_ite (num : Nat) (b : Bool) :
    Wire.encFields (boolF num b) = (if b then Wire.tag num 0 ++ varintEnc 1 else []) := by
  unfold boolF
  cases b <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem encFields_lenF_ite (num : Nat) (s : List w8) :
    Wire.encFields (lenF num s) = (if s = [] then [] else Wire.tag num 2 ++ (varintEnc s.length ++ s)) := by
  unfold lenF
  by_cases hd : s = []
  · simp [hd, Wire.encFields]
  · rw [if_neg hd, if_neg hd]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **`watchRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem watchRespEnc_unfold (c : WatchRespC) :
    watchRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.watchId = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.watchId)) ++
      (if c.created then Wire.tag 3 0 ++ varintEnc 1 else []) ++
      (if c.canceled then Wire.tag 4 0 ++ varintEnc 1 else []) ++
      (if c.compactRevision = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.compactRevision)) ++
      (if c.cancelReason = [] then [] else
        Wire.tag 6 2 ++ (varintEnc c.cancelReason.length ++ c.cancelReason)) ++
      (if c.fragment then Wire.tag 7 0 ++ varintEnc 1 else []) ++
      c.events.flatMap (eventRec 11) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold watchRespEnc watchRespRecs Wire.encode
  simp only [Wire.encFields_append]
  rw [h1, encFields_varF_w64, encFields_varF_w64, encFields_boolF_ite, encFields_boolF_ite, encFields_boolF_ite,
    encFields_lenF_ite, encFields_eventRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes decoded
into the sub-message, allocated empty if nil; a scalar overwritten; the string overwritten if valid UTF-8; an
event decoded from the record's bytes alone and appended), or `none` where a sub-message's bytes do not decode or
the string is not UTF-8. -/
def watchRespApplyK (c : WatchRespC) (p : Nat × Wire.FVal) : Option WatchRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with watchId := BitVec.ofNat 64 n }
  | (3, .varint n) => some { c with created := decide (n ≠ 0) }
  | (4, .varint n) => some { c with canceled := decide (n ≠ 0) }
  | (5, .varint n) => some { c with compactRevision := BitVec.ofNat 64 n }
  | (6, .len bs) => if utf8Valid bs then some { c with cancelReason := bs } else none
  | (7, .varint n) => some { c with fragment := decide (n ≠ 0) }
  | (11, .len bs) => (eventDecodeInto eventEmpty bs).map fun e => { c with events := c.events ++ [e] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def watchRespFold (oc : Option WatchRespC) (ks : List (Nat × Wire.FVal)) : Option WatchRespC :=
  ks.foldl (fun oc p => oc.bind (watchRespApplyK · p)) oc

/-- **`bs` decoded into a `WatchResponse` holding `c`** (merging), or `none` where it errs. -/
def watchRespDecodeInto (c : WatchRespC) (bs : List w8) : Option WatchRespC :=
  (Wire.decode watchRespSchema bs).bind fun p =>
    (watchRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def watchRespEmpty : WatchRespC := ⟨none, 0, false, false, 0, [], false, [], []⟩

/-- **`proto.Unmarshal` into a `WatchResponse`.** -/
def watchRespDecodeC (bs : List w8) : Option WatchRespC := watchRespDecodeInto watchRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def watchRespStep (c : WatchRespC) (num wt : Nat) (bs : List w8) : Option (WatchRespC × List w8) :=
  if Wire.known watchRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (watchRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem watchRespFold_none (ks : List (Nat × Wire.FVal)) : watchRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [watchRespFold] using ih

theorem watchRespApplyK_uf {c c' : WatchRespC} {p : Nat × Wire.FVal}
    (h : watchRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold watchRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem watchRespApplyK_setuf (c : WatchRespC) (u : List w8) (p : Nat × Wire.FVal) :
    watchRespApplyK { c with uf := u } p =
      (watchRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold watchRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl
  · cases eventDecodeInto _ _ <;> rfl
  · rfl

theorem watchRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : WatchRespC) (u : List w8),
    watchRespFold (some { c with uf := u }) ks =
      (watchRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [watchRespFold, List.foldl_cons, Option.bind_some]
    rw [watchRespApplyK_setuf]
    cases h : watchRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (watchRespApplyK · p)) none ks = none :=
        watchRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [watchRespFold] at this
      exact this

theorem watchRespDecodeInto_nil (c : WatchRespC) : watchRespDecodeInto c [] = some c := by
  simp [watchRespDecodeInto, Wire.decode_nil, watchRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem watchRespDecodeInto_step (c : WatchRespC) (bs : List w8) (hne : bs ≠ []) :
    watchRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match watchRespStep c num wt r with
          | none => none
          | some (c', r') => watchRespDecodeInto c' r' := by
  unfold watchRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold watchRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : watchRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode watchRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, watchRespFold, List.foldl_cons, ha]
            have := watchRespFold_none p.1
            simp only [watchRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode watchRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, watchRespFold, List.foldl_cons, ha]
            have hu := watchRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (watchRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode watchRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [watchRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : watchRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def watchRespUfValid (c : WatchRespC) : Prop :=
  ufWire watchRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ e ∈ c.events, eventUfValid e)

theorem watchRespRecs_ok (c : WatchRespC) (hs : watchRespSize c < 2 ^ 63) :
    ∀ p ∈ watchRespRecs c, Wire.RecOk watchRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, cr, ca, y, s, fr, es, u⟩
  simp only [watchRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with ((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [watchRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold lenF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt], ?_⟩
      show s.length < 2 ^ 64
      have := length_le_lenSize s
      simp only [watchRespSize] at hs
      omega
  · unfold boolF at hp
    split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits]⟩
    · simp at hp
  · simp only [eventRepF, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, watchRespSchema, Wire.FVal.wt], ?_⟩
    show (eventEnc e).length < 2 ^ 64
    rw [eventEnc_length]
    have := eventRepSize_mem_le es e he
    simp only [watchRespSize] at hs
    unfold eventRecSize at this
    omega

theorem watchRespFold_append (oc : Option WatchRespC) (a b : List (Nat × Wire.FVal)) :
    watchRespFold oc (a ++ b) = watchRespFold (watchRespFold oc a) b := by
  simp [watchRespFold, List.foldl_append]

theorem watchRespFold_eventRep (es : List EventC) (he : ∀ e ∈ es, eventDecodeInto eventEmpty (eventEnc e) = some e) :
    ∀ c : WatchRespC, watchRespFold (some c) (eventRepF 11 es) = some { c with events := c.events ++ es } := by
  induction es with
  | nil => intro c; simp [watchRespFold, eventRepF]
  | cons e es ih =>
    intro c
    have h1 := he e (List.mem_cons_self ..)
    have := ih (fun e' he' => he e' (List.mem_cons_of_mem _ he')) { c with events := c.events ++ [e] }
    simp only [watchRespFold, eventRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      watchRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

theorem watchRespFold_var2 (x : w64) (c0 : WatchRespC) (h0 : c0.watchId = 0) :
    watchRespFold (some c0) (varF 2 (uint.nat x)) = some { c0 with watchId := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx
    simp only [show uint.nat (0 : w64) = 0 from rfl, ite_true, watchRespFold, List.foldl_nil]
    rcases c0 with ⟨⟩; simp_all
  · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
    simp only [this, ite_false, watchRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
      watchRespApplyK]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

theorem watchRespFold_var5 (x : w64) (c0 : WatchRespC) (h0 : c0.compactRevision = 0) :
    watchRespFold (some c0) (varF 5 (uint.nat x)) = some { c0 with compactRevision := x } := by
  unfold varF
  by_cases hx : x = 0
  · subst hx
    simp only [show uint.nat (0 : w64) = 0 from rfl, ite_true, watchRespFold, List.foldl_nil]
    rcases c0 with ⟨⟩; simp_all
  · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
    simp only [this, ite_false, watchRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
      watchRespApplyK]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [uint.nat]

theorem watchRespFold_bool3 (b : Bool) (c0 : WatchRespC) (h0 : c0.created = false) :
    watchRespFold (some c0) (boolF 3 b) = some { c0 with created := b } := by
  unfold boolF
  cases b
  · simp only [Bool.false_eq_true, ite_false, watchRespFold, List.foldl_nil]
    rcases c0 with ⟨⟩; simp_all
  · simp [watchRespFold, watchRespApplyK]

theorem watchRespFold_bool4 (b : Bool) (c0 : WatchRespC) (h0 : c0.canceled = false) :
    watchRespFold (some c0) (boolF 4 b) = some { c0 with canceled := b } := by
  unfold boolF
  cases b
  · simp only [Bool.false_eq_true, ite_false, watchRespFold, List.foldl_nil]
    rcases c0 with ⟨⟩; simp_all
  · simp [watchRespFold, watchRespApplyK]

theorem watchRespFold_bool7 (b : Bool) (c0 : WatchRespC) (h0 : c0.fragment = false) :
    watchRespFold (some c0) (boolF 7 b) = some { c0 with fragment := b } := by
  unfold boolF
  cases b
  · simp only [Bool.false_eq_true, ite_false, watchRespFold, List.foldl_nil]
    rcases c0 with ⟨⟩; simp_all
  · simp [watchRespFold, watchRespApplyK]

theorem watchRespFold_len6 (s : List w8) (hs : utf8Valid s = true) (c0 : WatchRespC) (h0 : c0.cancelReason = []) :
    watchRespFold (some c0) (lenF 6 s) = some { c0 with cancelReason := s } := by
  unfold lenF
  by_cases hd : s = []
  · subst hd
    simp only [ite_true, watchRespFold, List.foldl_nil]
    rcases c0 with ⟨⟩; simp_all
  · simp only [hd, ite_false, watchRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
      watchRespApplyK, hs, ite_true]

/-- **`proto.Unmarshal` decodes a `WatchResponse`'s encoding back to it**, its string valid UTF-8. -/
theorem watchRespDecodeC_enc (c : WatchRespC) (hu : watchRespUfValid c)
    (he : utf8Valid c.cancelReason = true) (hs : watchRespSize c < 2 ^ 63) :
    watchRespDecodeC (watchRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [watchRespDecodeC, watchRespDecodeInto, watchRespEnc,
    Wire.decode_encode (watchRespRecs_ok c hs) hu0]
  have hes : ∀ e ∈ c.events, eventDecodeInto eventEmpty (eventEnc e) = some e := by
    intro e hm
    have := eventRepSize_mem_le c.events e hm
    simp only [watchRespSize] at hs
    unfold eventRecSize at this
    exact eventDecodeC_enc e (hu2 e hm) (by omega)
  rcases c with ⟨h, x, cr, ca, y, s, fr, es, u⟩
  simp only at he hes
  simp only [Option.bind_some, watchRespRecs, watchRespFold_append]
  have e1 : watchRespFold (some watchRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { watchRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [watchRespFold, watchRespApplyK, watchRespEmpty, this, Wire.optF]
  rw [e1, watchRespFold_var2 x _ rfl, watchRespFold_bool3 cr _ rfl, watchRespFold_bool4 ca _ rfl,
    watchRespFold_var5 y _ rfl, watchRespFold_len6 s he _ rfl, watchRespFold_bool7 fr _ rfl,
    watchRespFold_eventRep es hes]
  simp [watchRespEmpty]

theorem watchRespStep_drop {c c' : WatchRespC} {num wt : Nat} {bs r : List w8}
    (h : watchRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold watchRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : watchRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_watchResp (num wt : Nat) :
    Wire.known watchRespSchema num wt = true ↔
      ((num = 1 ∨ num = 6 ∨ num = 11) ∧ wt = 2) ∨
        ((num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 7) ∧ wt = 0) := by
  simp only [Wire.known, watchRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro (⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl | rfl | rfl, rfl⟩) <;> decide

theorem watchRespStep_len (c : WatchRespC) (num : Nat) (hn : num = 1 ∨ num = 6 ∨ num = 11) (bs : List w8) :
    watchRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (watchRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold watchRespStep
  have : Wire.known watchRespSchema num 2 = true := (known_watchResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem watchRespStep_var (c : WatchRespC) (num : Nat) (hn : num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 7)
    (bs : List w8) :
    watchRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (watchRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold watchRespStep
  have : Wire.known watchRespSchema num 0 = true := (known_watchResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem watchRespStep_unknown (c : WatchRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 6 ∨ num = 11) ∧ wt = 2) ∨
      ((num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 7) ∧ wt = 0))) :
    watchRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold watchRespStep
  have : Wire.known watchRespSchema num wt = false := by
    cases hk : Wire.known watchRespSchema num wt
    · rfl
    · exact absurd ((known_watchResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- An event decoded from `m` bytes: its record at most twice them, with its tag and length. -/
theorem watchResp_eventRec_le (e : EventC) (m : Nat) (h : eventSize e ≤ 2 * m) :
    eventRecSize e ≤ 2 * (varintSize m + m) + 1 := by
  have h1 := varintSize_mono (2 * m) (eventSize e) h
  have h2 := varintSize_two m
  have h3 := varintSize_pos1 m
  unfold eventRecSize
  omega

theorem watchRespStep_size {c c1 : WatchRespC} {num wt : Nat} {r r1 : List w8}
    (h : watchRespStep c num wt r = some (c1, r1)) :
    watchRespSize c1 + 2 * r1.length ≤ watchRespSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 6 ∨ num = 11) ∧ wt = 2) ∨
      ((num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5 ∨ num = 7) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [watchRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl | rfl
        · simp only [watchRespApplyK] at h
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
            simp only [watchRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [watchRespApplyK] at h
          split at h
          · simp only [Option.some.injEq, Option.map_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := lenSize_le (r0.take m)
            rw [hbl] at hb
            simp only [watchRespSize, List.length_drop]
            omega
          · simp at h
        · simp only [watchRespApplyK] at h
          cases hd : eventDecodeInto eventEmpty (r0.take m) with
          | none => simp [hd] at h
          | some e' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := eventDecodeInto_size (r0.take m).length (r0.take m) eventEmpty e' (Nat.le_refl _) hd
            rw [hbl, eventSize_empty] at h1
            have h2 := watchResp_eventRec_le e' m (by omega)
            simp only [watchRespSize, eventRepSize_append, List.length_drop]
            omega
    · rw [watchRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl | rfl | rfl <;>
          simp only [watchRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [watchRespSize] <;> (repeat' split) <;> omega
  · rw [watchRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [watchRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `WatchResponse`**: its size grows by at most twice the input's length. -/
theorem watchRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : WatchRespC), bs.length ≤ n →
    watchRespDecodeInto c bs = some c' → watchRespSize c' ≤ watchRespSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [watchRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [watchRespDecodeInto_nil] at h
      cases h; simp
    rw [watchRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : watchRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := watchRespStep_size hst
        have hsuf := (watchRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem watchRespSize_empty : watchRespSize watchRespEmpty = 0 := by
  simp [watchRespSize, watchRespEmpty, optLenSize, varSize, EtcdPb.lenSize, eventRepSize]

/-- **`proto.Unmarshal`'s `WatchResponse` is no bigger than twice its bytes.** -/
theorem watchRespDecodeC_size {bs : List w8} {c : WatchRespC} (h : watchRespDecodeC bs = some c) :
    watchRespSize c ≤ 2 * bs.length := by
  have := watchRespDecodeInto_size bs.length bs watchRespEmpty c (Nat.le_refl _) h
  rw [watchRespSize_empty] at this
  omega

/-- The sub-messages' unknown fields are valid, and the string is UTF-8. -/
def watchRespSubValid (c : WatchRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ e ∈ c.events, eventUfValid e) ∧
    utf8Valid c.cancelReason = true

theorem watchRespApplyK_valid {c c1 : WatchRespC} {p : Nat × Wire.FVal} (hc : watchRespSubValid c)
    (h : watchRespApplyK c p = some c1) : watchRespSubValid c1 := by
  obtain ⟨hu1, hu2, hu3⟩ := hc
  unfold watchRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    refine ⟨?_, hu2, hu3⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hu1 h0 hh
  · cases h; exact ⟨hu1, hu2, hu3⟩
  · cases h; exact ⟨hu1, hu2, hu3⟩
  · cases h; exact ⟨hu1, hu2, hu3⟩
  · cases h; exact ⟨hu1, hu2, hu3⟩
  · split at h
    · cases h; exact ⟨hu1, hu2, by assumption⟩
    · cases h
  · cases h; exact ⟨hu1, hu2, hu3⟩
  · simp at h
    obtain ⟨e', hd, rfl⟩ := h
    refine ⟨hu1, ?_, hu3⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact eventDecodeInto_uf ⟨.nil, by simp [eventEmpty], by simp [eventEmpty]⟩ hd
  · cases h; exact ⟨hu1, hu2, hu3⟩

theorem watchRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : WatchRespC),
    watchRespSubValid c → watchRespFold (some c) ks = some c' → watchRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [watchRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [watchRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : watchRespApplyK c p with
    | none =>
      rw [h1] at h
      have := watchRespFold_none ks
      simp only [watchRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (watchRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
string is UTF-8. -/
theorem watchRespDecodeC_valid {bs : List w8} {c : WatchRespC} (h : watchRespDecodeC bs = some c) :
    watchRespUfValid c ∧ utf8Valid c.cancelReason = true := by
  unfold watchRespDecodeC watchRespDecodeInto at h
  cases hd : Wire.decode watchRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : watchRespFold (some watchRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := watchRespFold_valid p.1 watchRespEmpty c'
        (by simp [watchRespSubValid, watchRespEmpty, utf8Valid]) hf
      refine ⟨⟨?_, hv.1, hv.2.1⟩, hv.2.2⟩
      simpa [watchRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if nil),
a non-zero scalar, a set `bool` and a non-empty string overwrite, each of `src`'s events cloned and appended,
`src`'s unknown fields appended. -/
def watchRespMergeC (c src : WatchRespC) : WatchRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.watchId = 0 then c.watchId else src.watchId,
   src.created || c.created,
   src.canceled || c.canceled,
   if src.compactRevision = 0 then c.compactRevision else src.compactRevision,
   if src.cancelReason = [] then c.cancelReason else src.cancelReason,
   src.fragment || c.fragment,
   c.events ++ src.events,
   c.uf ++ src.uf⟩

theorem watchRespMergeC_empty (src : WatchRespC) : watchRespMergeC watchRespEmpty src = src := by
  rcases src with ⟨_ | h, x, cr, ca, y, s, fr, es, u⟩ <;>
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hs : s = [] <;>
    simp only [watchRespMergeC, watchRespEmpty, hdrMergeC_empty, hx, hy, hs, ite_true, ite_false,
      List.nil_append, Option.getD_none, Bool.or_false] <;>
    (try subst hx) <;> (try subst hy) <;> (try subst hs) <;> rfl

end EtcdPb
end EtcdGrove
end Perennial
