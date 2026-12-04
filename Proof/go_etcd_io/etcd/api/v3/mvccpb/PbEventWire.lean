/-
**The wire format of an `mvccpb.Event`** (#37 S4.3 batch G, 2026-12-04): `PutResponse`'s
(`etcdserverpb/PbPutResponseWire.lean`: two optional message fields, both `KeyValue`s here) with an `int32`
enum before them (`RangeRequest`'s `sort_order`, `etcdserverpb/PbRangeRequestWire.lean`).

`api/mvccpb/kv.proto` (proto3): `EventType type = 1;  KeyValue kv = 2;  KeyValue prev_kv = 3;`

The enum is written iff non-zero, sign-extended to 64 bits (the generated `uint64(int64(m.Type))`), and
read truncated (`int32(v)`); its re-encoding can take twice the bytes it was read from, so the decoded
size is bounded by twice the input (`eventDecodeC_size`), as `RangeRequest`'s. A message field is written
iff its pointer is non-nil, and every occurrence decodes into the same sub-message (allocated at the
first), as `PutResponse`'s.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **An `Event`'s wire content**: its type, each sub-message's presence and content, and the unknown
fields' bytes. -/
structure EventC where
  type : w32
  kv : Option KvC
  prevKv : Option KvC
  uf : List w8

/-- **protobuf's size of an `Event`.** -/
def eventSize (c : EventC) : Nat :=
  varSize (W64 (sint.Z c.type)) + optLenSize (c.kv.map kvSize) + optLenSize (c.prevKv.map kvSize) +
    c.uf.length

def eventRecs (c : EventC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat (W64 (sint.Z c.type))) ++ Wire.optF 2 (fun k => .len (kvEnc k)) c.kv ++
    Wire.optF 3 (fun k => .len (kvEnc k)) c.prevKv

/-- **The bytes protobuf-go writes for an `Event` holding `c`.** -/
def eventEnc (c : EventC) : List w8 := Wire.encode (eventRecs c) c.uf

theorem eventEnc_length (c : EventC) : (eventEnc c).length = eventSize c := by
  rcases c with ⟨t, k, p, u⟩
  unfold eventEnc eventRecs eventSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide)]
  cases k <;> cases p <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, kvEnc_length, varintSize] <;> omega

/-- **`eventEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem eventEnc_unfold (c : EventC) :
    eventEnc c =
      (if W64 (sint.Z c.type) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z c.type)))) ++
      (match c.kv with
        | none => [] | some k => Wire.tag 2 2 ++ (varintEnc (kvSize k) ++ kvEnc k)) ++
      (match c.prevKv with
        | none => [] | some k => Wire.tag 3 2 ++ (varintEnc (kvSize k) ++ kvEnc k)) ++ c.uf := by
  rcases c with ⟨t, k, p, u⟩
  unfold eventEnc eventRecs Wire.encode
  simp only [Wire.encFields_append, rangeReq_encFields_varF]
  cases k <;> cases p <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, kvEnc_length]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s three known cases: the enum
truncated, a sub-message's bytes decoded into it, allocated empty if nil), or `none` where a
sub-message's bytes do not decode. -/
def eventApplyK (c : EventC) (p : Nat × Wire.FVal) : Option EventC :=
  match p with
  | (1, .varint n) => some { c with type := BitVec.ofNat 32 n }
  | (2, .len bs) => (kvDecodeInto (c.kv.getD kvEmpty) bs).map fun k => { c with kv := some k }
  | (3, .len bs) => (kvDecodeInto (c.prevKv.getD kvEmpty) bs).map fun k => { c with prevKv := some k }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def eventFold (oc : Option EventC) (ks : List (Nat × Wire.FVal)) : Option EventC :=
  ks.foldl (fun oc p => oc.bind (eventApplyK · p)) oc

/-- **`bs` decoded into an `Event` holding `c`** (merging), or `none` where it errs. -/
def eventDecodeInto (c : EventC) (bs : List w8) : Option EventC :=
  (Wire.decode eventSchema bs).bind fun p =>
    (eventFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def eventEmpty : EventC := ⟨0, none, none, []⟩

/-- **`proto.Unmarshal` into an `Event`.** -/
def eventDecodeC (bs : List w8) : Option EventC := eventDecodeInto eventEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def eventStep (c : EventC) (num wt : Nat) (bs : List w8) : Option (EventC × List w8) :=
  if Wire.known eventSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (eventApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem eventFold_none (ks : List (Nat × Wire.FVal)) : eventFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [eventFold] using ih

theorem eventApplyK_uf {c c' : EventC} {p : Nat × Wire.FVal} (h : eventApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold eventApplyK at h
  split at h
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem eventApplyK_setuf (c : EventC) (u : List w8) (p : Nat × Wire.FVal) :
    eventApplyK { c with uf := u } p = (eventApplyK c p).map fun c' => { c' with uf := u } := by
  unfold eventApplyK
  split
  · rfl
  · cases kvDecodeInto _ _ <;> rfl
  · cases kvDecodeInto _ _ <;> rfl
  · rfl

theorem eventFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : EventC) (u : List w8),
    eventFold (some { c with uf := u }) ks = (eventFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [eventFold, List.foldl_cons, Option.bind_some]
    rw [eventApplyK_setuf]
    cases h : eventApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (eventApplyK · p)) none ks = none := eventFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [eventFold] at this
      exact this

theorem eventFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : EventC),
    eventFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [eventFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [eventFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : eventApplyK c p with
    | none =>
      rw [h1] at h
      have := eventFold_none ks
      simp only [eventFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, eventApplyK_uf h1]

theorem eventDecodeInto_nil (c : EventC) : eventDecodeInto c [] = some c := by
  simp [eventDecodeInto, Wire.decode_nil, eventFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem eventDecodeInto_step (c : EventC) (bs : List w8) (hne : bs ≠ []) :
    eventDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match eventStep c num wt r with
          | none => none
          | some (c', r') => eventDecodeInto c' r' := by
  unfold eventDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold eventStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : eventApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode eventSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, eventFold, List.foldl_cons, ha]
            have := eventFold_none p.1
            simp only [eventFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode eventSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, eventFold, List.foldl_cons, ha]
            have hu := eventApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (eventApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode eventSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [eventFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : eventFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def eventUfValid (c : EventC) : Prop :=
  ufWire eventSchema c.uf ∧ (∀ k, c.kv = some k → ufWire kvSchema k.uf) ∧
    (∀ k, c.prevKv = some k → ufWire kvSchema k.uf)

theorem eventRecs_ok (c : EventC) (hs : eventSize c < 2 ^ 63) :
    ∀ p ∈ eventRecs c, Wire.RecOk eventSchema p := by
  intro p hp
  rcases c with ⟨t, k, q, u⟩
  simp only [eventRecs, Wire.optF, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact varF_ok' _ 1 (by decide) (by decide) (by decide) _ p hp
  · cases k with
    | none => simp at hp
    | some k =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, eventSchema, Wire.FVal.wt], ?_⟩
      show (kvEnc k).length < 2 ^ 64
      rw [kvEnc_length]
      simp only [eventSize, Option.map_some, optLenSize] at hs
      omega
  · cases q with
    | none => simp at hp
    | some k =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, eventSchema, Wire.FVal.wt], ?_⟩
      show (kvEnc k).length < 2 ^ 64
      rw [kvEnc_length]
      simp only [eventSize, Option.map_some, optLenSize] at hs
      omega

/-- The enum's record decodes to the enum. -/
theorem event_fold_type (t : w32) :
    List.foldl (fun oc p => oc.bind (eventApplyK · p)) (some eventEmpty)
      (varF 1 (uint.nat (W64 (sint.Z t)))) = some ⟨t, none, none, []⟩ := by
  unfold varF
  by_cases ht : t = 0
  · subst ht; rfl
  · rw [if_neg (fun h => ht ((rangeReq_sext_eq_zero t).1 ((uint_nat_eq_zero _).1 h)))]
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, eventApplyK, eventEmpty,
      rangeReq_ofNat_sext]

/-- **`proto.Unmarshal` decodes an `Event`'s encoding back to it.** -/
theorem eventDecodeC_enc (c : EventC) (hu : eventUfValid c) (hs : eventSize c < 2 ^ 63) :
    eventDecodeC (eventEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [eventDecodeC, eventDecodeInto, eventEnc, Wire.decode_encode (eventRecs_ok c hs) hu0]
  rcases c with ⟨t, k, q, u⟩
  simp only [Option.bind_some]
  have hsz := hs
  simp only [eventSize] at hsz
  unfold eventFold
  rw [eventRecs, List.foldl_append, List.foldl_append, event_fold_type]
  cases k <;> cases q <;> simp only [Wire.optF, List.foldl_nil, List.foldl_cons, Option.bind_some]
  · simp [eventEmpty]
  · rename_i k
    have hk : (kvSize k) < 2 ^ 63 := by simp [optLenSize] at hsz; omega
    have := kvDecodeInto_enc k (hu2 k rfl) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
    simp [eventApplyK, eventEmpty, this]
  · rename_i k
    have hk : (kvSize k) < 2 ^ 63 := by simp [optLenSize] at hsz; omega
    have := kvDecodeInto_enc k (hu1 k rfl) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
    simp [eventApplyK, eventEmpty, this]
  · rename_i k k'
    have hk : (kvSize k) < 2 ^ 63 := by simp [optLenSize] at hsz; omega
    have hk' : (kvSize k') < 2 ^ 63 := by simp [optLenSize] at hsz; omega
    have e1 := kvDecodeInto_enc k (hu1 k rfl) (by have := kvSize_key_le k; omega)
      (by have := kvSize_value_le k; omega)
    have e2 := kvDecodeInto_enc k' (hu2 k' rfl) (by have := kvSize_key_le k'; omega)
      (by have := kvSize_value_le k'; omega)
    simp [eventApplyK, eventEmpty, e1, e2]

theorem eventStep_drop {c c' : EventC} {num wt : Nat} {bs r : List w8}
    (h : eventStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold eventStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : eventApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_event (num wt : Nat) :
    Wire.known eventSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2) := by
  simp only [Wire.known, eventSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem eventStep_var (c : EventC) (bs : List w8) :
    eventStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with type := BitVec.ofNat 32 p.1 }, p.2) := by
  unfold eventStep
  have : Wire.known eventSchema 1 0 = true := (known_event 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem eventStep_len (c : EventC) (num : Nat) (hn : num = 2 ∨ num = 3) (bs : List w8) :
    eventStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (eventApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold eventStep
  have : Wire.known eventSchema num 2 = true := (known_event num 2).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem eventStep_unknown (c : EventC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2))) :
    eventStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold eventStep
  have : Wire.known eventSchema num wt = false := by
    cases hk : Wire.known eventSchema num wt
    · rfl
    · exact absurd ((known_event num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- A `KeyValue` field decoded from `m` bytes: its cost grows by at most its occurrence's bytes. -/
theorem event_kvStep_size (o : Option KvC) (k' : KvC) (m : Nat)
    (h1 : kvSize k' ≤ kvSize (o.getD kvEmpty) + m) :
    optLenSize (some (kvSize k')) ≤ optLenSize (o.map kvSize) + varintSize m + m + 1 := by
  have hE : kvSize kvEmpty = 0 := by simp [kvSize, kvEmpty, varSize, lenSize]
  have h1' : kvSize k' ≤ (o.map kvSize).getD 0 + m := by
    cases o with
    | none => simp only [Option.getD_none, hE] at h1; simp only [Option.map_none, Option.getD_none]; omega
    | some k0 => simp only [Option.getD_some] at h1; simp only [Option.map_some, Option.getD_some]; omega
  exact optLenSize_le _ _ m h1'

/-- **One record**: the content's size grows by at most twice the bytes it consumed (the enum's
re-encoding can be twice its varint: `rangeReq_sextSize_le`). -/
theorem eventStep_size {c c1 : EventC} {num wt : Nat} {r r1 : List w8}
    (h : eventStep c num wt r = some (c1, r1)) :
    eventSize c1 + 2 * r1.length ≤ eventSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ ((num = 2 ∨ num = 3) ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨hn, rfl⟩
    · rw [eventStep_var c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have hpx := varintSize_pos1 x
        have h32 := rangeReq_sextSize_le x
        simp only [eventSize]
        omega
    · rw [eventStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [eventApplyK] at h
          cases hd : kvDecodeInto (c.kv.getD kvEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := kvDecodeInto_size' hd
            rw [hbl] at h1
            have h2 := event_kvStep_size _ _ m h1
            simp only [eventSize, Option.map_some, List.length_drop]
            omega
        · simp only [eventApplyK] at h
          cases hd : kvDecodeInto (c.prevKv.getD kvEmpty) (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := kvDecodeInto_size' hd
            rw [hbl] at h1
            have h2 := event_kvStep_size _ _ m h1
            simp only [eventSize, Option.map_some, List.length_drop]
            omega
  · rw [eventStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [eventSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into an `Event`**: its size grows by at most twice the input's length. -/
theorem eventDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : EventC), bs.length ≤ n →
    eventDecodeInto c bs = some c' → eventSize c' ≤ eventSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [eventDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [eventDecodeInto_nil] at h
      cases h; simp
    rw [eventDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : eventStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := eventStep_size hst
        have hsuf := (eventStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem eventSize_empty : eventSize eventEmpty = 0 := by
  simp [eventSize, eventEmpty, varSize, optLenSize]

/-- **`proto.Unmarshal`'s `Event` is no bigger than twice its bytes.** -/
theorem eventDecodeC_size {bs : List w8} {c : EventC} (h : eventDecodeC bs = some c) :
    eventSize c ≤ 2 * bs.length := by
  have := eventDecodeInto_size bs.length bs eventEmpty c (Nat.le_refl _) h
  rw [eventSize_empty] at this
  omega

/-- The sub-messages' unknown fields are valid. -/
def eventSubValid (c : EventC) : Prop :=
  (∀ k, c.kv = some k → ufWire kvSchema k.uf) ∧ (∀ k, c.prevKv = some k → ufWire kvSchema k.uf)

theorem eventApplyK_valid {c c1 : EventC} {p : Nat × Wire.FVal} (hc : eventSubValid c)
    (h : eventApplyK c p = some c1) : eventSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold eventApplyK at h
  split at h
  · cases h; exact ⟨hu1, hu2⟩
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    refine ⟨?_, hu2⟩
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine kvDecodeInto_uf ?_ hd
    cases hh : c.kv with
    | none => exact .nil
    | some k0 => exact hu1 k0 hh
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

theorem eventFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : EventC), eventSubValid c →
    eventFold (some c) ks = some c' → eventSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [eventFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [eventFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : eventApplyK c p with
    | none =>
      rw [h1] at h
      have := eventFold_none ks
      simp only [eventFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (eventApplyK_valid hc h1) h

/-- **Decoding into an `Event` keeps its unknown fields, at every level, as the decoder leaves them.** -/
theorem eventDecodeInto_uf {bs : List w8} {c c' : EventC} (hc : eventUfValid c)
    (h : eventDecodeInto c bs = some c') : eventUfValid c' := by
  unfold eventDecodeInto at h
  cases hd : Wire.decode eventSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : eventFold (some c) p.1 with
    | none => simp [hf] at h
    | some c1 =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := eventFold_valid p.1 c c1 ⟨hc.2.1, hc.2.2⟩ hf
      refine ⟨?_, hv.1, hv.2⟩
      exact ufWire_append hc.1 (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem eventDecodeC_valid {bs : List w8} {c : EventC} (h : eventDecodeC bs = some c) :
    eventUfValid c :=
  eventDecodeInto_uf ⟨by simp [eventEmpty]; exact .nil, by simp [eventEmpty], by simp [eventEmpty]⟩ h

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-zero type copied, a present sub-message of
`src` merged into `c`'s (allocated empty if nil), `src`'s unknown fields appended. -/
def eventMergeC (c src : EventC) : EventC :=
  ⟨if src.type = 0 then c.type else src.type,
   match src.kv with
    | none => c.kv | some sk => some (kvMergeC (c.kv.getD kvEmpty) sk),
   match src.prevKv with
    | none => c.prevKv | some sk => some (kvMergeC (c.prevKv.getD kvEmpty) sk),
   c.uf ++ src.uf⟩

theorem eventMergeC_empty (src : EventC) : eventMergeC eventEmpty src = src := by
  rcases src with ⟨t, _ | k, _ | k', u⟩ <;>
    simp only [eventMergeC, eventEmpty, kvMergeC_empty, rangeReq_ite_z32, List.nil_append,
      Option.getD_none]

/-! ## The enum's size, as the generated `PbModelSize` computes it -/

theorem event_varSize_le (t : w32) : varSize (W64 (sint.Z t)) ≤ 11 := by
  unfold varSize
  split
  · omega
  · have e : uint.nat (W64 (sint.Z t)) = (uint.Z (W64 (sint.Z t))).toNat := rfl
    have := rangeReq_varintSize_lt_two_pow_64 (uint.nat (W64 (sint.Z t)))
      (by rw [e]; simp only [uint.Z]; have := (W64 (sint.Z t)).isLt; omega)
    omega

end EtcdPb
end EtcdGrove
end Perennial
