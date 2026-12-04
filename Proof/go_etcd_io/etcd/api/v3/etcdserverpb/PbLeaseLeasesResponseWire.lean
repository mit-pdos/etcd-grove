/-
**The wire format of an `etcdserverpb.LeaseLeasesResponse`** (#37 S4.3 batch D, 2026-12-03; by the S4.1 recipe:
`PbDeleteRangeResponseWire.lean` without its varint, the repeated message field's elements `LeaseStatus`es):
`header` (a `ResponseHeader`), `leases` (`repeated LeaseStatus`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  repeated LeaseStatus leases = 2;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`leases`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatusWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `LeaseLeasesResponse`'s wire content**: each sub-message's presence and content, and the unknown
fields' bytes. -/
structure LeaseLeasesRespC where
  header : Option HdrC
  leases : List LeaseStatusC
  uf : List w8

/-! ### A repeated `LeaseStatus` field (`leaseStatusRep*`, as `DeleteRangeResponse`'s `kvRep*`) -/

/-- A repeated `LeaseStatus` field numbered `num`: one record per element, in order. -/
def leaseStatusRepF (num : Nat) (ks : List LeaseStatusC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (leaseStatusEnc k))

/-- One element's record size. -/
def leaseStatusRecSize (k : LeaseStatusC) : Nat := 1 + varintSize (leaseStatusSize k) + leaseStatusSize k

/-- A repeated `LeaseStatus` field's size (a small field number: a one-byte tag). -/
def leaseStatusRepSize (ks : List LeaseStatusC) : Nat := (ks.map leaseStatusRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def leaseStatusRec (num : Nat) (k : LeaseStatusC) : List w8 := Wire.tag num 2 ++ (varintEnc (leaseStatusSize k) ++ leaseStatusEnc k)

theorem encFields_leaseStatusRepF (num : Nat) (ks : List LeaseStatusC) :
    Wire.encFields (leaseStatusRepF num ks) = ks.flatMap (leaseStatusRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [leaseStatusRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      leaseStatusRec, leaseStatusEnc_length]

theorem leaseStatusRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : LeaseStatusC) : (leaseStatusRec num k).length = leaseStatusRecSize k := by
  simp [leaseStatusRec, leaseStatusRecSize, Wire.tag_length_small _ _ h, leaseStatusEnc_length, varintSize]
  omega

theorem flatMap_leaseStatusRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List LeaseStatusC) :
    (ks.flatMap (leaseStatusRec num)).length = leaseStatusRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, leaseStatusRec_length num h, leaseStatusRepSize, List.map_cons,
      List.sum_cons]

theorem leaseStatusRepSize_take_succ (ks : List LeaseStatusC) (j : Nat) (k : LeaseStatusC) (hk : ks[j]? = some k) :
    leaseStatusRepSize (ks.take (j + 1)) = leaseStatusRepSize (ks.take j) + leaseStatusRecSize k := by
  unfold leaseStatusRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_leaseStatusRec_take_succ (num : Nat) (ks : List LeaseStatusC) (j : Nat) (k : LeaseStatusC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (leaseStatusRec num) = (ks.take j).flatMap (leaseStatusRec num) ++ leaseStatusRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `LeaseLeasesResponse`.** -/
def leaseLeasesRespSize (c : LeaseLeasesRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + leaseStatusRepSize c.leases + c.uf.length

def leaseLeasesRespRecs (c : LeaseLeasesRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ leaseStatusRepF 2 c.leases

/-- **The bytes protobuf-go writes for a `LeaseLeasesResponse` holding `c`.** -/
def leaseLeasesRespEnc (c : LeaseLeasesRespC) : List w8 := Wire.encode (leaseLeasesRespRecs c) c.uf

theorem leaseLeasesRespEnc_length (c : LeaseLeasesRespC) : (leaseLeasesRespEnc c).length = leaseLeasesRespSize c := by
  unfold leaseLeasesRespEnc leaseLeasesRespRecs leaseLeasesRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_leaseStatusRepF,
    flatMap_leaseStatusRec_length 2 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

/-- **`leaseLeasesRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseLeasesRespEnc_unfold (c : LeaseLeasesRespC) :
    leaseLeasesRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      c.leases.flatMap (leaseStatusRec 2) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold leaseLeasesRespEnc leaseLeasesRespRecs Wire.encode
  rw [Wire.encFields_append, h1, encFields_leaseStatusRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into the sub-message, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def leaseLeasesRespApplyK (c : LeaseLeasesRespC) (p : Nat × Wire.FVal) : Option LeaseLeasesRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .len bs) => (leaseStatusDecodeInto leaseStatusEmpty bs).map fun k => { c with leases := c.leases ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseLeasesRespFold (oc : Option LeaseLeasesRespC) (ks : List (Nat × Wire.FVal)) : Option LeaseLeasesRespC :=
  ks.foldl (fun oc p => oc.bind (leaseLeasesRespApplyK · p)) oc

/-- **`bs` decoded into a `LeaseLeasesResponse` holding `c`** (merging), or `none` where it errs. -/
def leaseLeasesRespDecodeInto (c : LeaseLeasesRespC) (bs : List w8) : Option LeaseLeasesRespC :=
  (Wire.decode leaseLeasesRespSchema bs).bind fun p =>
    (leaseLeasesRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseLeasesRespEmpty : LeaseLeasesRespC := ⟨none, [], []⟩

/-- **`proto.Unmarshal` into a `LeaseLeasesResponse`.** -/
def leaseLeasesRespDecodeC (bs : List w8) : Option LeaseLeasesRespC := leaseLeasesRespDecodeInto leaseLeasesRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseLeasesRespStep (c : LeaseLeasesRespC) (num wt : Nat) (bs : List w8) : Option (LeaseLeasesRespC × List w8) :=
  if Wire.known leaseLeasesRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseLeasesRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseLeasesRespFold_none (ks : List (Nat × Wire.FVal)) : leaseLeasesRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseLeasesRespFold] using ih

theorem leaseLeasesRespApplyK_uf {c c' : LeaseLeasesRespC} {p : Nat × Wire.FVal} (h : leaseLeasesRespApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold leaseLeasesRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem leaseLeasesRespApplyK_setuf (c : LeaseLeasesRespC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseLeasesRespApplyK { c with uf := u } p = (leaseLeasesRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseLeasesRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  · cases leaseStatusDecodeInto _ _ <;> rfl
  · rfl

theorem leaseLeasesRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseLeasesRespC) (u : List w8),
    leaseLeasesRespFold (some { c with uf := u }) ks = (leaseLeasesRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseLeasesRespFold, List.foldl_cons, Option.bind_some]
    rw [leaseLeasesRespApplyK_setuf]
    cases h : leaseLeasesRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseLeasesRespApplyK · p)) none ks = none := leaseLeasesRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseLeasesRespFold] at this
      exact this

theorem leaseLeasesRespFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseLeasesRespC),
    leaseLeasesRespFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [leaseLeasesRespFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [leaseLeasesRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseLeasesRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseLeasesRespFold_none ks
      simp only [leaseLeasesRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, leaseLeasesRespApplyK_uf h1]

theorem leaseLeasesRespDecodeInto_nil (c : LeaseLeasesRespC) : leaseLeasesRespDecodeInto c [] = some c := by
  simp [leaseLeasesRespDecodeInto, Wire.decode_nil, leaseLeasesRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseLeasesRespDecodeInto_step (c : LeaseLeasesRespC) (bs : List w8) (hne : bs ≠ []) :
    leaseLeasesRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseLeasesRespStep c num wt r with
          | none => none
          | some (c', r') => leaseLeasesRespDecodeInto c' r' := by
  unfold leaseLeasesRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseLeasesRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseLeasesRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseLeasesRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseLeasesRespFold, List.foldl_cons, ha]
            have := leaseLeasesRespFold_none p.1
            simp only [leaseLeasesRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseLeasesRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseLeasesRespFold, List.foldl_cons, ha]
            have hu := leaseLeasesRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseLeasesRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseLeasesRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseLeasesRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseLeasesRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseLeasesRespUfValid (c : LeaseLeasesRespC) : Prop :=
  ufWire leaseLeasesRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧
    (∀ k ∈ c.leases, ufWire leaseStatusSchema k.uf)

theorem leaseStatusRepSize_mem_le (ks : List LeaseStatusC) (k : LeaseStatusC) (hk : k ∈ ks) : leaseStatusRecSize k ≤ leaseStatusRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [leaseStatusRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem leaseLeasesRespRecs_ok (c : LeaseLeasesRespC) (hs : leaseLeasesRespSize c < 2 ^ 63) :
    ∀ p ∈ leaseLeasesRespRecs c, Wire.RecOk leaseLeasesRespSchema p := by
  intro p hp
  rcases c with ⟨h, ks, u⟩
  simp only [leaseLeasesRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, leaseLeasesRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [leaseLeasesRespSize, Option.map_some, optLenSize] at hs
      omega
  · simp only [leaseStatusRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, leaseLeasesRespSchema, Wire.FVal.wt], ?_⟩
    show (leaseStatusEnc k).length < 2 ^ 64
    rw [leaseStatusEnc_length]
    have := leaseStatusRepSize_mem_le ks k hk
    simp only [leaseLeasesRespSize] at hs
    unfold leaseStatusRecSize at this
    omega

theorem leaseLeasesRespFold_append (oc : Option LeaseLeasesRespC) (a b : List (Nat × Wire.FVal)) :
    leaseLeasesRespFold oc (a ++ b) = leaseLeasesRespFold (leaseLeasesRespFold oc a) b := by
  simp [leaseLeasesRespFold, List.foldl_append]

theorem leaseLeasesRespFold_leaseStatusRep (ks : List LeaseStatusC) (hk : ∀ k ∈ ks, leaseStatusDecodeInto leaseStatusEmpty (leaseStatusEnc k) = some k) :
    ∀ c : LeaseLeasesRespC, leaseLeasesRespFold (some c) (leaseStatusRepF 2 ks) = some { c with leases := c.leases ++ ks } := by
  induction ks with
  | nil => intro c; simp [leaseLeasesRespFold, leaseStatusRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with leases := c.leases ++ [k] }
    simp only [leaseLeasesRespFold, leaseStatusRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      leaseLeasesRespApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `LeaseLeasesResponse`'s encoding back to it.** -/
theorem leaseLeasesRespDecodeC_enc (c : LeaseLeasesRespC) (hu : leaseLeasesRespUfValid c) (hs : leaseLeasesRespSize c < 2 ^ 63) :
    leaseLeasesRespDecodeC (leaseLeasesRespEnc c) = some c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  rw [leaseLeasesRespDecodeC, leaseLeasesRespDecodeInto, leaseLeasesRespEnc,
    Wire.decode_encode (leaseLeasesRespRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.leases, leaseStatusDecodeInto leaseStatusEmpty (leaseStatusEnc k) = some k := by
    intro k hk
    have := leaseStatusRepSize_mem_le c.leases k hk
    simp only [leaseLeasesRespSize] at hs
    unfold leaseStatusRecSize at this
    exact leaseStatusDecodeC_enc k (hu2 k hk)
  rcases c with ⟨h, ks, u⟩
  simp only [Option.bind_some, leaseLeasesRespRecs, leaseLeasesRespFold_append]
  have e1 : leaseLeasesRespFold (some leaseLeasesRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { leaseLeasesRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [leaseLeasesRespFold, leaseLeasesRespApplyK, leaseLeasesRespEmpty, this, Wire.optF]
  rw [e1, leaseLeasesRespFold_leaseStatusRep ks hks]
  simp only [Option.map_some, Option.some.injEq, leaseLeasesRespEmpty, List.nil_append]

theorem leaseLeasesRespStep_drop {c c' : LeaseLeasesRespC} {num wt : Nat} {bs r : List w8}
    (h : leaseLeasesRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseLeasesRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseLeasesRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseLeasesResp (num wt : Nat) :
    Wire.known leaseLeasesRespSchema num wt = true ↔ (num = 1 ∨ num = 2) ∧ wt = 2 := by
  simp only [Wire.known, leaseLeasesRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseLeasesRespStep_len (c : LeaseLeasesRespC) (num : Nat) (hn : num = 1 ∨ num = 2) (bs : List w8) :
    leaseLeasesRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseLeasesRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseLeasesRespStep
  have : Wire.known leaseLeasesRespSchema num 2 = true := (known_leaseLeasesResp num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseLeasesRespStep_unknown (c : LeaseLeasesRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2) ∧ wt = 2)) :
    leaseLeasesRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseLeasesRespStep
  have : Wire.known leaseLeasesRespSchema num wt = false := by
    cases hk : Wire.known leaseLeasesRespSchema num wt
    · rfl
    · exact absurd ((known_leaseLeasesResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseStatusRepSize_append (ks : List LeaseStatusC) (k : LeaseStatusC) : leaseStatusRepSize (ks ++ [k]) = leaseStatusRepSize ks + leaseStatusRecSize k := by
  simp [leaseStatusRepSize]

theorem leaseLeasesRespStep_size {c c1 : LeaseLeasesRespC} {num wt : Nat} {r r1 : List w8}
    (h : leaseLeasesRespStep c num wt r = some (c1, r1)) :
    leaseLeasesRespSize c1 + r1.length ≤ leaseLeasesRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2) ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [leaseLeasesRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [leaseLeasesRespApplyK] at h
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
            simp only [leaseLeasesRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [leaseLeasesRespApplyK] at h
          cases hd : leaseStatusDecodeInto leaseStatusEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := leaseStatusDecodeInto_size (r0.take m).length (r0.take m) leaseStatusEmpty k' (Nat.le_refl _) hd
            rw [hbl] at h1
            have hE : leaseStatusSize leaseStatusEmpty = 0 := by simp [leaseStatusSize, leaseStatusEmpty]
            rw [hE] at h1
            have h2 := varintSize_mono m (leaseStatusSize k') (by omega)
            simp only [leaseLeasesRespSize, leaseStatusRepSize_append, leaseStatusRecSize, List.length_drop]
            omega
  · rw [leaseLeasesRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseLeasesRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseLeasesRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseLeasesRespC), bs.length ≤ n →
    leaseLeasesRespDecodeInto c bs = some c' → leaseLeasesRespSize c' ≤ leaseLeasesRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseLeasesRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseLeasesRespDecodeInto_nil] at h
      cases h; simp
    rw [leaseLeasesRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseLeasesRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseLeasesRespStep_size hst
        have hsuf := (leaseLeasesRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseLeasesResponse` is no bigger than its bytes.** -/
theorem leaseLeasesRespDecodeC_size {bs : List w8} {c : LeaseLeasesRespC} (h : leaseLeasesRespDecodeC bs = some c) :
    leaseLeasesRespSize c ≤ bs.length := by
  have := leaseLeasesRespDecodeInto_size bs.length bs leaseLeasesRespEmpty c (Nat.le_refl _) h
  simpa [leaseLeasesRespSize, leaseLeasesRespEmpty, optLenSize, leaseStatusRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def leaseLeasesRespSubValid (c : LeaseLeasesRespC) : Prop :=
  (∀ h, c.header = some h → ufWire respHeaderSchema h.uf) ∧ (∀ k ∈ c.leases, ufWire leaseStatusSchema k.uf)

theorem leaseLeasesRespApplyK_valid {c c1 : LeaseLeasesRespC} {p : Nat × Wire.FVal} (hc : leaseLeasesRespSubValid c)
    (h : leaseLeasesRespApplyK c p = some c1) : leaseLeasesRespSubValid c1 := by
  obtain ⟨hu1, hu2⟩ := hc
  unfold leaseLeasesRespApplyK at h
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
    · exact leaseStatusDecodeC_uf hd
  · cases h; exact ⟨hu1, hu2⟩

theorem leaseLeasesRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseLeasesRespC), leaseLeasesRespSubValid c →
    leaseLeasesRespFold (some c) ks = some c' → leaseLeasesRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseLeasesRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseLeasesRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseLeasesRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseLeasesRespFold_none ks
      simp only [leaseLeasesRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseLeasesRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem leaseLeasesRespDecodeC_valid {bs : List w8} {c : LeaseLeasesRespC} (h : leaseLeasesRespDecodeC bs = some c) :
    leaseLeasesRespUfValid c := by
  unfold leaseLeasesRespDecodeC leaseLeasesRespDecodeInto at h
  cases hd : Wire.decode leaseLeasesRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseLeasesRespFold (some leaseLeasesRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseLeasesRespFold_valid p.1 leaseLeasesRespEmpty c' (by simp [leaseLeasesRespSubValid, leaseLeasesRespEmpty]) hf
      refine ⟨?_, hv.1, hv.2⟩
      simpa [leaseLeasesRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
