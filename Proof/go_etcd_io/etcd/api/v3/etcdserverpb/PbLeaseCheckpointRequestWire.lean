/-
**The wire format of an `etcdserverpb.LeaseCheckpointRequest`** (#37 IRR step 1, 2026-12-04; by the S4.1 recipe:
`PbLeaseLeasesResponseWire.lean` without its `Header`, the elements `LeaseCheckpoint`s): `checkpoints`
(`repeated LeaseCheckpoint`).

`api/etcdserverpb/rpc.proto` (proto3):
`repeated LeaseCheckpoint checkpoints = 1;`

A repeated message field is written element by element, in order, each as its own record (its tag, its
size, its encoding: `codec_field.go`'s `appendMessageSliceInfo`); the decoder appends one new sub-message
per record (`consumeMessageSliceInfo`: a fresh element decoded from the record's bytes alone, unlike a
singular message field's merge). The content holds the elements' contents in order (`checkpoints`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `LeaseCheckpointRequest`'s wire content**: the elements' contents in order, and the unknown fields'
bytes. -/
structure LeaseCheckpointReqC where
  checkpoints : List LeaseCheckpointC
  uf : List w8

/-! ### A repeated `LeaseCheckpoint` field (`leaseCheckpointRep*`, as `DeleteRangeResponse`'s `kvRep*`) -/

/-- A repeated `LeaseCheckpoint` field numbered `num`: one record per element, in order. -/
def leaseCheckpointRepF (num : Nat) (ks : List LeaseCheckpointC) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len (leaseCheckpointEnc k))

/-- One element's record size. -/
def leaseCheckpointRecSize (k : LeaseCheckpointC) : Nat := 1 + varintSize (leaseCheckpointSize k) + leaseCheckpointSize k

/-- A repeated `LeaseCheckpoint` field's size (a small field number: a one-byte tag). -/
def leaseCheckpointRepSize (ks : List LeaseCheckpointC) : Nat := (ks.map leaseCheckpointRecSize).sum

/-- One element's record, as the generated `PbModelAppend` writes it. -/
def leaseCheckpointRec (num : Nat) (k : LeaseCheckpointC) : List w8 := Wire.tag num 2 ++ (varintEnc (leaseCheckpointSize k) ++ leaseCheckpointEnc k)

theorem encFields_leaseCheckpointRepF (num : Nat) (ks : List LeaseCheckpointC) :
    Wire.encFields (leaseCheckpointRepF num ks) = ks.flatMap (leaseCheckpointRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [leaseCheckpointRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      leaseCheckpointRec, leaseCheckpointEnc_length]

theorem leaseCheckpointRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : LeaseCheckpointC) : (leaseCheckpointRec num k).length = leaseCheckpointRecSize k := by
  simp [leaseCheckpointRec, leaseCheckpointRecSize, Wire.tag_length_small _ _ h, leaseCheckpointEnc_length, varintSize]
  omega

theorem flatMap_leaseCheckpointRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List LeaseCheckpointC) :
    (ks.flatMap (leaseCheckpointRec num)).length = leaseCheckpointRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, leaseCheckpointRec_length num h, leaseCheckpointRepSize, List.map_cons,
      List.sum_cons]

theorem leaseCheckpointRepSize_take_succ (ks : List LeaseCheckpointC) (j : Nat) (k : LeaseCheckpointC) (hk : ks[j]? = some k) :
    leaseCheckpointRepSize (ks.take (j + 1)) = leaseCheckpointRepSize (ks.take j) + leaseCheckpointRecSize k := by
  unfold leaseCheckpointRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_leaseCheckpointRec_take_succ (num : Nat) (ks : List LeaseCheckpointC) (j : Nat) (k : LeaseCheckpointC) (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (leaseCheckpointRec num) = (ks.take j).flatMap (leaseCheckpointRec num) ++ leaseCheckpointRec num k := by
  rw [List.take_succ, hk]
  simp

/-- **protobuf's size of a `LeaseCheckpointRequest`.** -/
def leaseCheckpointReqSize (c : LeaseCheckpointReqC) : Nat :=
  leaseCheckpointRepSize c.checkpoints + c.uf.length

def leaseCheckpointReqRecs (c : LeaseCheckpointReqC) : List (Nat × Wire.FVal) :=
  leaseCheckpointRepF 1 c.checkpoints

/-- **The bytes protobuf-go writes for a `LeaseCheckpointRequest` holding `c`.** -/
def leaseCheckpointReqEnc (c : LeaseCheckpointReqC) : List w8 := Wire.encode (leaseCheckpointReqRecs c) c.uf

theorem leaseCheckpointReqEnc_length (c : LeaseCheckpointReqC) : (leaseCheckpointReqEnc c).length = leaseCheckpointReqSize c := by
  unfold leaseCheckpointReqEnc leaseCheckpointReqRecs leaseCheckpointReqSize
  simp only [Wire.encode_length, List.length_append, encFields_leaseCheckpointRepF,
    flatMap_leaseCheckpointRec_length 1 (by decide)]

/-- **`leaseCheckpointReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseCheckpointReqEnc_unfold (c : LeaseCheckpointReqC) :
    leaseCheckpointReqEnc c = c.checkpoints.flatMap (leaseCheckpointRec 1) ++ c.uf := by
  unfold leaseCheckpointReqEnc leaseCheckpointReqRecs Wire.encode
  rw [encFields_leaseCheckpointRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the bytes
decoded into a new element, appended), or `none` where the element's bytes do not decode. -/
def leaseCheckpointReqApplyK (c : LeaseCheckpointReqC) (p : Nat × Wire.FVal) : Option LeaseCheckpointReqC :=
  match p with
  | (1, .len bs) => (leaseCheckpointDecodeInto leaseCheckpointEmpty bs).map fun k => { c with checkpoints := c.checkpoints ++ [k] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseCheckpointReqFold (oc : Option LeaseCheckpointReqC) (ks : List (Nat × Wire.FVal)) : Option LeaseCheckpointReqC :=
  ks.foldl (fun oc p => oc.bind (leaseCheckpointReqApplyK · p)) oc

/-- **`bs` decoded into a `LeaseCheckpointRequest` holding `c`** (merging), or `none` where it errs. -/
def leaseCheckpointReqDecodeInto (c : LeaseCheckpointReqC) (bs : List w8) : Option LeaseCheckpointReqC :=
  (Wire.decode leaseCheckpointReqSchema bs).bind fun p =>
    (leaseCheckpointReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseCheckpointReqEmpty : LeaseCheckpointReqC := ⟨[], []⟩

/-- **`proto.Unmarshal` into a `LeaseCheckpointRequest`.** -/
def leaseCheckpointReqDecodeC (bs : List w8) : Option LeaseCheckpointReqC := leaseCheckpointReqDecodeInto leaseCheckpointReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseCheckpointReqStep (c : LeaseCheckpointReqC) (num wt : Nat) (bs : List w8) : Option (LeaseCheckpointReqC × List w8) :=
  if Wire.known leaseCheckpointReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseCheckpointReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseCheckpointReqFold_none (ks : List (Nat × Wire.FVal)) : leaseCheckpointReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseCheckpointReqFold] using ih

theorem leaseCheckpointReqApplyK_uf {c c' : LeaseCheckpointReqC} {p : Nat × Wire.FVal} (h : leaseCheckpointReqApplyK c p = some c') :
    c'.uf = c.uf := by
  unfold leaseCheckpointReqApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem leaseCheckpointReqApplyK_setuf (c : LeaseCheckpointReqC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseCheckpointReqApplyK { c with uf := u } p = (leaseCheckpointReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseCheckpointReqApplyK
  split
  · cases leaseCheckpointDecodeInto _ _ <;> rfl
  · rfl

theorem leaseCheckpointReqFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseCheckpointReqC) (u : List w8),
    leaseCheckpointReqFold (some { c with uf := u }) ks = (leaseCheckpointReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseCheckpointReqFold, List.foldl_cons, Option.bind_some]
    rw [leaseCheckpointReqApplyK_setuf]
    cases h : leaseCheckpointReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseCheckpointReqApplyK · p)) none ks = none := leaseCheckpointReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseCheckpointReqFold] at this
      exact this

theorem leaseCheckpointReqFold_uf (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseCheckpointReqC),
    leaseCheckpointReqFold (some c) ks = some c' → c'.uf = c.uf := by
  induction ks with
  | nil => intro c c' h; simp [leaseCheckpointReqFold] at h; subst h; rfl
  | cons p ks ih =>
    intro c c' h
    simp only [leaseCheckpointReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseCheckpointReqApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseCheckpointReqFold_none ks
      simp only [leaseCheckpointReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      rw [ih c1 c' h, leaseCheckpointReqApplyK_uf h1]

theorem leaseCheckpointReqDecodeInto_nil (c : LeaseCheckpointReqC) : leaseCheckpointReqDecodeInto c [] = some c := by
  simp [leaseCheckpointReqDecodeInto, Wire.decode_nil, leaseCheckpointReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseCheckpointReqDecodeInto_step (c : LeaseCheckpointReqC) (bs : List w8) (hne : bs ≠ []) :
    leaseCheckpointReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseCheckpointReqStep c num wt r with
          | none => none
          | some (c', r') => leaseCheckpointReqDecodeInto c' r' := by
  unfold leaseCheckpointReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseCheckpointReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseCheckpointReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseCheckpointReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseCheckpointReqFold, List.foldl_cons, ha]
            have := leaseCheckpointReqFold_none p.1
            simp only [leaseCheckpointReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseCheckpointReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseCheckpointReqFold, List.foldl_cons, ha]
            have hu := leaseCheckpointReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseCheckpointReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseCheckpointReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseCheckpointReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseCheckpointReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseCheckpointReqUfValid (c : LeaseCheckpointReqC) : Prop :=
  ufWire leaseCheckpointReqSchema c.uf ∧ (∀ k ∈ c.checkpoints, ufWire leaseCheckpointSchema k.uf)

theorem leaseCheckpointRepSize_mem_le (ks : List LeaseCheckpointC) (k : LeaseCheckpointC) (hk : k ∈ ks) : leaseCheckpointRecSize k ≤ leaseCheckpointRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [leaseCheckpointRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

theorem leaseCheckpointReqRecs_ok (c : LeaseCheckpointReqC) (hs : leaseCheckpointReqSize c < 2 ^ 63) :
    ∀ p ∈ leaseCheckpointReqRecs c, Wire.RecOk leaseCheckpointReqSchema p := by
  intro p hp
  rcases c with ⟨ks, u⟩
  simp only [leaseCheckpointReqRecs] at hp
  simp only [leaseCheckpointRepF, List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  refine ⟨by simp, by simp, by simp [Wire.known, leaseCheckpointReqSchema, Wire.FVal.wt], ?_⟩
  show (leaseCheckpointEnc k).length < 2 ^ 64
  rw [leaseCheckpointEnc_length]
  have := leaseCheckpointRepSize_mem_le ks k hk
  simp only [leaseCheckpointReqSize] at hs
  unfold leaseCheckpointRecSize at this
  omega

theorem leaseCheckpointReqFold_append (oc : Option LeaseCheckpointReqC) (a b : List (Nat × Wire.FVal)) :
    leaseCheckpointReqFold oc (a ++ b) = leaseCheckpointReqFold (leaseCheckpointReqFold oc a) b := by
  simp [leaseCheckpointReqFold, List.foldl_append]

theorem leaseCheckpointReqFold_leaseCheckpointRep (ks : List LeaseCheckpointC) (hk : ∀ k ∈ ks, leaseCheckpointDecodeInto leaseCheckpointEmpty (leaseCheckpointEnc k) = some k) :
    ∀ c : LeaseCheckpointReqC, leaseCheckpointReqFold (some c) (leaseCheckpointRepF 1 ks) = some { c with checkpoints := c.checkpoints ++ ks } := by
  induction ks with
  | nil => intro c; simp [leaseCheckpointReqFold, leaseCheckpointRepF]
  | cons k ks ih =>
    intro c
    have h1 := hk k (List.mem_cons_self ..)
    have := ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) { c with checkpoints := c.checkpoints ++ [k] }
    simp only [leaseCheckpointReqFold, leaseCheckpointRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      leaseCheckpointReqApplyK, h1, Option.map_some] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `LeaseCheckpointRequest`'s encoding back to it.** -/
theorem leaseCheckpointReqDecodeC_enc (c : LeaseCheckpointReqC) (hu : leaseCheckpointReqUfValid c) (hs : leaseCheckpointReqSize c < 2 ^ 63) :
    leaseCheckpointReqDecodeC (leaseCheckpointReqEnc c) = some c := by
  obtain ⟨hu0, hu2⟩ := hu
  rw [leaseCheckpointReqDecodeC, leaseCheckpointReqDecodeInto, leaseCheckpointReqEnc,
    Wire.decode_encode (leaseCheckpointReqRecs_ok c hs) hu0]
  have hks : ∀ k ∈ c.checkpoints, leaseCheckpointDecodeInto leaseCheckpointEmpty (leaseCheckpointEnc k) = some k := by
    intro k hk
    have := leaseCheckpointRepSize_mem_le c.checkpoints k hk
    simp only [leaseCheckpointReqSize] at hs
    unfold leaseCheckpointRecSize at this
    exact leaseCheckpointDecodeC_enc k (hu2 k hk)
  rcases c with ⟨ks, u⟩
  simp only [Option.bind_some, leaseCheckpointReqRecs]
  rw [leaseCheckpointReqFold_leaseCheckpointRep ks hks]
  simp only [Option.map_some, Option.some.injEq, leaseCheckpointReqEmpty, List.nil_append]

theorem leaseCheckpointReqStep_drop {c c' : LeaseCheckpointReqC} {num wt : Nat} {bs r : List w8}
    (h : leaseCheckpointReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseCheckpointReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseCheckpointReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseCheckpointReq (num wt : Nat) :
    Wire.known leaseCheckpointReqSchema num wt = true ↔ num = 1 ∧ wt = 2 := by
  simp only [Wire.known, leaseCheckpointReqSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseCheckpointReqStep_len (c : LeaseCheckpointReqC) (num : Nat) (hn : num = 1) (bs : List w8) :
    leaseCheckpointReqStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseCheckpointReqApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseCheckpointReqStep
  have : Wire.known leaseCheckpointReqSchema num 2 = true := (known_leaseCheckpointReq num 2).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseCheckpointReqStep_unknown (c : LeaseCheckpointReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 2)) :
    leaseCheckpointReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseCheckpointReqStep
  have : Wire.known leaseCheckpointReqSchema num wt = false := by
    cases hk : Wire.known leaseCheckpointReqSchema num wt
    · rfl
    · exact absurd ((known_leaseCheckpointReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseCheckpointRepSize_append (ks : List LeaseCheckpointC) (k : LeaseCheckpointC) : leaseCheckpointRepSize (ks ++ [k]) = leaseCheckpointRepSize ks + leaseCheckpointRecSize k := by
  simp [leaseCheckpointRepSize]

/-- A `LeaseCheckpoint` decoded from `m` bytes: its record at most twice them, with its tag and length (its
size at most twice its bytes: `leaseCheckpointDecodeInto_size`; as `AuthRoleGetResponse`'s permissions). -/
theorem leaseCheckpointReq_leaseCheckpointRec_le (k : LeaseCheckpointC) (m : Nat) (h : leaseCheckpointSize k ≤ 2 * m) :
    leaseCheckpointRecSize k ≤ 2 * (varintSize m + m) + 1 := by
  have h1 := varintSize_mono (2 * m) (leaseCheckpointSize k) h
  have h2 := varintSize_two m
  have h3 := varintSize_pos1 m
  unfold leaseCheckpointRecSize
  omega

theorem leaseCheckpointReqStep_size {c c1 : LeaseCheckpointReqC} {num wt : Nat} {r r1 : List w8}
    (h : leaseCheckpointReqStep c num wt r = some (c1, r1)) :
    leaseCheckpointReqSize c1 + 2 * r1.length ≤ leaseCheckpointReqSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 2
  · obtain ⟨hn, rfl⟩ := hk
    · rw [leaseCheckpointReqStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        subst hn
        · simp only [leaseCheckpointReqApplyK] at h
          cases hd : leaseCheckpointDecodeInto leaseCheckpointEmpty (r0.take m) with
          | none => simp [hd] at h
          | some k' =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := leaseCheckpointDecodeInto_size (r0.take m).length (r0.take m) leaseCheckpointEmpty k' (Nat.le_refl _) hd
            rw [hbl, leaseCheckpointSize_empty] at h1
            have h2 := leaseCheckpointReq_leaseCheckpointRec_le k' m (by omega)
            simp only [leaseCheckpointReqSize, leaseCheckpointRepSize_append, List.length_drop]
            omega
  · rw [leaseCheckpointReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseCheckpointReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseCheckpointReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseCheckpointReqC), bs.length ≤ n →
    leaseCheckpointReqDecodeInto c bs = some c' → leaseCheckpointReqSize c' ≤ leaseCheckpointReqSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseCheckpointReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseCheckpointReqDecodeInto_nil] at h
      cases h; simp
    rw [leaseCheckpointReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseCheckpointReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseCheckpointReqStep_size hst
        have hsuf := (leaseCheckpointReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseCheckpointRequest` is no bigger than twice its bytes** (an element's `int64`s:
as `AuthRoleGetResponse`'s). -/
theorem leaseCheckpointReqDecodeC_size {bs : List w8} {c : LeaseCheckpointReqC} (h : leaseCheckpointReqDecodeC bs = some c) :
    leaseCheckpointReqSize c ≤ 2 * bs.length := by
  have := leaseCheckpointReqDecodeInto_size bs.length bs leaseCheckpointReqEmpty c (Nat.le_refl _) h
  simpa [leaseCheckpointReqSize, leaseCheckpointReqEmpty, leaseCheckpointRepSize] using this

/-- The sub-messages' unknown fields are valid. -/
def leaseCheckpointReqSubValid (c : LeaseCheckpointReqC) : Prop :=
  ∀ k ∈ c.checkpoints, ufWire leaseCheckpointSchema k.uf

theorem leaseCheckpointReqApplyK_valid {c c1 : LeaseCheckpointReqC} {p : Nat × Wire.FVal} (hc : leaseCheckpointReqSubValid c)
    (h : leaseCheckpointReqApplyK c p = some c1) : leaseCheckpointReqSubValid c1 := by
  unfold leaseCheckpointReqSubValid at hc ⊢
  have hu2 := hc
  unfold leaseCheckpointReqApplyK at h
  split at h
  · simp at h
    obtain ⟨k', hd, rfl⟩ := h
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hu2 x hx
    · exact leaseCheckpointDecodeC_uf hd
  · cases h; exact hu2

theorem leaseCheckpointReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseCheckpointReqC), leaseCheckpointReqSubValid c →
    leaseCheckpointReqFold (some c) ks = some c' → leaseCheckpointReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseCheckpointReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseCheckpointReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseCheckpointReqApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseCheckpointReqFold_none ks
      simp only [leaseCheckpointReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseCheckpointReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem leaseCheckpointReqDecodeC_valid {bs : List w8} {c : LeaseCheckpointReqC} (h : leaseCheckpointReqDecodeC bs = some c) :
    leaseCheckpointReqUfValid c := by
  unfold leaseCheckpointReqDecodeC leaseCheckpointReqDecodeInto at h
  cases hd : Wire.decode leaseCheckpointReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseCheckpointReqFold (some leaseCheckpointReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseCheckpointReqFold_valid p.1 leaseCheckpointReqEmpty c' (by simp [leaseCheckpointReqSubValid, leaseCheckpointReqEmpty]) hf
      refine ⟨?_, hv⟩
      simpa [leaseCheckpointReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
