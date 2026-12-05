/-
**The wire format of a `membershippb.ClusterMemberAttrSetRequest`** (#37 IRR step 1, 2026-12-04;
`etcdserverpb.PbAuthRoleGrantPermissionRequestWire.lean` with its string a `uint64`, as `PbRequestHeaderWire.lean`'s
`ID`, and its sub-message the `membershippb.Attributes` at field 2, whose strings, as `MemberAddResponse`'s `member`,
are what the message needs to marshal): `member_ID` and `member_attributes` (`PbAttributesWire.lean`).

`api/membershippb/membership.proto` (proto3):
`uint64 member_ID = 1;  Attributes member_attributes = 2;`

The `uint64` is written as its varint and read back whole (`ofNat_uint`). The sub-message is written iff present
(its length, its encoding); a record of it is decoded into the present one (allocated empty if nil), merging. A
content marshals iff the present sub-message's strings are valid UTF-8 (`clusterMemberAttrSetReqStrOk`: the
sub-message's encoder fails otherwise, and its decoder, so a decoded content has them valid). The decoded size is
bounded by twice the bytes (the `uint64`'s re-encoding: `clusterMemberAttrSetReqDecodeC_size`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributesWire
public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

/-! ### `Attributes` as a sub-message -/

theorem cmasAttrsDecodeInto_enc (c : AttrsC) (hu : ufWire attrsSchema c.uf) (he : attrsStrValid c)
    (hs : attrsSize c < 2 ^ 63) :
    attrsDecodeInto attrsEmpty (attrsEnc c) = some c :=
  attrsDecodeC_enc c hu he hs

/-! ## The content and its encoding -/

/-- **A `ClusterMemberAttrSetRequest`'s wire content**: the `uint64`, the sub-message's presence and content, and
the unknown fields' bytes. -/
structure ClusterMemberAttrSetReqC where
  memberID : w64
  memberAttributes : Option AttrsC
  uf : List w8

/-- The present sub-message's strings are UTF-8 (what a content needs to marshal). -/
def clusterMemberAttrSetReqStrOk (c : ClusterMemberAttrSetReqC) : Prop :=
  ∀ a, c.memberAttributes = some a → attrsStrValid a

/-- **protobuf's size of a `ClusterMemberAttrSetRequest`.** -/
def clusterMemberAttrSetReqSize (c : ClusterMemberAttrSetReqC) : Nat :=
  varSize c.memberID + optLenSize (c.memberAttributes.map attrsSize) + c.uf.length

def clusterMemberAttrSetReqRecs (c : ClusterMemberAttrSetReqC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.memberID) ++ Wire.optF 2 (fun o => .len (attrsEnc o)) c.memberAttributes

/-- **The bytes protobuf-go writes for a `ClusterMemberAttrSetRequest` holding `c`** (for valid strings). -/
def clusterMemberAttrSetReqEnc (c : ClusterMemberAttrSetReqC) : List w8 :=
  Wire.encode (clusterMemberAttrSetReqRecs c) c.uf

theorem clusterMemberAttrSetReq_optF_length (o : Option AttrsC) :
    (Wire.encFields (Wire.optF 2 (fun o => .len (attrsEnc o)) o)).length =
      optLenSize (o.map attrsSize) := by
  cases o <;>
    simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
      Wire.tag_length_small, optLenSize, attrsEnc_length, varintSize] <;> omega

theorem clusterMemberAttrSetReqEnc_length (c : ClusterMemberAttrSetReqC) :
    (clusterMemberAttrSetReqEnc c).length = clusterMemberAttrSetReqSize c := by
  unfold clusterMemberAttrSetReqEnc clusterMemberAttrSetReqRecs clusterMemberAttrSetReqSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), clusterMemberAttrSetReq_optF_length]

/-- **`clusterMemberAttrSetReqEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem clusterMemberAttrSetReqEnc_unfold (c : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqEnc c =
      (if c.memberID = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.memberID)) ++
      (match c.memberAttributes with
        | none => [] | some o => Wire.tag 2 2 ++ (varintEnc (attrsSize o) ++ attrsEnc o)) ++ c.uf := by
  have h3 : Wire.encFields (Wire.optF 2 (fun o => .len (attrsEnc o)) c.memberAttributes) =
      (match c.memberAttributes with
        | none => [] | some o => Wire.tag 2 2 ++ (varintEnc (attrsSize o) ++ attrsEnc o)) := by
    cases c.memberAttributes <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, attrsEnc_length]
  unfold clusterMemberAttrSetReqEnc clusterMemberAttrSetReqRecs Wire.encode
  rw [Wire.encFields_append, alarmMem_encFields_varF, h3]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known cases: the `uint64` whole; the
sub-message's bytes decoded into it, allocated empty if nil), or `none` where the sub-message's bytes do not
decode. -/
def clusterMemberAttrSetReqApplyK (c : ClusterMemberAttrSetReqC) (p : Nat × Wire.FVal) :
    Option ClusterMemberAttrSetReqC :=
  match p with
  | (1, .varint n) => some { c with memberID := BitVec.ofNat 64 n }
  | (2, .len bs) =>
    (attrsDecodeInto (c.memberAttributes.getD attrsEmpty) bs).map fun o => { c with memberAttributes := some o }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def clusterMemberAttrSetReqFold (oc : Option ClusterMemberAttrSetReqC) (ks : List (Nat × Wire.FVal)) :
    Option ClusterMemberAttrSetReqC :=
  ks.foldl (fun oc p => oc.bind (clusterMemberAttrSetReqApplyK · p)) oc

/-- **`bs` decoded into a `ClusterMemberAttrSetRequest` holding `c`** (merging), or `none` where it errs. -/
def clusterMemberAttrSetReqDecodeInto (c : ClusterMemberAttrSetReqC) (bs : List w8) :
    Option ClusterMemberAttrSetReqC :=
  (Wire.decode clusterMemberAttrSetReqSchema bs).bind fun p =>
    (clusterMemberAttrSetReqFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def clusterMemberAttrSetReqEmpty : ClusterMemberAttrSetReqC := ⟨0, none, []⟩

/-- **`proto.Unmarshal` into a `ClusterMemberAttrSetRequest`.** -/
def clusterMemberAttrSetReqDecodeC (bs : List w8) : Option ClusterMemberAttrSetReqC :=
  clusterMemberAttrSetReqDecodeInto clusterMemberAttrSetReqEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def clusterMemberAttrSetReqStep (c : ClusterMemberAttrSetReqC) (num wt : Nat) (bs : List w8) :
    Option (ClusterMemberAttrSetReqC × List w8) :=
  if Wire.known clusterMemberAttrSetReqSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (clusterMemberAttrSetReqApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem clusterMemberAttrSetReqFold_none (ks : List (Nat × Wire.FVal)) :
    clusterMemberAttrSetReqFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [clusterMemberAttrSetReqFold] using ih

theorem clusterMemberAttrSetReqApplyK_uf {c c' : ClusterMemberAttrSetReqC} {p : Nat × Wire.FVal}
    (h : clusterMemberAttrSetReqApplyK c p = some c') : c'.uf = c.uf := by
  unfold clusterMemberAttrSetReqApplyK at h
  split at h
  · cases h; rfl
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  · cases h; rfl

theorem clusterMemberAttrSetReqApplyK_setuf (c : ClusterMemberAttrSetReqC) (u : List w8) (p : Nat × Wire.FVal) :
    clusterMemberAttrSetReqApplyK { c with uf := u } p =
      (clusterMemberAttrSetReqApplyK c p).map fun c' => { c' with uf := u } := by
  unfold clusterMemberAttrSetReqApplyK
  split
  · rfl
  · cases attrsDecodeInto _ _ <;> rfl
  · rfl

theorem clusterMemberAttrSetReqFold_setuf (ks : List (Nat × Wire.FVal)) :
    ∀ (c : ClusterMemberAttrSetReqC) (u : List w8),
    clusterMemberAttrSetReqFold (some { c with uf := u }) ks =
      (clusterMemberAttrSetReqFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [clusterMemberAttrSetReqFold, List.foldl_cons, Option.bind_some]
    rw [clusterMemberAttrSetReqApplyK_setuf]
    cases h : clusterMemberAttrSetReqApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (clusterMemberAttrSetReqApplyK · p)) none ks = none :=
        clusterMemberAttrSetReqFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [clusterMemberAttrSetReqFold] at this
      exact this

theorem clusterMemberAttrSetReqDecodeInto_nil (c : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqDecodeInto c [] = some c := by
  simp [clusterMemberAttrSetReqDecodeInto, Wire.decode_nil, clusterMemberAttrSetReqFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem clusterMemberAttrSetReqDecodeInto_step (c : ClusterMemberAttrSetReqC) (bs : List w8) (hne : bs ≠ []) :
    clusterMemberAttrSetReqDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match clusterMemberAttrSetReqStep c num wt r with
          | none => none
          | some (c', r') => clusterMemberAttrSetReqDecodeInto c' r' := by
  unfold clusterMemberAttrSetReqDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold clusterMemberAttrSetReqStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : clusterMemberAttrSetReqApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode clusterMemberAttrSetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, clusterMemberAttrSetReqFold, List.foldl_cons, ha]
            have := clusterMemberAttrSetReqFold_none p.1
            simp only [clusterMemberAttrSetReqFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode clusterMemberAttrSetReqSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, clusterMemberAttrSetReqFold, List.foldl_cons, ha]
            have hu := clusterMemberAttrSetReqApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (clusterMemberAttrSetReqApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode clusterMemberAttrSetReqSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [clusterMemberAttrSetReqFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : clusterMemberAttrSetReqFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def clusterMemberAttrSetReqUfValid (c : ClusterMemberAttrSetReqC) : Prop :=
  ufWire clusterMemberAttrSetReqSchema c.uf ∧ (∀ o, c.memberAttributes = some o → ufWire attrsSchema o.uf)

theorem clusterMemberAttrSetReqRecs_ok (c : ClusterMemberAttrSetReqC) (hs : clusterMemberAttrSetReqSize c < 2 ^ 63) :
    ∀ p ∈ clusterMemberAttrSetReqRecs c, Wire.RecOk clusterMemberAttrSetReqSchema p := by
  intro p hp
  rcases c with ⟨e, o, u⟩
  simp only [clusterMemberAttrSetReqSize] at hs
  simp only [clusterMemberAttrSetReqRecs, Wire.optF, List.mem_append] at hp
  rcases hp with hp | hp
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, clusterMemberAttrSetReqSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · cases o with
    | none => simp at hp
    | some o =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, clusterMemberAttrSetReqSchema, Wire.FVal.wt], ?_⟩
      show (attrsEnc o).length < 2 ^ 64
      rw [attrsEnc_length]
      simp only [Option.map_some, optLenSize] at hs
      omega

theorem clusterMemberAttrSetReqFold_append (oc : Option ClusterMemberAttrSetReqC) (a b : List (Nat × Wire.FVal)) :
    clusterMemberAttrSetReqFold oc (a ++ b) =
      clusterMemberAttrSetReqFold (clusterMemberAttrSetReqFold oc a) b := by
  simp [clusterMemberAttrSetReqFold, List.foldl_append]

/-- **`proto.Unmarshal` decodes a `ClusterMemberAttrSetRequest`'s encoding back to it**, its sub-message's strings
valid UTF-8. -/
theorem clusterMemberAttrSetReqDecodeC_enc (c : ClusterMemberAttrSetReqC) (hu : clusterMemberAttrSetReqUfValid c)
    (hm : clusterMemberAttrSetReqStrOk c) (hs : clusterMemberAttrSetReqSize c < 2 ^ 63) :
    clusterMemberAttrSetReqDecodeC (clusterMemberAttrSetReqEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [clusterMemberAttrSetReqDecodeC, clusterMemberAttrSetReqDecodeInto, clusterMemberAttrSetReqEnc,
    Wire.decode_encode (clusterMemberAttrSetReqRecs_ok c hs) hu0]
  have hos : ∀ o, c.memberAttributes = some o → attrsSize o < 2 ^ 63 := by
    intro o ho
    simp only [clusterMemberAttrSetReqSize, ho, Option.map_some, optLenSize] at hs
    omega
  rcases c with ⟨e, o, u⟩
  simp only [clusterMemberAttrSetReqStrOk] at hm
  simp only at hu1 hos hm
  simp only [Option.bind_some, clusterMemberAttrSetReqRecs, clusterMemberAttrSetReqFold_append]
  have e1 : ∀ c0 : ClusterMemberAttrSetReqC, clusterMemberAttrSetReqFold (some c0) (varF 1 (uint.nat e)) =
      some { c0 with memberID := if e = 0 then c0.memberID else e } := by
    intro c0
    unfold varF
    by_cases ht : e = 0
    · subst ht; rfl
    · have h1 : ¬ uint.nat e = 0 := fun h => ht ((uint_nat_eq_zero e).1 h)
      rw [if_neg h1, if_neg ht]
      simp only [clusterMemberAttrSetReqFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        clusterMemberAttrSetReqApplyK, ofNat_uint]
  have e3 : ∀ c0 : ClusterMemberAttrSetReqC, c0.memberAttributes = none →
      clusterMemberAttrSetReqFold (some c0) (Wire.optF 2 (fun o => .len (attrsEnc o)) o) =
      some { c0 with memberAttributes := o } := by
    intro c0 h0
    cases o with
    | none => cases c0; simp_all [clusterMemberAttrSetReqFold, Wire.optF]
    | some o =>
      have := cmasAttrsDecodeInto_enc o (hu1 o rfl) (hm o rfl) (hos o rfl)
      simp [clusterMemberAttrSetReqFold, clusterMemberAttrSetReqApplyK, h0, this, Wire.optF]
  rw [e1, e3 _ rfl]
  simp only [Option.map_some, Option.some.injEq, clusterMemberAttrSetReqEmpty, List.nil_append]
  congr 1
  exact alarmMem_ite_z64 e

theorem clusterMemberAttrSetReqStep_drop {c c' : ClusterMemberAttrSetReqC} {num wt : Nat} {bs r : List w8}
    (h : clusterMemberAttrSetReqStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold clusterMemberAttrSetReqStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : clusterMemberAttrSetReqApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_clusterMemberAttrSetReq (num wt : Nat) :
    Wire.known clusterMemberAttrSetReqSchema num wt = true ↔ (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2) := by
  simp only [Wire.known, clusterMemberAttrSetReqSchema, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem clusterMemberAttrSetReqStep_var (c : ClusterMemberAttrSetReqC) (bs : List w8) :
    clusterMemberAttrSetReqStep c 1 0 bs =
      (Wire.readVarint bs).map fun p => ({ c with memberID := BitVec.ofNat 64 p.1 }, p.2) := by
  unfold clusterMemberAttrSetReqStep
  have : Wire.known clusterMemberAttrSetReqSchema 1 0 = true :=
    (known_clusterMemberAttrSetReq 1 0).2 (Or.inl ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem clusterMemberAttrSetReqStep_len (c : ClusterMemberAttrSetReqC) (bs : List w8) :
    clusterMemberAttrSetReqStep c 2 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (clusterMemberAttrSetReqApplyK c (2, .len body)).map fun c' => (c', r) := by
  unfold clusterMemberAttrSetReqStep
  have : Wire.known clusterMemberAttrSetReqSchema 2 2 = true :=
    (known_clusterMemberAttrSetReq 2 2).2 (Or.inr ⟨rfl, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem clusterMemberAttrSetReqStep_unknown (c : ClusterMemberAttrSetReqC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2))) :
    clusterMemberAttrSetReqStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold clusterMemberAttrSetReqStep
  have : Wire.known clusterMemberAttrSetReqSchema num wt = false := by
    cases hk : Wire.known clusterMemberAttrSetReqSchema num wt
    · rfl
    · exact absurd ((known_clusterMemberAttrSetReq num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

/-- **One record**: the content's size grows by at most twice the bytes it consumed (a `uint64`'s re-encoding is
at most its varint: `varSize_ofNat_le`; an `Attributes` at most its bytes). -/
theorem clusterMemberAttrSetReqStep_size {c c1 : ClusterMemberAttrSetReqC} {num wt : Nat} {r r1 : List w8}
    (h : clusterMemberAttrSetReqStep c num wt r = some (c1, r1)) :
    clusterMemberAttrSetReqSize c1 + 2 * r1.length ≤
      clusterMemberAttrSetReqSize c + 2 * (varintSize (num * 8 + wt) + r.length) := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∧ wt = 0) ∨ (num = 2 ∧ wt = 2)
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [clusterMemberAttrSetReqStep_var c] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have h64 := varSize_ofNat_le x hx
        simp only [clusterMemberAttrSetReqSize]
        omega
    · rw [clusterMemberAttrSetReqStep_len c] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        simp only [clusterMemberAttrSetReqApplyK] at h
        cases hd : attrsDecodeInto (c.memberAttributes.getD attrsEmpty) (r0.take m) with
        | none => simp [hd] at h
        | some o' =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := attrsDecodeInto_size' hd
          rw [hbl] at h1
          have hE : attrsSize attrsEmpty = 0 := attrsSize_empty
          have h1' : attrsSize o' ≤ (c.memberAttributes.map attrsSize).getD 0 + 2 * m := by
            cases hh : c.memberAttributes with
            | none =>
              rw [hh] at h1; simp only [Option.getD_none, hE] at h1
              simp only [Option.map_none, Option.getD_none]; omega
            | some h0 =>
              rw [hh] at h1; simp only [Option.getD_some] at h1
              simp only [Option.map_some, Option.getD_some]; omega
          have h2 := optLenSize_le _ _ (2 * m) h1'
          have h3 := varintSize_two m
          have h4 := varintSize_pos1 m
          simp only [clusterMemberAttrSetReqSize, Option.map_some, List.length_drop]
          omega
  · rw [clusterMemberAttrSetReqStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [clusterMemberAttrSetReqSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem clusterMemberAttrSetReqDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : ClusterMemberAttrSetReqC),
    bs.length ≤ n → clusterMemberAttrSetReqDecodeInto c bs = some c' →
      clusterMemberAttrSetReqSize c' ≤ clusterMemberAttrSetReqSize c + 2 * bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [clusterMemberAttrSetReqDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [clusterMemberAttrSetReqDecodeInto_nil] at h
      cases h; simp
    rw [clusterMemberAttrSetReqDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : clusterMemberAttrSetReqStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := clusterMemberAttrSetReqStep_size hst
        have hsuf := (clusterMemberAttrSetReqStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

theorem clusterMemberAttrSetReqSize_empty : clusterMemberAttrSetReqSize clusterMemberAttrSetReqEmpty = 0 := by
  simp [clusterMemberAttrSetReqSize, clusterMemberAttrSetReqEmpty, optLenSize, varSize]

/-- **`proto.Unmarshal`'s `ClusterMemberAttrSetRequest` is no bigger than twice its bytes** (the `uint64`). -/
theorem clusterMemberAttrSetReqDecodeC_size {bs : List w8} {c : ClusterMemberAttrSetReqC}
    (h : clusterMemberAttrSetReqDecodeC bs = some c) :
    clusterMemberAttrSetReqSize c ≤ 2 * bs.length := by
  have := clusterMemberAttrSetReqDecodeInto_size bs.length bs clusterMemberAttrSetReqEmpty c (Nat.le_refl _) h
  rw [clusterMemberAttrSetReqSize_empty] at this
  omega

/-- The sub-message's unknown fields are valid, and its strings UTF-8. -/
def clusterMemberAttrSetReqSubValid (c : ClusterMemberAttrSetReqC) : Prop :=
  (∀ o, c.memberAttributes = some o → ufWire attrsSchema o.uf) ∧ clusterMemberAttrSetReqStrOk c

theorem clusterMemberAttrSetReqApplyK_valid {c c1 : ClusterMemberAttrSetReqC} {p : Nat × Wire.FVal}
    (hc : clusterMemberAttrSetReqSubValid c) (h : clusterMemberAttrSetReqApplyK c p = some c1) :
    clusterMemberAttrSetReqSubValid c1 := by
  obtain ⟨hu1, hn⟩ := hc
  unfold clusterMemberAttrSetReqApplyK at h
  split at h
  · cases h; exact ⟨hu1, hn⟩
  · simp at h
    obtain ⟨o', hd, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Option.some.injEq] at hx
      subst hx
      refine attrsDecodeInto_uf ?_ hd
      cases hh : c.memberAttributes with
      | none => exact .nil
      | some h0 => exact hu1 h0 hh
    · intro x hx
      simp only [Option.some.injEq] at hx
      subst hx
      refine attrsDecodeInto_valid ?_ hd
      cases hh : c.memberAttributes with
      | none => exact attrsStrValid_empty
      | some h0 => exact hn h0 hh
  · cases h; exact ⟨hu1, hn⟩

theorem clusterMemberAttrSetReqFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : ClusterMemberAttrSetReqC),
    clusterMemberAttrSetReqSubValid c → clusterMemberAttrSetReqFold (some c) ks = some c' →
      clusterMemberAttrSetReqSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [clusterMemberAttrSetReqFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [clusterMemberAttrSetReqFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : clusterMemberAttrSetReqApplyK c p with
    | none =>
      rw [h1] at h
      have := clusterMemberAttrSetReqFold_none ks
      simp only [clusterMemberAttrSetReqFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (clusterMemberAttrSetReqApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them**, and its
sub-message's strings are UTF-8. -/
theorem clusterMemberAttrSetReqDecodeC_valid {bs : List w8} {c : ClusterMemberAttrSetReqC}
    (h : clusterMemberAttrSetReqDecodeC bs = some c) :
    clusterMemberAttrSetReqUfValid c ∧ clusterMemberAttrSetReqStrOk c := by
  unfold clusterMemberAttrSetReqDecodeC clusterMemberAttrSetReqDecodeInto at h
  cases hd : Wire.decode clusterMemberAttrSetReqSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : clusterMemberAttrSetReqFold (some clusterMemberAttrSetReqEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := clusterMemberAttrSetReqFold_valid p.1 clusterMemberAttrSetReqEmpty c'
        (by simp [clusterMemberAttrSetReqSubValid, clusterMemberAttrSetReqStrOk, clusterMemberAttrSetReqEmpty]) hf
      refine ⟨⟨?_, hv.1⟩, hv.2⟩
      simpa [clusterMemberAttrSetReqEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
