/-
**The wire format of an `etcdserverpb.ResponseHeader`** (#37 S4.1, 2026-12-03): as `PutRequest`'s
(`PbPutRequestWire.lean`, whose proto3 helpers `varF` it reuses), for a message of five varints.

`api/etcdserverpb/rpc.proto` (proto3):

    message ResponseHeader {
      uint64 cluster_id = 1;  uint64 member_id = 2;  int64 revision = 3;
      uint64 raft_term = 4;  uint64 leader_id = 5;
    }

Each field is written iff non-zero, as a varint of its 64 bits; decoded as the varint's low 64 bits.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- Valid unknown fields concatenated are valid. -/
theorem ufWire_append {s : FieldSchema} {a b : List w8} (ha : ufWire s a) (hb : ufWire s b) :
    ufWire s (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons num wt tag v rest ht hv hr _ ih =>
    rw [List.append_assoc, List.append_assoc]
    rw [← List.append_assoc tag v] at *
    have := ufWire.cons num wt tag v (rest ++ b) ht hv hr ih
    simpa [List.append_assoc] using this

/-- **A `ResponseHeader`'s wire content**: the five fields and the unknown fields' bytes. -/
structure HdrC where
  clusterId : w64
  memberId : w64
  revision : w64
  raftTerm : w64
  leaderId : w64
  uf : List w8

/-- A varint field's size (proto3: nothing for zero). -/
def varSize (x : w64) : Nat := if x = 0 then 0 else 1 + varintSize (uint.nat x)

/-- A `ResponseHeader`'s fields as records, in number order. -/
def hdrRecs (c : HdrC) : List (Nat × Wire.FVal) :=
  varF 1 (uint.nat c.clusterId) ++ varF 2 (uint.nat c.memberId) ++ varF 3 (uint.nat c.revision) ++
    varF 4 (uint.nat c.raftTerm) ++ varF 5 (uint.nat c.leaderId)

/-- **The bytes protobuf-go writes for a `ResponseHeader` holding `c`.** -/
def hdrEnc (c : HdrC) : List w8 := Wire.encode (hdrRecs c) c.uf

/-- **protobuf's size of a `ResponseHeader`.** -/
def hdrSize (c : HdrC) : Nat :=
  varSize c.clusterId + varSize c.memberId + varSize c.revision + varSize c.raftTerm +
    varSize c.leaderId + c.uf.length

theorem varF_length' (num : Nat) (h : num * 8 < 128) (x : w64) :
    (Wire.encFields (varF num (uint.nat x))).length = varSize x := by
  rw [varF_length num h]
  unfold varSize
  have := uint_nat_eq_zero x
  by_cases hx : x = 0
  · simp [hx]
  · have : ¬ uint.nat x = 0 := fun e => hx (this.1 e)
    simp only [this, hx, ite_false]

theorem hdrEnc_length (c : HdrC) : (hdrEnc c).length = hdrSize c := by
  unfold hdrEnc hdrRecs hdrSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [varF_length' 1 (by decide), varF_length' 2 (by decide), varF_length' 3 (by decide),
    varF_length' 4 (by decide), varF_length' 5 (by decide)]

/-- **`hdrEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem hdrEnc_unfold (c : HdrC) :
    hdrEnc c =
      (if c.clusterId = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.clusterId)) ++
      (if c.memberId = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.memberId)) ++
      (if c.revision = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.revision)) ++
      (if c.raftTerm = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.raftTerm)) ++
      (if c.leaderId = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.leaderId)) ++ c.uf := by
  unfold hdrEnc hdrRecs Wire.encode
  simp only [Wire.encFields_append, List.append_assoc]
  unfold varF
  simp only [uint_nat_eq_zero]
  (repeat' split) <;> simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content. -/
def hdrApplyK (c : HdrC) (p : Nat × Wire.FVal) : HdrC :=
  match p with
  | (1, .varint n) => { c with clusterId := BitVec.ofNat 64 n }
  | (2, .varint n) => { c with memberId := BitVec.ofNat 64 n }
  | (3, .varint n) => { c with revision := BitVec.ofNat 64 n }
  | (4, .varint n) => { c with raftTerm := BitVec.ofNat 64 n }
  | (5, .varint n) => { c with leaderId := BitVec.ofNat 64 n }
  | _ => c

def hdrMerge (c : HdrC) (p : List (Nat × Wire.FVal) × List w8) : HdrC :=
  { p.1.foldl hdrApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `ResponseHeader` holding `c`** (merging), or `none` where it errs. -/
def hdrDecodeInto (c : HdrC) (bs : List w8) : Option HdrC :=
  (Wire.decode respHeaderSchema bs).map (hdrMerge c)

/-- The empty `ResponseHeader`. -/
def hdrEmpty : HdrC := ⟨0, 0, 0, 0, 0, []⟩

/-- One record's value (`PbModelDecodeField`). -/
def hdrStep (c : HdrC) (num wt : Nat) (bs : List w8) : Option (HdrC × List w8) :=
  if Wire.known respHeaderSchema num wt then
    (Wire.readKnown wt bs).map fun p => (hdrApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem hdrApplyK_uf (c : HdrC) (p : Nat × Wire.FVal) : (hdrApplyK c p).uf = c.uf := by
  unfold hdrApplyK; split <;> rfl

theorem foldl_hdrApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : HdrC) (u : List w8),
    ks.foldl hdrApplyK { c with uf := u } = { ks.foldl hdrApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : hdrApplyK { c with uf := u } p = { hdrApplyK c p with uf := u } := by
      unfold hdrApplyK; split <;> rfl
    rw [this, ih]

theorem hdrDecodeInto_nil (c : HdrC) : hdrDecodeInto c [] = some c := by
  simp [hdrDecodeInto, Wire.decode_nil, hdrMerge]

theorem hdrDecodeInto_step (c : HdrC) (bs : List w8) (hne : bs ≠ []) :
    hdrDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match hdrStep c num wt r with
          | none => none
          | some (c', r') => hdrDecodeInto c' r' := by
  unfold hdrDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold hdrStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, hdrMerge, List.foldl_cons, hdrApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, hdrMerge, foldl_hdrApplyK_uf, List.append_assoc]

theorem hdrDecodeInto_uf {bs : List w8} {c c' : HdrC} (hc : ufWire respHeaderSchema c.uf)
    (h : hdrDecodeInto c bs = some c') : ufWire respHeaderSchema c'.uf := by
  unfold hdrDecodeInto at h
  cases hd : Wire.decode respHeaderSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [hdrMerge, foldl_hdrApplyK_uf]
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

/-! ## The round trip -/

theorem varF_ok' (s : FieldSchema) (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29)
    (hk : Wire.known s num 0) (x : w64) : ∀ p ∈ varF num (uint.nat x), Wire.RecOk s p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits, uint.nat]; omega⟩

theorem hdrRecs_ok (c : HdrC) : ∀ p ∈ hdrRecs c, Wire.RecOk respHeaderSchema p := by
  intro p hp
  simp only [hdrRecs, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · exact varF_ok' _ 1 (by decide) (by decide) (by decide) _ p hp
  · exact varF_ok' _ 2 (by decide) (by decide) (by decide) _ p hp
  · exact varF_ok' _ 3 (by decide) (by decide) (by decide) _ p hp
  · exact varF_ok' _ 4 (by decide) (by decide) (by decide) _ p hp
  · exact varF_ok' _ 5 (by decide) (by decide) (by decide) _ p hp

theorem foldl_varF (f : HdrC → w64 → HdrC) (num : Nat) (c : HdrC) (x : w64)
    (hf : ∀ c, hdrApplyK c (num, .varint (uint.nat x)) = f c x) :
    (varF num (uint.nat x)).foldl hdrApplyK c = if x = 0 then c else f c x := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, hf]

theorem ofNat_uint (x : w64) : BitVec.ofNat 64 (uint.nat x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [uint.nat]

/-- **`proto.Unmarshal` decodes a `ResponseHeader`'s encoding back to it.** -/
theorem hdrDecodeInto_enc (c : HdrC) (hu : ufWire respHeaderSchema c.uf) :
    hdrDecodeInto hdrEmpty (hdrEnc c) = some c := by
  rw [hdrDecodeInto, hdrEnc, Wire.decode_encode (hdrRecs_ok c) hu]
  simp only [Option.map_some, Option.some.injEq, hdrMerge, hdrRecs, List.foldl_append]
  rw [foldl_varF (fun c x => { c with clusterId := x }) 1 _ _ (fun c => by simp [hdrApplyK, ofNat_uint]),
    foldl_varF (fun c x => { c with memberId := x }) 2 _ _ (fun c => by simp [hdrApplyK, ofNat_uint]),
    foldl_varF (fun c x => { c with revision := x }) 3 _ _ (fun c => by simp [hdrApplyK, ofNat_uint]),
    foldl_varF (fun c x => { c with raftTerm := x }) 4 _ _ (fun c => by simp [hdrApplyK, ofNat_uint]),
    foldl_varF (fun c x => { c with leaderId := x }) 5 _ _ (fun c => by simp [hdrApplyK, ofNat_uint])]
  rcases c with ⟨a1, a2, a3, a4, a5, u⟩
  simp only [hdrEmpty, List.nil_append]
  by_cases h1 : a1 = 0 <;> by_cases h2 : a2 = 0 <;> by_cases h3 : a3 = 0 <;> by_cases h4 : a4 = 0 <;>
    by_cases h5 : a5 = 0 <;> simp only [h1, h2, h3, h4, h5, ite_true, ite_false] <;> subst_vars <;> rfl

theorem hdrStep_drop {c c' : HdrC} {num wt : Nat} {bs r : List w8}
    (h : hdrStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold hdrStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop (v := p.1) (by rw [hk]),
        Nat.le_of_lt (Wire.readKnown_suffix (v := p.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_hdr (num wt : Nat) :
    Wire.known respHeaderSchema num wt = true ↔
      (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5) ∧ wt = 0 := by
  simp only [Wire.known, respHeaderSchema, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem hdrStep_var (c : HdrC) (num : Nat) (hn : num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5)
    (bs : List w8) :
    hdrStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (hdrApplyK c (num, .varint p.1), p.2) := by
  unfold hdrStep
  have : Wire.known respHeaderSchema num 0 = true := (known_hdr num 0).2 ⟨hn, rfl⟩
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem hdrStep_unknown (c : HdrC) (num wt : Nat) (bs : List w8)
    (h : ¬ ((num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5) ∧ wt = 0)) :
    hdrStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold hdrStep
  have : Wire.known respHeaderSchema num wt = false := by
    cases hk : Wire.known respHeaderSchema num wt
    · rfl
    · exact absurd ((known_hdr num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

theorem varSize_ofNat_le (x : Nat) (hx : x < 2 ^ 64) : varSize (BitVec.ofNat 64 x) ≤ 1 + varintSize x := by
  unfold varSize
  have hu : uint.nat (BitVec.ofNat 64 x) = x := by
    simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
  rw [hu]
  split <;> omega

theorem hdrStep_size {c c1 : HdrC} {num wt : Nat} {r r1 : List w8}
    (h : hdrStep c num wt r = some (c1, r1)) :
    hdrSize c1 + r1.length ≤ hdrSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : (num = 1 ∨ num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 5) ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [hdrStep_var c num hn] at h
    cases hv : Wire.readVarint r with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨x, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hs, hx⟩ := readVarint_size hv
      have := varSize_ofNat_le x hx
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp only [hdrApplyK, hdrSize] <;> omega
  · rw [hdrStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [hdrSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem hdrDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : HdrC), bs.length ≤ n →
    hdrDecodeInto c bs = some c' → hdrSize c' ≤ hdrSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [hdrDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [hdrDecodeInto_nil] at h
      cases h; simp
    rw [hdrDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : hdrStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := hdrStep_size hst
        have hsuf := (hdrStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-! ## Merging -/

/-- **`src` merged into `c`**: each non-zero field of `src` overwrites, `src`'s unknown fields appended. -/
def hdrMergeC (c src : HdrC) : HdrC :=
  ⟨if src.clusterId = 0 then c.clusterId else src.clusterId,
   if src.memberId = 0 then c.memberId else src.memberId,
   if src.revision = 0 then c.revision else src.revision,
   if src.raftTerm = 0 then c.raftTerm else src.raftTerm,
   if src.leaderId = 0 then c.leaderId else src.leaderId, c.uf ++ src.uf⟩

theorem hdrMergeC_empty (src : HdrC) : hdrMergeC hdrEmpty src = src := by
  rcases src with ⟨a1, a2, a3, a4, a5, u⟩
  simp only [hdrMergeC, hdrEmpty, List.nil_append]
  congr 1 <;> split <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
