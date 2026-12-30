/-
**The wire format of an `mvccpb.KeyValue`** (#37 S4.1, 2026-12-03): as `PutRequest`'s
(`etcdserverpb/PbPutRequestWire.lean`) and `ResponseHeader`'s (`PbRespHeaderWire.lean`), whose proto3
helpers it reuses.

`api/mvccpb/kv.proto` (proto3):

    message KeyValue {
      bytes key = 1;  int64 create_revision = 2;  int64 mod_revision = 3;
      int64 version = 4;  bytes value = 5;  int64 lease = 6;
    }
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `KeyValue`'s wire content**: the six fields and the unknown fields' bytes. -/
structure KvC where
  key : List w8
  createRevision : w64
  modRevision : w64
  version : w64
  value : List w8
  lease : w64
  uf : List w8

def kvRecs (c : KvC) : List (Nat × Wire.FVal) :=
  lenF 1 c.key ++ varF 2 (uint.nat c.createRevision) ++ varF 3 (uint.nat c.modRevision) ++
    varF 4 (uint.nat c.version) ++ lenF 5 c.value ++ varF 6 (uint.nat c.lease)

/-- **The bytes protobuf-go writes for a `KeyValue` holding `c`.** -/
def kvEnc (c : KvC) : List w8 := Wire.encode (kvRecs c) c.uf

/-- **protobuf's size of a `KeyValue`.** -/
def kvSize (c : KvC) : Nat :=
  lenSize c.key + varSize c.createRevision + varSize c.modRevision + varSize c.version +
    lenSize c.value + varSize c.lease + c.uf.length

theorem kvSize_key_le (c : KvC) : c.key.length ≤ kvSize c := by
  have := length_le_lenSize c.key; unfold kvSize; omega

theorem kvSize_value_le (c : KvC) : c.value.length ≤ kvSize c := by
  have := length_le_lenSize c.value; unfold kvSize; omega

theorem kvEnc_length (c : KvC) : (kvEnc c).length = kvSize c := by
  unfold kvEnc kvRecs kvSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [lenF_length 1 (by decide), varF_length' 2 (by decide), varF_length' 3 (by decide),
    varF_length' 4 (by decide), lenF_length 5 (by decide), varF_length' 6 (by decide)]

/-- **`kvEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem kvEnc_unfold (c : KvC) :
    kvEnc c =
      (if c.key = [] then [] else Wire.tag 1 2 ++ (varintEnc c.key.length ++ c.key)) ++
      (if c.createRevision = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.createRevision)) ++
      (if c.modRevision = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.modRevision)) ++
      (if c.version = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.version)) ++
      (if c.value = [] then [] else Wire.tag 5 2 ++ (varintEnc c.value.length ++ c.value)) ++
      (if c.lease = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.lease)) ++ c.uf := by
  unfold kvEnc kvRecs Wire.encode
  simp only [Wire.encFields_append, List.append_assoc]
  unfold lenF varF
  simp only [uint_nat_eq_zero]
  (repeat' split) <;> simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

def kvApplyK (c : KvC) (p : Nat × Wire.FVal) : KvC :=
  match p with
  | (1, .len bs) => { c with key := bs }
  | (2, .varint n) => { c with createRevision := BitVec.ofNat 64 n }
  | (3, .varint n) => { c with modRevision := BitVec.ofNat 64 n }
  | (4, .varint n) => { c with version := BitVec.ofNat 64 n }
  | (5, .len bs) => { c with value := bs }
  | (6, .varint n) => { c with lease := BitVec.ofNat 64 n }
  | _ => c

def kvMerge (c : KvC) (p : List (Nat × Wire.FVal) × List w8) : KvC :=
  { p.1.foldl kvApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `KeyValue` holding `c`** (merging), or `none` where it errs. -/
def kvDecodeInto (c : KvC) (bs : List w8) : Option KvC :=
  (Wire.decode kvSchema bs).map (kvMerge c)

def kvEmpty : KvC := ⟨[], 0, 0, 0, [], 0, []⟩

def kvStep (c : KvC) (num wt : Nat) (bs : List w8) : Option (KvC × List w8) :=
  if Wire.known kvSchema num wt then
    (Wire.readKnown wt bs).map fun p => (kvApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem kvApplyK_uf (c : KvC) (p : Nat × Wire.FVal) : (kvApplyK c p).uf = c.uf := by
  unfold kvApplyK; split <;> rfl

theorem foldl_kvApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : KvC) (u : List w8),
    ks.foldl kvApplyK { c with uf := u } = { ks.foldl kvApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : kvApplyK { c with uf := u } p = { kvApplyK c p with uf := u } := by
      unfold kvApplyK; split <;> rfl
    rw [this, ih]

theorem kvDecodeInto_nil (c : KvC) : kvDecodeInto c [] = some c := by
  simp [kvDecodeInto, Wire.decode_nil, kvMerge]

theorem kvDecodeInto_step (c : KvC) (bs : List w8) (hne : bs ≠ []) :
    kvDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match kvStep c num wt r with
          | none => none
          | some (c', r') => kvDecodeInto c' r' := by
  unfold kvDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold kvStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, kvMerge, List.foldl_cons, kvApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, kvMerge, foldl_kvApplyK_uf, List.append_assoc]

theorem kvDecodeInto_uf {bs : List w8} {c c' : KvC} (hc : ufWire kvSchema c.uf)
    (h : kvDecodeInto c bs = some c') : ufWire kvSchema c'.uf := by
  unfold kvDecodeInto at h
  cases hd : Wire.decode kvSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [kvMerge, foldl_kvApplyK_uf]
    exact ufWire_append hc (Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd]))

/-! ## The round trip -/

theorem lenF_ok' (s : FieldSchema) (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29)
    (hk : Wire.known s num 2) (bs : List w8) (hb : bs.length < 2 ^ 64) :
    ∀ p ∈ lenF num bs, Wire.RecOk s p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem kvRecs_ok (c : KvC) (hk : c.key.length < 2 ^ 64) (hv : c.value.length < 2 ^ 64) :
    ∀ p ∈ kvRecs c, Wire.RecOk kvSchema p := by
  intro p hp
  simp only [kvRecs, List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · exact lenF_ok' _ 1 (by decide) (by decide) (by decide) _ hk p hp
  · exact varF_ok' _ 2 (by decide) (by decide) (by decide) _ p hp
  · exact varF_ok' _ 3 (by decide) (by decide) (by decide) _ p hp
  · exact varF_ok' _ 4 (by decide) (by decide) (by decide) _ p hp
  · exact lenF_ok' _ 5 (by decide) (by decide) (by decide) _ hv p hp
  · exact varF_ok' _ 6 (by decide) (by decide) (by decide) _ p hp

theorem foldl_varF_kv (f : KvC → w64 → KvC) (num : Nat) (c : KvC) (x : w64)
    (hf : ∀ c, kvApplyK c (num, .varint (uint.nat x)) = f c x) :
    (varF num (uint.nat x)).foldl kvApplyK c = if x = 0 then c else f c x := by
  unfold varF
  by_cases hx : x = 0
  · subst hx; rfl
  · have : ¬ uint.nat x = 0 := fun h => hx ((uint_nat_eq_zero x).1 h)
    simp only [this, hx, ite_false, List.foldl_cons, List.foldl_nil, hf]

theorem foldl_lenF_kv (f : KvC → List w8 → KvC) (num : Nat) (c : KvC) (bs : List w8)
    (hf : ∀ c, kvApplyK c (num, .len bs) = f c bs) :
    (lenF num bs).foldl kvApplyK c = if bs = [] then c else f c bs := by
  unfold lenF
  by_cases hb : bs = []
  · subst hb; rfl
  · simp only [hb, ite_false, List.foldl_cons, List.foldl_nil, hf]

/-- **`proto.Unmarshal` decodes a `KeyValue`'s encoding back to it.** -/
theorem kvDecodeInto_enc (c : KvC) (hu : ufWire kvSchema c.uf)
    (hk : c.key.length < 2 ^ 64) (hv : c.value.length < 2 ^ 64) :
    kvDecodeInto kvEmpty (kvEnc c) = some c := by
  rw [kvDecodeInto, kvEnc, Wire.decode_encode (kvRecs_ok c hk hv) hu]
  simp only [Option.map_some, Option.some.injEq, kvMerge, kvRecs, List.foldl_append]
  rw [foldl_lenF_kv (fun c bs => { c with key := bs }) 1 _ _ (fun c => rfl),
    foldl_varF_kv (fun c x => { c with createRevision := x }) 2 _ _ (fun c => by simp [kvApplyK, ofNat_uint]),
    foldl_varF_kv (fun c x => { c with modRevision := x }) 3 _ _ (fun c => by simp [kvApplyK, ofNat_uint]),
    foldl_varF_kv (fun c x => { c with version := x }) 4 _ _ (fun c => by simp [kvApplyK, ofNat_uint]),
    foldl_lenF_kv (fun c bs => { c with value := bs }) 5 _ _ (fun c => rfl),
    foldl_varF_kv (fun c x => { c with lease := x }) 6 _ _ (fun c => by simp [kvApplyK, ofNat_uint])]
  rcases c with ⟨k, a2, a3, a4, v, a6, u⟩
  simp only [kvEmpty, List.nil_append]
  by_cases h1 : k = [] <;> by_cases h2 : a2 = 0 <;> by_cases h3 : a3 = 0 <;> by_cases h4 : a4 = 0 <;>
    by_cases h5 : v = [] <;> by_cases h6 : a6 = 0 <;>
    simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] <;> subst_vars <;> rfl

theorem kvStep_drop {c c' : KvC} {num wt : Nat} {bs r : List w8}
    (h : kvStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold kvStep at h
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

theorem known_kv (num wt : Nat) :
    Wire.known kvSchema num wt = true ↔
      ((num = 1 ∨ num = 5) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 6) ∧ wt = 0) := by
  simp only [Wire.known, kvSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem kvStep_len (c : KvC) (num : Nat) (hn : num = 1 ∨ num = 5) (bs : List w8) :
    kvStep c num 2 bs = (Wire.readLen bs).map fun p => (kvApplyK c (num, .len p.1), p.2) := by
  unfold kvStep
  have : Wire.known kvSchema num 2 = true := (known_kv num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem kvStep_var (c : KvC) (num : Nat) (hn : num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 6) (bs : List w8) :
    kvStep c num 0 bs = (Wire.readVarint bs).map fun p => (kvApplyK c (num, .varint p.1), p.2) := by
  unfold kvStep
  have : Wire.known kvSchema num 0 = true := (known_kv num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem kvStep_unknown (c : KvC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 5) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 6) ∧ wt = 0))) :
    kvStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold kvStep
  have : Wire.known kvSchema num wt = false := by
    cases hk : Wire.known kvSchema num wt
    · rfl
    · exact absurd ((known_kv num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

theorem kvStep_size {c c1 : KvC} {num wt : Nat} {r r1 : List w8}
    (h : kvStep c num wt r = some (c1, r1)) :
    kvSize c1 + r1.length ≤ kvSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 5) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4 ∨ num = 6) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [kvStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hb := lenSize_le (r0.take m)
        simp only [List.length_take, List.length_drop] at hb ⊢
        have : min m r0.length = m := by omega
        rw [this] at hb
        rcases hn with rfl | rfl <;> simp only [kvApplyK, kvSize] <;> omega
    · rw [kvStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        rcases hn with rfl | rfl | rfl | rfl <;> simp only [kvApplyK, kvSize] <;> omega
  · rw [kvStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [kvSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem kvDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : KvC), bs.length ≤ n →
    kvDecodeInto c bs = some c' → kvSize c' ≤ kvSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [kvDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [kvDecodeInto_nil] at h
      cases h; simp
    rw [kvDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : kvStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := kvStep_size hst
        have hsuf := (kvStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-! ## Merging -/

def kvMergeC (c src : KvC) : KvC :=
  ⟨if src.key = [] then c.key else src.key,
   if src.createRevision = 0 then c.createRevision else src.createRevision,
   if src.modRevision = 0 then c.modRevision else src.modRevision,
   if src.version = 0 then c.version else src.version,
   if src.value = [] then c.value else src.value,
   if src.lease = 0 then c.lease else src.lease, c.uf ++ src.uf⟩

/-- Unknown fields with one more record are not empty. -/
theorem kvUfApp_ne_nil (u : List w8) (n t : Nat) (x : List w8) : ¬ u ++ Wire.tag n t ++ x = [] := by
  intro h
  have h1 := varintSize_pos1 (n * 8 + t)
  have h2 := congrArg List.length h
  simp only [List.length_append, List.length_nil, Wire.tag] at h2
  simp only [varintSize] at h1
  omega

theorem kvMergeC_empty (src : KvC) : kvMergeC kvEmpty src = src := by
  rcases src with ⟨k, a2, a3, a4, v, a6, u⟩
  simp only [kvMergeC, kvEmpty, List.nil_append]
  congr 1 <;> split <;> simp_all

end EtcdPb
end EtcdGrove
end Perennial
