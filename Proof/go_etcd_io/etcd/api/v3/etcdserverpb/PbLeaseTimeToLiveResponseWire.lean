/-
**The wire format of an `etcdserverpb.LeaseTimeToLiveResponse`** (#37 S4.3 batch F, 2026-12-03; by the S4.1
recipe: `PbLeaseGrantResponseWire.lean`'s header and varints, its string a third `int64`, and
`PbLeaseLeasesResponseWire.lean`'s repeated field with `bytes` elements): `header` (a `ResponseHeader`), `ID`,
`TTL` and `grantedTTL` (`int64`), `keys` (`repeated bytes`).

`api/etcdserverpb/rpc.proto` (proto3):
`ResponseHeader header = 1;  int64 ID = 2;  int64 TTL = 3;  int64 grantedTTL = 4;  repeated bytes keys = 5;`

A repeated `bytes` field is written element by element, in order, each as its own record (its tag, its length,
its bytes), **an empty element included** (`codec_gen.go`'s `appendBytesSlice`: no proto3 emptiness test per
element); the decoder appends one copy per record (`consumeBytesSlice`), with no UTF-8 check (`bytes`, not
`string`). The content holds the elements in order (`keys`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `LeaseTimeToLiveResponse`'s wire content**: the sub-message's presence and content, the scalars, the
keys' bytes in order, and the unknown fields' bytes. -/
structure LeaseTTLRespC where
  header : Option HdrC
  id : w64
  ttl : w64
  grantedTtl : w64
  keys : List (List w8)
  uf : List w8

/-! ### A repeated `bytes` field (`bytesRep*`) -/

/-- A repeated `bytes` field numbered `num`: one record per element, in order (an empty one included). -/
def bytesRepF (num : Nat) (ks : List (List w8)) : List (Nat × Wire.FVal) := ks.map fun k => (num, .len k)

/-- One element's record size. -/
def bytesRecSize (k : List w8) : Nat := 1 + varintSize k.length + k.length

/-- A repeated `bytes` field's size (a small field number: a one-byte tag). -/
def bytesRepSize (ks : List (List w8)) : Nat := (ks.map bytesRecSize).sum

/-- A varint is at most one byte per unit, and one byte for `0`. -/
theorem varintSize_le_succ_rep : ∀ n : Nat, varintSize n ≤ n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold varintSize
    rw [varintEnc]
    split
    · simp
    · simp only [List.length_cons]
      have := ih (n / 128) (by omega)
      unfold varintSize at this
      omega

/-- **One element's record is at most `2 + 2·len` bytes** (C′ step 2, #90, 2026-12-09: the lessor's
`lease.keyCost`): `1 + varint(len) + len`, with `varint(len) ≤ len + 1`. -/
theorem bytesRecSize_le (k : List w8) : bytesRecSize k ≤ 2 + 2 * k.length := by
  have := varintSize_le_succ_rep k.length
  unfold bytesRecSize
  omega

/-- **A repeated `bytes` field is at most its elements' costs** (`2 + 2·len` each; the lessor's
`lease.keysCost`, which `lease.keysCost_le_itemCost` bounds by the item map's cost). -/
theorem bytesRepSize_le_costs (ks : List (List w8)) :
    bytesRepSize ks ≤ (ks.map fun k => 2 + 2 * k.length).sum := by
  induction ks with
  | nil => simp [bytesRepSize]
  | cons k ks ih =>
    have := bytesRecSize_le k
    simp only [bytesRepSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- One element's record, as the generated `PbModelAppend` writes it (`AppendTag`, then `AppendBytes`). -/
def bytesRec (num : Nat) (k : List w8) : List w8 := Wire.tag num 2 ++ (varintEnc k.length ++ k)

theorem encFields_bytesRepF (num : Nat) (ks : List (List w8)) :
    Wire.encFields (bytesRepF num ks) = ks.flatMap (bytesRec num) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [bytesRepF, List.map_cons] at ih ⊢
    simp only [Wire.encFields, List.flatMap_cons, ih, Wire.record, Wire.FVal.wt, Wire.FVal.payload, bytesRec]

theorem bytesRec_length (num : Nat) (h : num * 8 + 2 < 128) (k : List w8) :
    (bytesRec num k).length = bytesRecSize k := by
  simp [bytesRec, bytesRecSize, Wire.tag_length_small _ _ h, varintSize]
  omega

theorem flatMap_bytesRec_length (num : Nat) (h : num * 8 + 2 < 128) (ks : List (List w8)) :
    (ks.flatMap (bytesRec num)).length = bytesRepSize ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, bytesRec_length num h, bytesRepSize, List.map_cons,
      List.sum_cons]

theorem bytesRepSize_take_succ (ks : List (List w8)) (j : Nat) (k : List w8) (hk : ks[j]? = some k) :
    bytesRepSize (ks.take (j + 1)) = bytesRepSize (ks.take j) + bytesRecSize k := by
  unfold bytesRepSize
  rw [List.take_succ, hk]
  simp

theorem flatMap_bytesRec_take_succ (num : Nat) (ks : List (List w8)) (j : Nat) (k : List w8)
    (hk : ks[j]? = some k) :
    (ks.take (j + 1)).flatMap (bytesRec num) = (ks.take j).flatMap (bytesRec num) ++ bytesRec num k := by
  rw [List.take_succ, hk]
  simp

theorem bytesRepSize_append (ks : List (List w8)) (k : List w8) :
    bytesRepSize (ks ++ [k]) = bytesRepSize ks + bytesRecSize k := by
  simp [bytesRepSize]

theorem bytesRepSize_mem_le (ks : List (List w8)) (k : List w8) (hk : k ∈ ks) : bytesRecSize k ≤ bytesRepSize ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [bytesRepSize, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih hk; omega

/-- **protobuf's size of a `LeaseTimeToLiveResponse`.** -/
def leaseTTLRespSize (c : LeaseTTLRespC) : Nat :=
  optLenSize (c.header.map hdrSize) + varSize c.id + varSize c.ttl + varSize c.grantedTtl + bytesRepSize c.keys +
    c.uf.length

def leaseTTLRespRecs (c : LeaseTTLRespC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun h => .len (hdrEnc h)) c.header ++ varF 2 (uint.nat c.id) ++ varF 3 (uint.nat c.ttl) ++
    varF 4 (uint.nat c.grantedTtl) ++ bytesRepF 5 c.keys

/-- **The bytes protobuf-go writes for a `LeaseTimeToLiveResponse` holding `c`.** -/
def leaseTTLRespEnc (c : LeaseTTLRespC) : List w8 := Wire.encode (leaseTTLRespRecs c) c.uf

theorem varF_length_w64 (num : Nat) (h : num * 8 < 128) (x : w64) :
    (Wire.encFields (varF num (uint.nat x))).length = varSize x := by
  rw [varF_length num h]
  unfold varSize
  have hx : (uint.nat x = 0) ↔ x = 0 := uint_nat_eq_zero x
  by_cases hd : x = 0
  · simp [hd]
  · simp only [hd, show ¬ uint.nat x = 0 from fun h => hd (hx.1 h), ite_false]

theorem leaseTTLRespEnc_length (c : LeaseTTLRespC) : (leaseTTLRespEnc c).length = leaseTTLRespSize c := by
  unfold leaseTTLRespEnc leaseTTLRespRecs leaseTTLRespSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append, encFields_bytesRepF,
    flatMap_bytesRec_length 5 (by decide)]
  rw [varF_length_w64 2 (by decide), varF_length_w64 3 (by decide), varF_length_w64 4 (by decide)]
  have hh : (Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header)).length =
      optLenSize (c.header.map hdrSize) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload,
        Wire.tag_length_small, optLenSize, hdrEnc_length, varintSize] <;> omega
  rw [hh]

theorem encFields_varF_w64 (num : Nat) (x : w64) :
    Wire.encFields (varF num (uint.nat x)) = (if x = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat x)) := by
  have hx : (uint.nat x = 0) ↔ x = 0 := uint_nat_eq_zero x
  unfold varF
  by_cases hd : x = 0
  · simp [hd, Wire.encFields]
  · rw [if_neg hd, if_neg (show ¬ uint.nat x = 0 from fun h => hd (hx.1 h))]
    simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **`leaseTTLRespEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem leaseTTLRespEnc_unfold (c : LeaseTTLRespC) :
    leaseTTLRespEnc c =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) ++
      (if c.id = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.id)) ++
      (if c.ttl = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.ttl)) ++
      (if c.grantedTtl = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.grantedTtl)) ++
      c.keys.flatMap (bytesRec 5) ++ c.uf := by
  have h1 : Wire.encFields (Wire.optF 1 (fun h => .len (hdrEnc h)) c.header) =
      (match c.header with
        | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)) := by
    cases c.header <;>
      simp [Wire.optF, Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, hdrEnc_length]
  unfold leaseTTLRespEnc leaseTTLRespRecs Wire.encode
  rw [Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, Wire.encFields_append, h1,
    encFields_varF_w64, encFields_varF_w64, encFields_varF_w64, encFields_bytesRepF]

/-! ## The decoding -/

/-- **A known record merged into the content** (`PbModelDecodeField`'s known case: the header's bytes
decoded into the sub-message, allocated empty if nil; a scalar overwritten; a key appended), or `none` where
the sub-message's bytes do not decode. -/
def leaseTTLRespApplyK (c : LeaseTTLRespC) (p : Nat × Wire.FVal) : Option LeaseTTLRespC :=
  match p with
  | (1, .len bs) => (hdrDecodeInto (c.header.getD hdrEmpty) bs).map fun h => { c with header := some h }
  | (2, .varint n) => some { c with id := BitVec.ofNat 64 n }
  | (3, .varint n) => some { c with ttl := BitVec.ofNat 64 n }
  | (4, .varint n) => some { c with grantedTtl := BitVec.ofNat 64 n }
  | (5, .len bs) => some { c with keys := c.keys ++ [bs] }
  | _ => some c

/-- The records in order (the first that fails, fails). -/
def leaseTTLRespFold (oc : Option LeaseTTLRespC) (ks : List (Nat × Wire.FVal)) : Option LeaseTTLRespC :=
  ks.foldl (fun oc p => oc.bind (leaseTTLRespApplyK · p)) oc

/-- **`bs` decoded into a `LeaseTimeToLiveResponse` holding `c`** (merging), or `none` where it errs. -/
def leaseTTLRespDecodeInto (c : LeaseTTLRespC) (bs : List w8) : Option LeaseTTLRespC :=
  (Wire.decode leaseTTLRespSchema bs).bind fun p =>
    (leaseTTLRespFold (some c) p.1).map fun c' => { c' with uf := c.uf ++ p.2 }

def leaseTTLRespEmpty : LeaseTTLRespC := ⟨none, 0, 0, 0, [], []⟩

/-- **`proto.Unmarshal` into a `LeaseTimeToLiveResponse`.** -/
def leaseTTLRespDecodeC (bs : List w8) : Option LeaseTTLRespC := leaseTTLRespDecodeInto leaseTTLRespEmpty bs

/-- One record's value (`PbModelDecodeField`). -/
def leaseTTLRespStep (c : LeaseTTLRespC) (num wt : Nat) (bs : List w8) : Option (LeaseTTLRespC × List w8) :=
  if Wire.known leaseTTLRespSchema num wt then
    match Wire.readKnown wt bs with
    | none => none
    | some (v, r) => (leaseTTLRespApplyK c (num, v)).map fun c' => (c', r)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem leaseTTLRespFold_none (ks : List (Nat × Wire.FVal)) : leaseTTLRespFold none ks = none := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simpa [leaseTTLRespFold] using ih

theorem leaseTTLRespApplyK_uf {c c' : LeaseTTLRespC} {p : Nat × Wire.FVal}
    (h : leaseTTLRespApplyK c p = some c') : c'.uf = c.uf := by
  unfold leaseTTLRespApplyK at h
  split at h
  · simp at h; obtain ⟨a, -, rfl⟩ := h; rfl
  all_goals (cases h; rfl)

theorem leaseTTLRespApplyK_setuf (c : LeaseTTLRespC) (u : List w8) (p : Nat × Wire.FVal) :
    leaseTTLRespApplyK { c with uf := u } p =
      (leaseTTLRespApplyK c p).map fun c' => { c' with uf := u } := by
  unfold leaseTTLRespApplyK
  split
  · cases hdrDecodeInto _ _ <;> rfl
  all_goals rfl

theorem leaseTTLRespFold_setuf (ks : List (Nat × Wire.FVal)) : ∀ (c : LeaseTTLRespC) (u : List w8),
    leaseTTLRespFold (some { c with uf := u }) ks =
      (leaseTTLRespFold (some c) ks).map fun c' => { c' with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [leaseTTLRespFold, List.foldl_cons, Option.bind_some]
    rw [leaseTTLRespApplyK_setuf]
    cases h : leaseTTLRespApplyK c p with
    | none =>
      have h0 : List.foldl (fun oc p => oc.bind (leaseTTLRespApplyK · p)) none ks = none :=
        leaseTTLRespFold_none ks
      simp [h0]
    | some c1 =>
      simp only [Option.map_some]
      have := ih c1 u
      simp only [leaseTTLRespFold] at this
      exact this

theorem leaseTTLRespDecodeInto_nil (c : LeaseTTLRespC) : leaseTTLRespDecodeInto c [] = some c := by
  simp [leaseTTLRespDecodeInto, Wire.decode_nil, leaseTTLRespFold]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem leaseTTLRespDecodeInto_step (c : LeaseTTLRespC) (bs : List w8) (hne : bs ≠ []) :
    leaseTTLRespDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match leaseTTLRespStep c num wt r with
          | none => none
          | some (c', r') => leaseTTLRespDecodeInto c' r' := by
  unfold leaseTTLRespDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold leaseTTLRespStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only
        cases ha : leaseTTLRespApplyK c (num, v) with
        | none =>
          simp only [Option.map_none]
          cases hd : Wire.decode leaseTTLRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseTTLRespFold, List.foldl_cons, ha]
            have := leaseTTLRespFold_none p.1
            simp only [leaseTTLRespFold] at this
            simp [this]
        | some c1 =>
          simp only [Option.map_some]
          cases hd : Wire.decode leaseTTLRespSchema r' with
          | none => rfl
          | some p =>
            simp only [Option.map_some, Option.bind_some, leaseTTLRespFold, List.foldl_cons, ha]
            have hu := leaseTTLRespApplyK_uf ha
            cases hf : List.foldl (fun oc p => oc.bind (leaseTTLRespApplyK · p)) (some c1) p.1 with
            | none => rfl
            | some c2 =>
              simp only [Option.map_some, Option.some.injEq]
              rw [hu]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some]
        cases hd : Wire.decode leaseTTLRespSchema r' with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          rw [leaseTTLRespFold_setuf p.1 c (c.uf ++ Wire.tag num wt ++ r.take (r.length - r'.length))]
          cases hf : leaseTTLRespFold (some c) p.1 with
          | none => rfl
          | some c2 =>
            simp only [Option.map_some, List.append_assoc]

/-! ## The round trip -/

/-- **The unknown fields of every level are as the decoder leaves them.** -/
def leaseTTLRespUfValid (c : LeaseTTLRespC) : Prop :=
  ufWire leaseTTLRespSchema c.uf ∧ (∀ h, c.header = some h → ufWire respHeaderSchema h.uf)

theorem leaseTTLRespRecs_ok (c : LeaseTTLRespC) (hs : leaseTTLRespSize c < 2 ^ 63) :
    ∀ p ∈ leaseTTLRespRecs c, Wire.RecOk leaseTTLRespSchema p := by
  intro p hp
  rcases c with ⟨h, x, y, z, ks, u⟩
  simp only [leaseTTLRespRecs, Wire.optF, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · cases h with
    | none => simp at hp
    | some h =>
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, by simp, by simp [Wire.known, leaseTTLRespSchema, Wire.FVal.wt], ?_⟩
      show (hdrEnc h).length < 2 ^ 64
      rw [hdrEnc_length]
      simp only [leaseTTLRespSize, Option.map_some, optLenSize] at hs
      omega
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseTTLRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseTTLRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · unfold varF at hp
    split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by simp, by simp [Wire.known, leaseTTLRespSchema, Wire.FVal.wt],
        by simp [Wire.FVal.Fits, uint.nat]; omega⟩
  · simp only [bytesRepF, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨by simp, by simp, by simp [Wire.known, leaseTTLRespSchema, Wire.FVal.wt], ?_⟩
    show k.length < 2 ^ 64
    have := bytesRepSize_mem_le ks k hk
    simp only [leaseTTLRespSize] at hs
    unfold bytesRecSize at this
    omega

theorem leaseTTLRespFold_append (oc : Option LeaseTTLRespC) (a b : List (Nat × Wire.FVal)) :
    leaseTTLRespFold oc (a ++ b) = leaseTTLRespFold (leaseTTLRespFold oc a) b := by
  simp [leaseTTLRespFold, List.foldl_append]

theorem leaseTTLRespFold_bytesRep (ks : List (List w8)) :
    ∀ c : LeaseTTLRespC, leaseTTLRespFold (some c) (bytesRepF 5 ks) = some { c with keys := c.keys ++ ks } := by
  induction ks with
  | nil => intro c; simp [leaseTTLRespFold, bytesRepF]
  | cons k ks ih =>
    intro c
    have := ih { c with keys := c.keys ++ [k] }
    simp only [leaseTTLRespFold, bytesRepF, List.map_cons, List.foldl_cons, Option.bind_some,
      leaseTTLRespApplyK] at this ⊢
    rw [this]
    simp

/-- **`proto.Unmarshal` decodes a `LeaseTimeToLiveResponse`'s encoding back to it.** -/
theorem leaseTTLRespDecodeC_enc (c : LeaseTTLRespC) (hu : leaseTTLRespUfValid c)
    (hs : leaseTTLRespSize c < 2 ^ 63) :
    leaseTTLRespDecodeC (leaseTTLRespEnc c) = some c := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [leaseTTLRespDecodeC, leaseTTLRespDecodeInto, leaseTTLRespEnc,
    Wire.decode_encode (leaseTTLRespRecs_ok c hs) hu0]
  rcases c with ⟨h, x, y, z, ks, u⟩
  simp only [Option.bind_some, leaseTTLRespRecs, leaseTTLRespFold_append]
  have e1 : leaseTTLRespFold (some leaseTTLRespEmpty) (Wire.optF 1 (fun h => .len (hdrEnc h)) h) =
      some { leaseTTLRespEmpty with header := h } := by
    cases h with
    | none => rfl
    | some h =>
      have := hdrDecodeInto_enc h (hu1 h rfl)
      simp [leaseTTLRespFold, leaseTTLRespApplyK, leaseTTLRespEmpty, this, Wire.optF]
  have e2 : ∀ c0 : LeaseTTLRespC, leaseTTLRespFold (some c0) (varF 2 (uint.nat x)) =
      some { c0 with id := if x = 0 then c0.id else x } := by
    intro c0
    unfold varF
    by_cases hx : x = 0
    · subst hx; simp [leaseTTLRespFold]
    · have : ¬ uint.nat x = 0 := fun e => hx ((uint_nat_eq_zero x).1 e)
      simp only [this, hx, ite_false, leaseTTLRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseTTLRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e3 : ∀ c0 : LeaseTTLRespC, leaseTTLRespFold (some c0) (varF 3 (uint.nat y)) =
      some { c0 with ttl := if y = 0 then c0.ttl else y } := by
    intro c0
    unfold varF
    by_cases hy : y = 0
    · subst hy; simp [leaseTTLRespFold]
    · have : ¬ uint.nat y = 0 := fun e => hy ((uint_nat_eq_zero y).1 e)
      simp only [this, hy, ite_false, leaseTTLRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseTTLRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  have e4 : ∀ c0 : LeaseTTLRespC, leaseTTLRespFold (some c0) (varF 4 (uint.nat z)) =
      some { c0 with grantedTtl := if z = 0 then c0.grantedTtl else z } := by
    intro c0
    unfold varF
    by_cases hz : z = 0
    · subst hz; simp [leaseTTLRespFold]
    · have : ¬ uint.nat z = 0 := fun e => hz ((uint_nat_eq_zero z).1 e)
      simp only [this, hz, ite_false, leaseTTLRespFold, List.foldl_cons, List.foldl_nil, Option.bind_some,
        leaseTTLRespApplyK]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [uint.nat]
  rw [e1, e2, e3, e4, leaseTTLRespFold_bytesRep ks]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    (try simp only [Option.map_some, Option.some.injEq, leaseTTLRespEmpty, List.nil_append]) <;>
    (try rw [if_neg hx]) <;> (try rw [if_neg hy]) <;> (try rw [if_neg hz]) <;>
    (try subst hx) <;> (try subst hy) <;> (try subst hz) <;> rfl

theorem leaseTTLRespStep_drop {c c' : LeaseTTLRespC} {num wt : Nat} {bs r : List w8}
    (h : leaseTTLRespStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold leaseTTLRespStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨v, r'⟩ := p
      simp only [hk] at h
      cases ha : leaseTTLRespApplyK c (num, v) <;> simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop hk, Nat.le_of_lt (Wire.readKnown_suffix hk)⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_leaseTTLResp (num wt : Nat) :
    Wire.known leaseTTLRespSchema num wt = true ↔
      ((num = 1 ∨ num = 5) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 0) := by
  simp only [Wire.known, leaseTTLRespSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

theorem leaseTTLRespStep_len (c : LeaseTTLRespC) (num : Nat) (hn : num = 1 ∨ num = 5) (bs : List w8) :
    leaseTTLRespStep c num 2 bs =
      match Wire.readLen bs with
      | none => none
      | some (body, r) => (leaseTTLRespApplyK c (num, .len body)).map fun c' => (c', r) := by
  unfold leaseTTLRespStep
  have : Wire.known leaseTTLRespSchema num 2 = true := (known_leaseTTLResp num 2).2 (Or.inl ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readLen bs <;> rfl

theorem leaseTTLRespStep_var (c : LeaseTTLRespC) (num : Nat) (hn : num = 2 ∨ num = 3 ∨ num = 4) (bs : List w8) :
    leaseTTLRespStep c num 0 bs =
      (Wire.readVarint bs).bind fun p => (leaseTTLRespApplyK c (num, .varint p.1)).map fun c' => (c', p.2) := by
  unfold leaseTTLRespStep
  have : Wire.known leaseTTLRespSchema num 0 = true := (known_leaseTTLResp num 0).2 (Or.inr ⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem leaseTTLRespStep_unknown (c : LeaseTTLRespC) (num wt : Nat) (bs : List w8)
    (h : ¬ (((num = 1 ∨ num = 5) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 0))) :
    leaseTTLRespStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold leaseTTLRespStep
  have : Wire.known leaseTTLRespSchema num wt = false := by
    cases hk : Wire.known leaseTTLRespSchema num wt
    · rfl
    · exact absurd ((known_leaseTTLResp num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's validity and size -/

theorem leaseTTLRespStep_size {c c1 : LeaseTTLRespC} {num wt : Nat} {r r1 : List w8}
    (h : leaseTTLRespStep c num wt r = some (c1, r1)) :
    leaseTTLRespSize c1 + r1.length ≤ leaseTTLRespSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : ((num = 1 ∨ num = 5) ∧ wt = 2) ∨ ((num = 2 ∨ num = 3 ∨ num = 4) ∧ wt = 0)
  · rcases hk with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · rw [leaseTTLRespStep_len c num hn] at h
      cases hl : Wire.readLen r with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨body, r'⟩ := p
        simp only [hl] at h
        obtain ⟨m, r0, hv, hm, rfl, rfl⟩ := Wire.readLen_some hl
        obtain ⟨hs, -⟩ := readVarint_size hv
        have hbl : (r0.take m).length = m := by simp; omega
        rcases hn with rfl | rfl
        · simp only [leaseTTLRespApplyK] at h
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
            simp only [leaseTTLRespSize, Option.map_some, List.length_drop]
            omega
        · simp only [leaseTTLRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [leaseTTLRespSize, bytesRepSize_append, bytesRecSize, hbl, List.length_drop]
          omega
    · rw [leaseTTLRespStep_var c num hn] at h
      cases hv : Wire.readVarint r with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨x, r'⟩ := p
        simp only [hv, Option.bind_some] at h
        obtain ⟨hs, hx⟩ := readVarint_size hv
        have := varSize_ofNat_le x hx
        have hpx := varintSize_pos1 x
        rcases hn with rfl | rfl | rfl <;>
          simp only [leaseTTLRespApplyK, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp only [leaseTTLRespSize] <;> (repeat' split) <;> omega
  · rw [leaseTTLRespStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [leaseTTLRespSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

theorem leaseTTLRespDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : LeaseTTLRespC), bs.length ≤ n →
    leaseTTLRespDecodeInto c bs = some c' → leaseTTLRespSize c' ≤ leaseTTLRespSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [leaseTTLRespDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [leaseTTLRespDecodeInto_nil] at h
      cases h; simp
    rw [leaseTTLRespDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : leaseTTLRespStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := leaseTTLRespStep_size hst
        have hsuf := (leaseTTLRespStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `LeaseTimeToLiveResponse` is no bigger than its bytes.** -/
theorem leaseTTLRespDecodeC_size {bs : List w8} {c : LeaseTTLRespC} (h : leaseTTLRespDecodeC bs = some c) :
    leaseTTLRespSize c ≤ bs.length := by
  have := leaseTTLRespDecodeInto_size bs.length bs leaseTTLRespEmpty c (Nat.le_refl _) h
  simpa [leaseTTLRespSize, leaseTTLRespEmpty, optLenSize, varSize, bytesRepSize] using this

/-- The sub-message's unknown fields are valid. -/
def leaseTTLRespSubValid (c : LeaseTTLRespC) : Prop :=
  ∀ h, c.header = some h → ufWire respHeaderSchema h.uf

theorem leaseTTLRespApplyK_valid {c c1 : LeaseTTLRespC} {p : Nat × Wire.FVal}
    (hc : leaseTTLRespSubValid c) (h : leaseTTLRespApplyK c p = some c1) : leaseTTLRespSubValid c1 := by
  unfold leaseTTLRespApplyK at h
  split at h
  · simp at h
    obtain ⟨h', hd, rfl⟩ := h
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    refine hdrDecodeInto_uf ?_ hd
    cases hh : c.header with
    | none => exact .nil
    | some h0 => exact hc h0 hh
  all_goals (cases h; exact hc)

theorem leaseTTLRespFold_valid (ks : List (Nat × Wire.FVal)) : ∀ (c c' : LeaseTTLRespC),
    leaseTTLRespSubValid c → leaseTTLRespFold (some c) ks = some c' → leaseTTLRespSubValid c' := by
  induction ks with
  | nil => intro c c' hc h; simp [leaseTTLRespFold] at h; subst h; exact hc
  | cons p ks ih =>
    intro c c' hc h
    simp only [leaseTTLRespFold, List.foldl_cons, Option.bind_some] at h
    cases h1 : leaseTTLRespApplyK c p with
    | none =>
      rw [h1] at h
      have := leaseTTLRespFold_none ks
      simp only [leaseTTLRespFold] at this
      rw [this] at h; cases h
    | some c1 =>
      rw [h1] at h
      exact ih c1 c' (leaseTTLRespApplyK_valid hc h1) h

/-- **The decoded content's unknown fields, at every level, are as the decoder leaves them.** -/
theorem leaseTTLRespDecodeC_valid {bs : List w8} {c : LeaseTTLRespC} (h : leaseTTLRespDecodeC bs = some c) :
    leaseTTLRespUfValid c := by
  unfold leaseTTLRespDecodeC leaseTTLRespDecodeInto at h
  cases hd : Wire.decode leaseTTLRespSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.bind_some] at h
    cases hf : leaseTTLRespFold (some leaseTTLRespEmpty) p.1 with
    | none => simp [hf] at h
    | some c' =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := leaseTTLRespFold_valid p.1 leaseTTLRespEmpty c'
        (by intro h e; simp [leaseTTLRespEmpty] at e) hf
      refine ⟨?_, hv⟩
      simpa [leaseTTLRespEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

end EtcdPb
end EtcdGrove
end Perennial
