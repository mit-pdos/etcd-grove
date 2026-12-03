/-
**Loops over a message's repeated fields, as the generated encoder methods run them** (#37 stage S3d,
`PbModelSize`/`PbModelAppend` of `ConfChangeV2`): pure facts their proofs share, proved apart from the
long proofs (`word` inside them leaves auxiliary lemmas the kernel refuses, `notes/decisions.md`, "A
Lean quirk"): a range loop's index against the slice's length (`rangeIdx_lt`, `rangeIdx_end`), the
running size sum (`cc2ChSize`, `sizeStep`), the append's length check (`lenCheck`), and
`Transition`'s part of `cc2EncC` (`cc2TrEnc`).
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The changes' part of `cc2Size`. -/
def cc2ChSize (chs : List CCSC) : Nat := (chs.map fun ch => 1 + varintSize (ccsSize ch) + ccsSize ch).sum

theorem cc2ChSize_take_succ (chs : List CCSC) (j : Nat) (ch : CCSC) (h : chs[j]? = some ch) :
    cc2ChSize (chs.take (j + 1)) = cc2ChSize (chs.take j) + (1 + varintSize (ccsSize ch) + ccsSize ch) := by
  unfold cc2ChSize
  rw [List.take_add_one, h]
  simp

theorem cc2ChSize_take_le (chs : List CCSC) (j : Nat) : cc2ChSize (chs.take j) ≤ cc2ChSize chs := by
  unfold cc2ChSize
  conv => rhs; rw [← List.take_append_drop j chs]
  rw [List.map_append, List.sum_append]; omega

/-- A range loop's index `j` below the slice's length `L`. -/
theorem rangeIdx_lt (j : Nat) (L : w64) (hL : 0 ≤ sint.Z L) (hj : j < sint.nat L) :
    sint.Z (W64 (j : Int)) < sint.Z L ∧ 0 ≤ sint.Z (W64 (j : Int)) ∧
      (sint.Z (W64 (j : Int))).toNat = j ∧ W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) :=
  ⟨by word, by word, by word, by word⟩

theorem rangeIdx_end (j : Nat) (L : w64) (hL : 0 ≤ sint.Z L) (hj : ¬ j < sint.nat L)
    (hj' : j ≤ sint.nat L) :
    ¬ sint.Z (W64 (j : Int)) < sint.Z L := by word

theorem rangeIdx_eq (j n : Nat) (h1 : j ≤ n) (h2 : ¬ j < n) : j = n := by omega

theorem uintOfSintZ (k : w64) (n : Nat) (h : sint.Z k = n) : uint.nat k = n := by word

/-- One change's size added to the running sum. -/
theorem sizeStep (nv k : w64) (A s : Nat) (hn : sint.Z nv = A) (hk : sint.Z k = s)
    (hb : A + (1 + varintSize s + s) < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = A + (1 + varintSize s + s) := by
  have hku : uint.nat k = s := uintOfSintZ k s hk
  rw [hku]
  word

/-- `Transition`'s part of `cc2EncC` (`cc2EncC_unfold`). -/
def cc2TrEnc (tr : Option w32) : List w8 :=
  match tr with | none => [] | some t => Wire.tag 1 0 ++ varintEnc (enumVarint t)

/-- The length check of one change: `len(b2) - before = k` makes `k` the encoding's length. -/
theorem lenCheck (b2len before k : w64) (n : Nat) (hb : sint.Z before + n = sint.Z b2len)
    (h0 : 0 ≤ sint.Z before) (h : b2len - before = k) :
    uint.nat k = n := by word

theorem lenCheck_ne (b2len before k : w64) (n : Nat) (hb : sint.Z before + n = sint.Z b2len)
    (h0 : 0 ≤ sint.Z before) (hk : sint.Z k = n) :
    b2len - before = k := by word


/-- One element's tag and varint added to the running size. -/
theorem sizeStep1 (nv e : w64) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + (1 + varintSize (uint.Z e).toNat) < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat e) : Int)) = A + (1 + varintSize (uint.Z e).toNat) := by
  have : (uint.Z e).toNat = uint.nat e := rfl
  rw [this] at hb ⊢
  word

/-- The unknown fields' length added to the running size. -/
theorem sizeAdd (nv : w64) (A L : Nat) (hn : sint.Z nv = A) (hb : A + L < 2 ^ 63) :
    sint.Z (nv + W64 (L : Int)) = A + L := by word

/-- A set `bool` field (`AutoLeave`) added to the running size: a tag and a one-byte varint. -/
theorem sizeStepBool (nv : w64) (A : Nat) (b : Bool) (hn : sint.Z nv = A) (hb : A + 2 < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (if b then W64 1 else W64 0)) : Int)) = A + 2 := by
  have : varintSize (uint.nat (if b then W64 1 else W64 0)) = 1 := by
    cases b <;> simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

/-! ### `ConfState`: four unpacked repeated `uint64`s -/

/-- An unpacked repeated `uint64` numbered `k`, as `PbModelAppend` writes it: each element's tag and
varint. -/
def repW64Enc (k : Nat) (xs : List w64) : List w8 :=
  (xs.map fun v => Wire.tag k 0 ++ varintEnc v.toNat).flatten

/-- **A `ConfState`'s encoding** (`csEncRaw`, `PbWireRaft.lean`). -/
def csEncC (c : CSC) : List w8 :=
  csEncRaw c.voters c.learners c.votersOutgoing c.learnersNext c.autoLeave c.uf

theorem encFields_rep (k : Nat) (xs : List w64) :
    Wire.encFields (xs.map fun v => (k, Wire.FVal.varint v.toNat)) = repW64Enc k xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.map_cons, Wire.encFields, ih, repW64Enc, List.flatten_cons]
    simp [Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-- **`csEncC` field by field**, as `PbModelAppend` writes it. -/
theorem csEncC_unfold (c : CSC) :
    csEncC c =
      repW64Enc 1 c.voters ++ repW64Enc 2 c.learners ++ repW64Enc 3 c.votersOutgoing ++
      repW64Enc 4 c.learnersNext ++
      (match c.autoLeave with | none => [] | some b => Wire.tag 5 0 ++ varintEnc (boolVarint b)) ++
      c.uf := by
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  simp only [csEncC, csEncRaw, csRecs, Wire.encode, Wire.encFields_append, encFields_rep]
  cases al <;> simp [Wire.encFields, Wire.optF, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

theorem repW64Enc_take_succ (k : Nat) (xs : List w64) (j : Nat) (v : w64) (h : xs[j]? = some v) :
    repW64Enc k (xs.take (j + 1)) = repW64Enc k (xs.take j) ++ (Wire.tag k 0 ++ varintEnc v.toNat) := by
  unfold repW64Enc
  rw [List.take_add_one, h]
  simp

theorem repW64Size_take_succ (xs : List w64) (j : Nat) (v : w64) (h : xs[j]? = some v) :
    repW64Size (xs.take (j + 1)) = repW64Size (xs.take j) + (1 + varintSize (uint.Z v).toNat) := by
  unfold repW64Size
  rw [List.take_add_one, h]
  simp

theorem repW64Size_take_le (xs : List w64) (j : Nat) : repW64Size (xs.take j) ≤ repW64Size xs := by
  unfold repW64Size
  conv => rhs; rw [← List.take_append_drop j xs]
  rw [List.map_append, List.sum_append]; omega

theorem repW64Enc_length (k : Nat) (xs : List w64) (hk : k * 8 < 128) :
    (repW64Enc k xs).length = repW64Size xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [repW64Enc, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih]
    simp only [repW64Size, List.map_cons, List.sum_cons, Wire.tag, Wire.varintEnc_lt128 (by omega : k * 8 + 0 < 128)]
    simp [varintSize, uint.Z]

/-- **A `ConfState`'s encoding has `PbModelSize`'s length.** -/
theorem csEncC_length (c : CSC) : (csEncC c).length = csSize c := by
  rw [csEncC_unfold]
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  simp only [List.length_append, repW64Enc_length _ _ (by decide : 1 * 8 < 128),
    repW64Enc_length _ _ (by decide : 2 * 8 < 128), repW64Enc_length _ _ (by decide : 3 * 8 < 128),
    repW64Enc_length _ _ (by decide : 4 * 8 < 128), csSize]
  cases al with
  | none => simp [optBoolSize]
  | some b =>
    simp only [optBoolSize, List.length_append, Wire.tag, Wire.varintEnc_lt128 (by decide : 5 * 8 + 0 < 128)]
    cases b <;> simp [boolVarint, Wire.varintEnc_lt128]


/-! ### `SnapshotMetadata`: a nested `ConfState` -/

/-- **A `SnapshotMetadata`'s encoding** (`metaEncRaw`, its conf state encoded by `csEncC`). -/
def metaEncC (m : SnapMetaC) : List w8 := metaEncRaw (m.confState.map csEncC) m.index m.term m.uf

/-- **`metaEncC` field by field**, as `PbModelAppend` writes it. -/
theorem metaEncC_unfold (m : SnapMetaC) :
    metaEncC m =
      (match m.confState with
        | none => [] | some c => Wire.tag 1 2 ++ varintEnc (csEncC c).length ++ csEncC c) ++
      (match m.index with | none => [] | some v => Wire.tag 2 0 ++ varintEnc v.toNat) ++
      (match m.term with | none => [] | some v => Wire.tag 3 0 ++ varintEnc v.toNat) ++ m.uf := by
  rcases m with ⟨cs, ix, tm, uf⟩
  cases cs <;> cases ix <;> cases tm <;>
    simp [metaEncC, metaEncRaw, metaRecs, Wire.encode, Wire.encFields, Wire.optF, Wire.record,
      Wire.FVal.wt, Wire.FVal.payload]

/-- **A `SnapshotMetadata`'s encoding has `PbModelSize`'s length.** -/
theorem metaEncC_length (m : SnapMetaC) : (metaEncC m).length = metaSize m := by
  rcases m with ⟨cs, ix, tm, uf⟩
  simp only [metaEncC, metaEncRaw, metaRecs, metaSize, Wire.encode_length, Wire.encFields_append]
  cases cs <;> cases ix <;> cases tm <;>
    (simp [Wire.optF, Wire.encFields, optW64Size, optVarintSize, lenSize, varint_record_length,
      len_record_length, csEncC_length]; try omega)

/-- A `w64` whose signed value is a natural below `2^63` is that natural's word. -/
theorem eqW64OfSint (k : w64) (n : Nat) (h : sint.Z k = n) : k = W64 (n : Int) ∧ uint.nat k = n := by
  constructor <;> word


/-! ### `Snapshot`: `Data` and a nested `SnapshotMetadata` -/

/-- **A `Snapshot`'s encoding** (`snapEncRaw`, its metadata encoded by `metaEncC`). -/
def snapEncC (s : SnapC) : List w8 := snapEncRaw s.data (s.metadata.map metaEncC) s.uf

/-- **`snapEncC` field by field**, as `PbModelAppend` writes it. -/
theorem snapEncC_unfold (s : SnapC) :
    snapEncC s =
      (match s.data with | none => [] | some d => Wire.tag 1 2 ++ (varintEnc d.length ++ d)) ++
      (match s.metadata with
        | none => [] | some m => Wire.tag 2 2 ++ varintEnc (metaEncC m).length ++ metaEncC m) ++ s.uf := by
  rcases s with ⟨dt, md, uf⟩
  cases dt <;> cases md <;>
    simp [snapEncC, snapEncRaw, snapRecs, Wire.encode, Wire.encFields, Wire.optF, Wire.record,
      Wire.FVal.wt, Wire.FVal.payload]

theorem metaSize_lt_of_snap (s : SnapC) (mm : SnapMetaC) (h : s.metadata = some mm)
    (hs : snapSize s < 2 ^ 63) : metaSize mm < 2 ^ 63 := by
  rcases s with ⟨dt, md, uf⟩
  simp only at h; subst h
  simp only [snapSize, lenSize] at hs; omega

/-- **A `Snapshot`'s encoding has `PbModelSize`'s length.** -/
theorem snapEncC_length (s : SnapC) : (snapEncC s).length = snapSize s := by
  rcases s with ⟨dt, md, uf⟩
  simp only [snapEncC, snapEncRaw, snapRecs, snapSize, Wire.encode_length, Wire.encFields_append]
  cases dt <;> cases md <;>
    simp [Wire.optF, Wire.encFields, optBytesSize, lenSize, len_record_length, metaEncC_length]

end pure

end EtcdGrove
end Perennial
