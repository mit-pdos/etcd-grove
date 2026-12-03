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

end pure

end EtcdGrove
end Perennial
