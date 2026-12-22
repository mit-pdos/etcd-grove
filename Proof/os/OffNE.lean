/- Lean-first (no Rocq counterpart).

`f.Seek(0, io.SeekEnd)` with no error (`NoIoErr`, `notes/wal-units/noioerr.md`): `os.File.Seek.wp_proofEnd`
(`Off.lean`) over a semantics whose steps satisfy the premise **no I/O error on chosen files** (every
inode covered): its `fstat` returns the size (`wp_osFstatNE`), so `Seek` returns the size and `nil`.
-/
module

public import Proof.os.Off
public import GooseLang.Ext.Fs.NoErrSpecsOpen

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- **`f.Seek(0, io.SeekEnd)`, no error** (see the file header): the size, the offset set to it. -/
theorem os.File.Seek.wp_proofEndNE {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o : w64)
    (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hfd : 0 ≤ fd.toInt) (hsz : m.size ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 2)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); os.ownFile f fd name dqf ∗
        osFd fd dq d ∗ osMeta d.ino dqm m ∗ ⌜n = W64 m.size ∧ err = interface.nil⌝ ∗
        os.ownOff f (W64 m.size) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩, Hosfd, Hm⟩
  try simp only [os.modelOffMax, os.modelSeekMax, os.modelMaxRW]
  icombine Hf Hf' gives %hin
  cases hin
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  have hfd' : ¬ sint.Z fd < sint.Z (W64 0) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd
  rw [decide_eq_false hfd']
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKind fd dq d CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  try rw [show decide ((W64 0 : w64) = W64 0) = true from decide_eq_true rfl]
  try simp only [Bool.not_true]
  try wp_auto
  wp_stub os.fsFstat.impl
  wp_apply wp_osFstatNE hS fd dq dqm d m CoPset.subseteq_top $$ Hinv Hosfd Hm as Hosfd Hm
  try rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
  try simp only [Bool.not_true]
  try wp_auto
  try rw [show W64 m.size + W64 0 = W64 m.size from BitVec.add_zero _]
  have hz : sint.Z (W64 0) = 0 := rfl
  have hm : sint.Z (W64 0x4000000000000000) = 2 ^ 62 := rfl
  have hs : sint.Z (W64 (m.size : Int)) = m.size := by
    show BitVec.toInt _ = _
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofInt]; split <;> omega
  try rw [decide_eq_false (show ¬ sint.Z (W64 (m.size : Int)) < sint.Z (W64 0) by rw [hs, hz]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int)) by
    rw [hm, hs]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int)) by
    rw [hm, hs]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 0) by rw [hm, hz]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0xffffffff000) < sint.Z (W64 (m.size : Int)) by
    rw [hs, show sint.Z (W64 0xffffffff000) = 0xffffffff000 from rfl]; omega)]
  try wp_auto
  iapply HΦ
  iframe Hosfd Hm
  isplitl [Hfd]
  · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexists inner; iframe; iassumption

end proof

end EtcdGrove
end Perennial
