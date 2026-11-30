/-
`os.File.Seek.wp_end`/`wp_endOff` (`Off.lean`, `OffEnd.lean`) with the error's tree known (`osErrKnown err`,
`Proof/errors/ErrKnown.lean`: a `*PathError` of the failing errno), for `ZeroToEnd.specAuT` (bootstrap restart,
2026-11-30: `ReadAll`'s error arm gives `errIsTerm`). Copies of the two proofs, the error built by
`os.wp_wrapErrno_errno`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.os.OffEnd
public import Proof.errors.ErrKnown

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
variable [os.Assumptions]

theorem os.File.Seek.wp_endT (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o : w64)
    (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hfd : 0 ≤ fd.toInt) (hsz : m.size ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 2)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); os.ownFile f fd name dqf ∗
        osFd fd dq d ∗ osMeta d.ino dqm m ∗
        ((⌜n = W64 m.size ∧ err = interface.nil⌝ ∗ os.ownOff f (W64 m.size)) ∨
         (⌜err ≠ interface.nil⌝ ∗ os.ownOff f o ∗ osErrKnown err)) }} := by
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
  wp_apply wp_osFstat fd dq dqm d m CoPset.subseteq_top $$ Hinv Hosfd Hm as %sz %e %hr Hosfd Hm
  rcases hr with ⟨rfl, rfl⟩ | ⟨he, rfl⟩
  · rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
    simp only [Bool.not_true]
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
    · ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexists inner; iframe; iassumption
  · have he' : ¬ e = W64 0 := he
    simp only [decide_eq_false he', Bool.not_false]
    try wp_auto
    wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn as %err #Herr
    ihave %hne := os.errnoPathErr_ne err e $$ Herr
    ihave #Hk := osErrKnown_pathErr err e he' $$ Herr
    iapply HΦ
    iframe Hosfd Hm
    isplitl [Hfd]
    · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    · iright
      isplitr
      · ipureintro; exact hne
      iframe Hk; iexists inner; iframe; iassumption

theorem os.File.Seek.wp_endOffT (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o off : w64)
    (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hfd : 0 ≤ fd.toInt) (hsz : m.size ≤ 0xffffffff000)
    (h0 : 0 ≤ off.toInt) (hoff : off.toInt ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #off))
        (Val #(W64 2)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); os.ownFile f fd name dqf ∗
        osFd fd dq d ∗ osMeta d.ino dqm m ∗
        ((⌜n = W64 m.size + off ∧ m.size + off.toNat ≤ 0xffffffff000 ∧ err = interface.nil⌝ ∗
            os.ownOff f (W64 m.size + off)) ∨
         (⌜err ≠ interface.nil⌝ ∗ os.ownOff f o ∗ osErrKnown err)) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩, Hosfd, Hm⟩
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
  wp_apply wp_osFstat fd dq dqm d m CoPset.subseteq_top $$ Hinv Hosfd Hm as %sz %e %hr Hosfd Hm
  rcases hr with ⟨rfl, rfl⟩ | ⟨he, rfl⟩
  · rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
    simp only [Bool.not_true]
    try wp_auto
    have hm : sint.Z (W64 0x4000000000000000) = 2 ^ 62 := rfl
    have hs : sint.Z (W64 (m.size : Int)) = m.size := by
      show BitVec.toInt _ = _
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofInt]; split <;> omega
    have ho : sint.Z off = off.toInt := rfl
    have hn : sint.Z (W64 (m.size : Int) + off) = m.size + off.toInt := by
      have : (off.toInt) ≤ 0xffffffff000 := hoff
      word
    have hz : sint.Z (W64 0) = 0 := rfl
    have hS : sint.Z (W64 0xffffffff000) = 0xffffffff000 := rfl
    rw [decide_eq_false (show ¬ sint.Z (W64 (m.size : Int) + off) < sint.Z (W64 0) by
      rw [hn, hz]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int) + off) by
      rw [hm, hn]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int)) by
      rw [hm, hs]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z off by
      rw [hm, ho]; omega)]
    try wp_auto
    by_cases hbig : 0xffffffff000 < m.size + off.toInt
    · rw [decide_eq_true (show sint.Z (W64 0xffffffff000) < sint.Z (W64 (m.size : Int) + off) by
        rw [hS, hn]; omega)]
      try wp_auto
      wp_stub os.fsFdKind.impl
      wp_apply wp_osFdKind fd dq d CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
      try wp_auto
      wp_apply os.wp_wrapErrno_errno _ inner name (W64 22) $$ Hn as %err #Herr
      ihave %hne := os.errnoPathErr_ne err (W64 22) $$ Herr
      ihave #Hk := osErrKnown_pathErr err (W64 22) (by decide : (W64 22 : w64) ≠ 0) $$ Herr
      iapply HΦ
      iframe Hosfd Hm
      isplitl [Hfd]
      · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
      · iright
        isplitr
        · ipureintro; exact hne
        iframe Hk; iexists inner; iframe; iassumption
    · rw [decide_eq_false (show ¬ sint.Z (W64 0xffffffff000) < sint.Z (W64 (m.size : Int) + off) by
        rw [hS, hn]; omega)]
      try wp_auto
      iapply HΦ
      iframe Hosfd Hm
      isplitl [Hfd]
      · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
      · ileft
        isplitr
        · ipureintro
          refine ⟨rfl, ?_, rfl⟩
          have : (off.toNat : Int) = off.toInt := by
            have := BitVec.toInt_eq_toNat_cond off; split at this <;> omega
          omega
        iexists inner; iframe; iassumption
  · have he' : ¬ e = W64 0 := he
    simp only [decide_eq_false he', Bool.not_false]
    try wp_auto
    wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn as %err #Herr
    ihave %hne := os.errnoPathErr_ne err e $$ Herr
    ihave #Hk := osErrKnown_pathErr err e he' $$ Herr
    iapply HΦ
    iframe Hosfd Hm
    isplitl [Hfd]
    · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    · iright
      isplitr
      · ipureintro; exact hne
      iframe Hk; iexists inner; iframe; iassumption

end proof

end EtcdGrove
end Perennial
