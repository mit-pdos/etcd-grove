/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__cleanupTmpDB.lean` (landing 2a). `tmpdb.Close()`
at bbolt's holder `tok` (the closer token alone) or `closed` (the database closed already), then `os.RemoveAll(d/bn)` (`specFileWith`, any share of the call permission: the
name holds no directory), each error logged. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__cleanupTmpDB
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpAttempt
public import Spec.go_etcd_io.bbolt.DB__Close
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The only changes allowed by the removal protocol are the old
history and a logged deletion. The caller's ticket follows either one. -/
private theorem ct_access [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (j : Ino) (bn : GoString) (m : Option GName) (h2 : NamesH) :
    os.RemoveAll.access (GF := GF) (hG := hG) j bn (.own (tmpQ m)) (fun h => tmpRest m j bn h h2) := by
  intro h i s hi
  cases m with
  | none =>
    simp only [tmpRest, tmpQ]
    iintro ⟨Hn, Hr⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hcl
    iframe Hn
    iintro %h' %hh Hn
    imod Hcl with -
    imodintro; iframe
  | some γ =>
    simp only [tmpRest, tmpQ]
    iintro ⟨Hn, #Hi, Hg⟩
    imod inv_acc tmpN_au $$ Hi with ⟨Hrow, Hclose⟩
    imod Hrow with Hrow
    iunfold tmpRowB at Hrow
    icases Hrow with ⟨%st, Hg', Ht⟩
    ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
    subst st
    isimp only [tmpContentsB, tmpPartB] at Ht
    icases Ht with ⟨%hb, ⟨Hother, %n, Hlb, %hs⟩, Hr⟩
    have hf := osNames_frac (GF := GF) j (.only [bn]) (1 : Qp).half (1 : Qp).half
    ihave Hfull := (hf h).2 $$ [$Hother $Hn]
    isimp only [Qp.half_add_half] at Hfull
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask ∖ ↑tmpN from Iris.Std.LawfulSet.empty_subset)) with Hmc
    imodintro
    iframe Hfull
    iintro %h' %hh Hn
    imod Hmc with -
    have hs' : tmpNamesSafeB j (.only [bn]) h' n := by
      rcases hh with rfl | ⟨x, rfl⟩
      · exact hs
      apply defragTmp_log hb hs
      intro a
      simp [restrictN_lookup _ _ _ (show (NameSet.only [bn]).Mem bn by simp [NameSet.Mem])]
    have hf' := (hf h').1
    rw [Qp.half_add_half] at hf'
    icases hf' $$ Hn with ⟨Hn, Hother⟩
    imod ghostVar_update_halves (some (bn, h')) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
    imod Hclose $$ [Hg' Hother Hlb Hr] with -
    · inext; iunfold tmpRowB; iexists some (bn, h'); iframe Hg'
      isimp only [tmpContentsB, tmpPartB]; iframe Hr Hother
      isplitr
      · ipureintro; exact hb
      iexists n; iframe Hlb; ipureintro; exact hs'
    imodintro; iframe Hn Hi Hg

theorem backend.backend.cleanupTmpDB.wp_proof
    (hClose : bbolt.DB.Close.spec (GF := GF) (hG := hG))
    (hRemoveAll : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.RemoveAll.specFileWith (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ZErr : zap.Error.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    backend.backend.cleanupTmpDB.spec (GF := GF) (hG := hG) := by
  intro _ _ _ b lg tmpdb γt i d bn j R qd qc h m h2 hbn hnd
  wp_start as ⟨#Hlg, #Hlgok, #Hit, #Hino, Hcl, #Hos, #Hsh, Hp, Hn, Hrest, Hperm⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  -- the holder: the closer token (`tok`), or the database closed already (`closed`)
  ihave Hhd : (∃ hd : bbolt.CloseHold GF, bbolt.closeTok hd γt ∗ bbolt.closeHold hd γt i ∅) $$ [Hcl]
  · icases Hcl with (Hcl | Hcl)
    · iexists bbolt.CloseHold.tok
      simp only [bbolt.closeTok, bbolt.closeHold]
      isplitl [Hcl]
      · iexact Hcl
      · iempintro
    · iexists bbolt.CloseHold.closed
      simp only [bbolt.closeTok, bbolt.closeHold]
      isplitl [Hcl]
      · iexact Hcl
      · iempintro
  icases Hhd with ⟨%hd, Hcl, Hch⟩
  wp_auto
  wp_apply (hClose hd tmpdb γt i ∅) $$ [$Hit $Hino $Hcl $Hch] as %cerr -
  try wp_auto
  rcases cerr with ei | _
  · try wp_auto
    wp_apply h_String _ _ as %f1 -
    try wp_auto
    wp_apply h_ZErr _ as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    try wp_auto
    wp_apply h_Error
    · iexact Hlgok
    try wp_auto
    try wp_auto
    wp_apply (hRemoveAll d bn j R qd qc h _ _ (ct_access j bn m h2) hbn hnd) $$ [$Hos $Hsh $Hp $Hn $Hrest $Hperm]
      as %rerr ⟨Hp, Hperm, Hr, -⟩
    icases Hr with ⟨%h', Hn, Hrest, %Hsub⟩
    try wp_auto
    rcases rerr with ei2 | _
    · try wp_auto
      wp_apply h_String _ _ as %f1 -
      try wp_auto
      wp_apply h_ZErr _ as %f2 -
      try wp_auto
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply h_Error
      · iexact Hlgok
      try wp_auto
      try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn Hrest
      ipureintro
      exact Hsub
    · try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn Hrest
      ipureintro
      exact Hsub
  · try wp_auto
    wp_apply (hRemoveAll d bn j R qd qc h _ _ (ct_access j bn m h2) hbn hnd) $$ [$Hos $Hsh $Hp $Hn $Hrest $Hperm]
      as %rerr ⟨Hp, Hperm, Hr, -⟩
    icases Hr with ⟨%h', Hn, Hrest, %Hsub⟩
    try wp_auto
    rcases rerr with ei2 | _
    · try wp_auto
      wp_apply h_String _ _ as %f1 -
      try wp_auto
      wp_apply h_ZErr _ as %f2 -
      try wp_auto
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply h_Error
      · iexact Hlgok
      try wp_auto
      try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn Hrest
      ipureintro
      exact Hsub
    · try wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn Hrest
      ipureintro
      exact Hsub

end proof

end EtcdGrove
end Perennial
