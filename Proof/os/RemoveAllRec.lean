/-
`os.RemoveAll`'s `model.removeAllFrom(pfd, d, b)` (over the calls relative to the parent's fd `pfd`,
#88 R2) of an entry holding anything, with the whole claims of every directory under it
(`wp_removeAllFrom_sub`), by induction on the number of claims: a name holding a file or nothing is
`RemoveAllAt.lean`'s; a directory `J` (`wp_removeAllFrom_subDir`) is its passes (an `openat` of `J`
through `pfd`, then chunks of names read through the new fd, each chunk's names removed by the
induction hypothesis through that fd, on the claims but `J`'s (the pool, `os.rmPool`), which cover
each name's subtree (`subCover_pool`: no directory under `J` is `J`, `ClRanked`)), then its
`unlinkat(AT_REMOVEDIR)`. The reads take a claim on no name (`.only []`): they need no completeness,
and the chunk's removals between them change `J`'s claim. For `RemoveAllSub.lean` (`specSubS`) and
`RemoveAll.lean` (`specDirS`). Lean-first; untrusted.
-/
module

public import Proof.AbstractBullets
public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.RemoveAllTop
public import Proof.os.RemoveAllCover
public import Proof.os.RemoveAllAtDir

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -14% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.osClaimsW_append (a b : List Claim) :
    osClaimsW (GF := GF) (a ++ b) ⊣⊢ osClaimsW a ∗ osClaimsW b := by
  unfold osClaimsW; exact BigSepL.bigSepL_append

theorem os.osClaimsW_cons (x : Claim) (a : List Claim) :
    osClaimsW (GF := GF) (x :: a) ⊣⊢ osNames x.1 x.2.1 (DFrac.own 1) x.2.2 ∗ osClaimsW a := by
  unfold osClaimsW; exact BigSepL.bigSepL_cons

/-- A claim taken out of the middle of a list. -/
theorem os.osClaimsW_take (a b : List Claim) (x : Claim) :
    osClaimsW (GF := GF) (a ++ x :: b) ⊢ osClaimsW (a ++ b) ∗ osNames x.1 x.2.1 (DFrac.own 1) x.2.2 := by
  iintro H
  icases (os.osClaimsW_append a _).1 $$ H with ⟨Ha, Hb⟩
  icases (os.osClaimsW_cons x b).1 $$ Hb with ⟨Hx, Hb⟩
  iframe Hx
  iapply (os.osClaimsW_append a b).2
  iframe

/-- A claim put back in the middle of a list. -/
theorem os.osClaimsW_put (a b : List Claim) (x : Claim) :
    osClaimsW (GF := GF) (a ++ b) ∗ osNames x.1 x.2.1 (DFrac.own 1) x.2.2 ⊢ osClaimsW (a ++ x :: b) := by
  iintro ⟨H, Hx⟩
  icases (os.osClaimsW_append a b).1 $$ H with ⟨Ha, Hb⟩
  iapply (os.osClaimsW_append a _).2
  iframe Ha
  iapply (os.osClaimsW_cons x b).2
  iframe

/-- **After the removal of `b` of `j`** (its claim's history `h` before, the claims `cl` of the
directories under it): the claim on `b`, holding what it held or nothing; the claims, holding some of
what they held (`specSubS`'s post). -/
def os.rmSubOut (j : Ino) (b : GoString) (h : NamesH) (cl : List Claim) (G : Prop) : IProp GF :=
  iprop(∃ (h' : NamesH) (cl' : List Claim), osNames j (.only [b]) (DFrac.own 1) h' ∗ osClaimsW cl' ∗
    ⌜EntsSub h'.cur h.cur ∧ ClsSub cl' cl ∧ (G → h'.cur !! b = none)⌝)

/-- **The pool of a directory's removal**: the claims `l1 ++ l2` of the directories under it (but its
own), each holding some of what it held. -/
def os.rmPool (l1 l2 : List Claim) : IProp GF :=
  iprop(∃ pool : List Claim, osClaimsW pool ∗ ⌜ClsSub pool (l1 ++ l2)⌝)

/-- The removal's state of a directory `J` (`rmAllOutP`: its first arm says `P`) and its pool, as
`rmSubOut`, `b` gone when `G` (which excludes `P`). -/
theorem os.rmSubOut_ofP (j : Ino) (b : GoString) (J : Ino) (h hJ0 : NamesH) (l1 l2 : List Claim)
    (P G : Prop) (hG : G → ¬ P) :
    os.rmAllOutP (GF := GF) j b J h hJ0 P ∗ os.rmPool l1 l2 ⊢
      os.rmSubOut j b h (l1 ++ (J, NameSet.except [], hJ0) :: l2) G := by
  unfold os.rmAllOutP os.rmPool os.rmSubOut
  iintro ⟨⟨%h', %hJ', Hb, HJ, %hsub, Ho⟩, %pool, Hpw, %hpool⟩
  obtain ⟨a1, a2, rfl, h1, h2⟩ := hpool.split
  have hcl : ClsSub (a1 ++ (J, NameSet.except [], hJ') :: a2) (l1 ++ (J, NameSet.except [], hJ0) :: l2) :=
    h1.append ⟨rfl, hsub, h2⟩
  iexists h', a1 ++ (J, NameSet.except [], hJ') :: a2
  iframe Hb
  isplitl [Hpw HJ]
  · iapply os.osClaimsW_put a1 a2 (J, NameSet.except [], hJ'); iframe
  icases Ho with (%he | ⟨%x, %s, -, %he⟩)
  · obtain ⟨rfl, hP⟩ := he
    ipureintro; exact ⟨EntsSub.refl _, hcl, fun hg => absurd hP (hG hg)⟩
  · ipureintro
    refine ⟨?_, hcl, fun _ => ?_⟩
    · rw [he.1]; simp only [NamesH.log]; exact EntsSub.restrictN_delete (EntsSub.refl _)
    · rw [he.1]
      simp [NamesH.log, restrictN_lookup _ _ _ (show (NameSet.only [b]).Mem b by simp [NameSet.Mem])]

/-- `rmAllOutP` of any `P` is one of `True`. -/
theorem os.rmAllOutP_true (j : Ino) (b : GoString) (J : Ino) (h hJ0 : NamesH) (P : Prop) :
    os.rmAllOutP (GF := GF) j b J h hJ0 P ⊢ os.rmAllOutP j b J h hJ0 True := by
  iintro H
  ihave H := os.rmAllOutP_out _ _ _ _ _ _ $$ H
  iapply os.rmAllOutP_of _ _ _ _ _ _ trivial $$ H

/-- `os.entsSub_merge1` from the name's claim holding some of what it held. -/
theorem os.entsSub_merge1' {J : Ino} {c : GoString} {hJ hc' h'' : NamesH} {e0 : Ents}
    (hsub : EntsSub hJ.cur e0) (hlo : EntsSub hc'.cur (hJ.restrict J (.only [c])).cur)
    (hm : h''.cur !! c = hc'.cur !! c ∧
      ∀ x, x ≠ c → h''.cur !! x = (hJ.restrict J (.except [c])).cur !! x) :
    EntsSub h''.cur e0 := by
  intro x n hx
  by_cases hxc : x = c
  · subst hxc
    rw [hm.1] at hx
    have := hlo x n hx
    simp only [NamesH.restrict] at this
    exact hsub x n (EntsSub.restrictN _ _ x n this)
  · rw [hm.2 x hxc] at hx
    simp only [NamesH.restrict] at hx
    exact hsub x n (EntsSub.restrictN _ _ x n hx)

/-- A claim on no name. -/
theorem os.osNames_empty (J : Ino) (dq : DFrac) : ⊢ osNames (GF := GF) J (.only []) dq NamesH.empty := by
  unfold osNames
  split
  · ipureintro; rfl
  · exact absurd rfl ‹_›

/-- **After the removal of the directory `J` at `b` of `j`** (`removeAllFrom`'s, below the claims
`rmSubOut` says): its state says some `P` (`rmAllOutP`), which `G` excludes, and the pool. -/
def os.rmSubOutP (j : Ino) (b : GoString) (J : Ino) (h hJ0 : NamesH) (l1 l2 : List Claim) (G : Prop) :
    IProp GF :=
  iprop(∃ P : Prop, ⌜G → ¬ P⌝ ∗ os.rmAllOutP j b J h hJ0 P ∗ os.rmPool l1 l2)

theorem os.rmSubOutP_out (j : Ino) (b : GoString) (J : Ino) (h hJ0 : NamesH) (l1 l2 : List Claim)
    (G : Prop) :
    os.rmSubOutP (GF := GF) j b J h hJ0 l1 l2 G ⊢ os.rmSubOut j b h (l1 ++ (J, NameSet.except [], hJ0) :: l2) G := by
  unfold os.rmSubOutP
  iintro ⟨%P, %hG, Hst, Hpool⟩
  iapply os.rmSubOut_ofP j b J h hJ0 l1 l2 P G hG $$ [Hst Hpool]
  iframe

/-- The claim of a directory whose entries are files covers its subtree. -/
theorem os.subCover_filesOnly {J : Ino} {hJ : NamesH} (hfo : FilesOnly hJ.cur) :
    SubCover ([] ++ (J, NameSet.except [], hJ) :: []) (some (.dir J)) := by
  intro J1 hJ1 X hr
  cases hJ1
  cases hr with
  | refl => exact ⟨hJ, by simp⟩
  | step _ K _ h' c hm hc _ =>
    simp only [List.nil_append, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    obtain ⟨i, hi⟩ := hfo c _ hc
    cases hi

/-- The claim of a directory whose entries are files is ranked. -/
theorem os.clRanked_filesOnly {J : Ino} {hJ : NamesH} (hfo : FilesOnly hJ.cur) :
    ClRanked ([] ++ (J, NameSet.except [], hJ) :: []) := by
  refine ⟨fun _ => 0, fun c hc x K hK => ?_⟩
  simp only [List.nil_append, List.mem_singleton] at hc
  subst hc
  obtain ⟨i, hi⟩ := hfo x _ hK
  cases hi

/-- The pool of no claim. -/
theorem os.rmPool_nil : ⊢ os.rmPool (GF := GF) [] [] := by
  unfold os.rmPool osClaimsW
  iexists []
  isplitl
  · iapply BigSepL.bigSepL_nil.2; iempintro
  · ipureintro; exact ClsSub.refl _

/-- **`removeAllFrom(pfd, d, b)` of an entry holding anything**, through a shared fd `pfd` on `d`'s
directory, with the claims `cl` of the directories under it, at most `n` of them, under a guard of
`d`'s root. -/
abbrev os.rmSubSpec (n : Nat) : Prop :=
  ∀ (pfd : w64) (ph : DirPhS) (d b : GoString) (j : Ino) (R : Roots) (qd : Qp) (h : NamesH)
    (cl : List Claim) (q g : Qp) (t sg : Nat) (pg : GoString),
  cl.length ≤ n → NameOk b → SubCover cl (h.cur !! b) → ClRanked cl → q + g = 1 →
  callKey R pg = callKey R d →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osDirFdS pfd j ph ∗ osNames j (.only [b]) (DFrac.own 1) h ∗ osClaimsW cl ∗
      osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
    (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #d)) (Val #b))
  {{ (pe : Loc), RET #pe; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗ osCallPerm (callKey R d) q ∗
      osGuardS t sg pg g ∗ os.peOk pe ∗ os.rmSubOut j b h cl (pe = null ∧ FsNoErrAt (child d b)) }}

/-- `removeAllFrom` of a name holding a file or nothing. -/
theorem os.model.wp_removeAllFrom_subLeaf (pfd : w64) (ph : DirPhS) (d b : GoString) (j : Ino)
    (R : Roots) (qd : Qp) (h : NamesH) (cl : List Claim) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hb : NameOk b) (hnd : ∀ J, h.cur !! b ≠ some (.dir J)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osDirFdS pfd j ph ∗ osNames j (.only [b]) (DFrac.own 1) h ∗ osClaimsW cl ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #d)) (Val #b))
    {{ (pe : Loc), RET #pe; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ os.peOk pe ∗
        os.rmSubOut j b h cl (pe = null ∧ FsNoErrAt (child d b)) }} := by
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hpfd, Hn, Hcl, Hperm, Hg, #Hlsg⟩ HΦ
  wp_apply os.model.wp_removeAllFrom_leaf pfd ph d b R j (DFrac.own qd) (DFrac.own 1) h q hb hnd
    (.inl rfl) $$ [Hp Hpfd Hn Hperm] as %pe ⟨Hp, Hpfd, Hperm, Hpe, %h', Hn, %hlo⟩
  · iframe; iframe #
  iapply HΦ
  iframe
  unfold os.rmSubOut
  iexists h', cl
  iframe
  ipureintro; exact ⟨hlo.1.1, ClsSub.refl cl, fun hg => hlo.2 hg.2⟩

set_option hygiene false in
/-- `removeAllFrom`'s end after its passes: the `unlinkat(AT_REMOVEDIR)` loop, then the error (`pe`,
the passes'). -/
local macro "rm_tailS" pe:term:max : tactic => `(tactic| (
  wp_apply os.model.wp_rmdiratLoop_dirStW pfd ph d b j J R qd h hJ0 q g t sg pg (hkg.trans (hkd b).symm)
    hb hJ hqg $$ [Hp Hpfd Hst Hperm Hg] as %e4 ⟨Hp, Hpfd, Hst, Hperm, Hg⟩
  · iframe; iframe #
  by_cases he40 : e4 = W64 0
  · rw [decide_eq_true he40]
    try wp_auto
    iapply HΦ' $$ %null %(FsNoErrAt (child d b) → e4 = ENOTEMPTY)
      %(fun _ hne hP => by
        have := hP hne; rw [he40] at this; unfold ENOTEMPTY at this; exact absurd this (by decide))
    iframe
    iapply os.peOk_null
  rw [decide_eq_false he40]
  try wp_auto
  by_cases he42 : e4 = W64 2
  · rw [decide_eq_true he42]
    try wp_auto
    iapply HΦ' $$ %null %(FsNoErrAt (child d b) → e4 = ENOTEMPTY)
      %(fun _ hne hP => by
        have := hP hne; rw [he42] at this; unfold ENOTEMPTY at this; exact absurd this (by decide))
    iframe
    iapply os.peOk_null
  rw [decide_eq_false he42]
  try wp_auto
  ihave Hst := os.rmAllOutP_true _ _ _ _ _ _ $$ Hst
  by_cases hpn : $pe = null
  · simp only [decide_eq_true hpn, Bool.not_true]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.model.wp_pathErrorPtr_errnoNV _ _ e4 he40 $$ Hsys as %pe' %hpn' Hpe'
    iapply HΦ' $$ %pe' %True %(fun h0 => absurd h0 hpn')
    iframe
  · simp only [decide_eq_false hpn, Bool.not_false]
    try wp_auto
    iapply HΦ' $$ %($pe) %True %(fun h0 => absurd h0 hpn)
    iframe))

set_option hygiene false in
/-- The spine to `d/b` given back, and the state rebuilt from `b`'s claim and `J`'s (`HJ`). -/
local macro "rm_restoreS" hs:term : tactic => `(tactic| (
  icases Hback $$ Hpc with ⟨Hp1, Hb⟩
  ihave Hp := (os.osPathS_halves R d qd j).1 $$ [Hp1 Hp2]
  · iframe
  ihave Hst : rmAllOut j b J h hJ0 $$ [Hb HJ]
  · iapply os.rmPresent_out; unfold os.rmPresent; iexists _; iframe; ipureintro; exact $hs))

set_option hygiene false in
/-- The end of a pass's chunks, the last one not at the directory's end (`end` false): `fd` closed,
the state rebuilt, then another pass (the model's `if end { break }`, Go's `respSize < reqSize`). -/
local macro "rm_chunkEndMore" : tactic => `(tactic| (
  wp_for_post
  wp_stub os.fsDirClose.impl
  wp_apply wp_osDirCloseS fd J phx CoPset.subseteq_top $$ Hos Hfd as %ec
  rm_restoreS hsubk
  try wp_auto
  wp_for_post
  inext
  iapply IH $$ %r0 Hrerr Hrr Hp Hpfd Hst Hpool Hperm Hg HΦ' [$] [$] [$] [$] [$]))

set_option hygiene false in
/-- The end of a pass's chunks, the last one at the directory's end (`end` true): `fd` closed, the
state rebuilt, then the `unlinkat(AT_REMOVEDIR)`. -/
local macro "rm_chunkEndLast" : tactic => `(tactic| (
  wp_for_post
  wp_stub os.fsDirClose.impl
  wp_apply wp_osDirCloseS fd J phx CoPset.subseteq_top $$ Hos Hfd as %ec
  rm_restoreS hsubk
  try wp_auto
  wp_for_post
  rm_tailS r0))

set_option maxHeartbeats 4000000 in
/-- **`removeAllFrom(pfd, d, b)` of the directory `J`** (the state `rmAllOut`, the pool `l1 ++ l2` of
the claims under it), each name it reads removed by `ih`. -/
theorem os.model.wp_removeAllFrom_subDir (n : Nat) (ih : os.rmSubSpec (GF := GF) n)
    (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino) (R : Roots) (qd : Qp) (h hJ0 : NamesH)
    (l1 l2 : List Claim) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hlen : (l1 ++ (J, NameSet.except [], hJ0) :: l2).length ≤ n + 1) (hb : NameOk b)
    (hJ : h.cur !! b = some (.dir J))
    (hcov : SubCover (l1 ++ (J, NameSet.except [], hJ0) :: l2) (some (.dir J)))
    (hrk : ClRanked (l1 ++ (J, NameSet.except [], hJ0) :: l2)) (hqg : q + g = 1)
    (hkg : callKey R pg = callKey R d) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osDirFdS pfd j ph ∗ rmAllOut j b J h hJ0 ∗ os.rmPool l1 l2 ∗ osCallPerm (callKey R d) q ∗
        osGuardS t sg pg g ∗ osLogLb sg }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #d)) (Val #b))
    {{ (pe : Loc), RET #pe; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ os.peOk pe ∗
        os.rmSubOutP j b J h hJ0 l1 l2 (pe = null ∧ FsNoErrAt (child d b)) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hpfd, Hst, Hpool, Hperm, Hg, #Hlsg⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  ihave HΦ' : (∀ (pe : Loc) (P : Prop), ⌜pe = null → FsNoErrAt (child d b) → ¬ P⌝ -∗
      osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗ os.rmAllOutP j b J h hJ0 P ∗ os.rmPool l1 l2 ∗
      osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ os.peOk pe -∗ Φ #pe) $$ [HΦ]
  · iintro %pe %P %hP ⟨Hp, Hpfd, Hst, Hpool, Hperm, Hg, Hpe⟩
    iapply HΦ
    iframe
    unfold os.rmSubOutP
    iexists P
    iframe
    ipureintro; exact fun hg => hP hg.1 hg.2
  icases osPathS_callKey R d _ j $$ Hp with ⟨Hp, %hkd⟩
  try wp_auto
  try rw [show d ++ [47#8] ++ b = child d b by simp [child, slashB]]
  wp_apply os.model.wp_unlinkatLoop_dirStW pfd ph d b j J R (DFrac.own qd) h hJ0 q hb hJ
    $$ [Hp Hpfd Hst Hperm] as %e ⟨%he0, Hp, Hpfd, Hst, Hperm⟩
  · iframe; iframe #
  rw [decide_eq_false (show e ≠ W64 0 from he0)]
  try wp_auto
  by_cases he2 : e = W64 2
  · rw [decide_eq_true he2]
    try wp_auto
    iapply HΦ' $$ %null %(FsNoErrAt (child d b) → e = EISDIR)
      %(fun _ hne hP => by have := hP hne; rw [he2] at this; unfold EISDIR at this; exact absurd this (by decide))
    iframe
    iapply os.peOk_null
  rw [decide_eq_false he2]
  try wp_auto
  by_cases hcls : ¬ (e = W64 21 ∨ e = W64 1 ∨ e = W64 13)
  · simp only [not_or] at hcls
    obtain ⟨h21, h1, h13⟩ := hcls
    simp only [decide_eq_false h21, Bool.not_false]
    try wp_auto
    simp only [decide_eq_false h1, Bool.not_false]
    try wp_auto
    simp only [decide_eq_false h13, Bool.not_false]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.model.wp_pathErrorPtr_errnoNV _ _ e he0 $$ Hsys as %pe %hpn Hpe
    ihave Hst := os.rmAllOutP_true _ _ _ _ _ _ $$ Hst
    iapply HΦ' $$ %pe %True %(fun h0 => absurd h0 hpn)
    iframe
  rw [Classical.not_not] at hcls
  ihave Hst := os.rmAllOutP_out _ _ _ _ _ _ $$ Hst
  clear he2
  rcases hcls with rfl | rfl | rfl <;> wp_auto
  all_goals
    obtain ⟨r0, hr0⟩ : ∃ r : Loc, r = null := ⟨_, rfl⟩
    ihave Hrerr : (rerr_ptr ↦ r0 : IProp GF) $$ [rerr]
    · rw [hr0]; iexact rerr
    ihave Hrr : os.peOk r0 $$ []
    · rw [hr0]; iapply os.peOk_null
    clear hr0
    -- the passes
    wp_for_bind
    iloeb as IH generalizing %r0 Hrerr Hrr Hp Hpfd Hst Hpool Hperm Hg HΦ'
    wp_for_step
    for_cond
    wp_apply os.model.wp_openatLoop_dirStW pfd ph d b j J R (DFrac.own qd) h hJ0 hb hJ
      $$ [Hp Hpfd Hst] as %fd %eo ⟨Hp, Hpfd, Ho⟩
    · iframe; iframe #
    icases Ho with (⟨%heo, Hst⟩ | ⟨%heo, Hfd, Hpr⟩)
    · simp only [decide_eq_false (show eo ≠ W64 0 from heo), Bool.not_false]
      try wp_auto
      by_cases heo2 : eo = W64 2
      · rw [decide_eq_true heo2]
        try wp_auto
        wp_for_post
        iapply HΦ' $$ %null %(¬ FsNoErrAt (child d b)) %(fun _ hne hP => hP hne)
        iframe
        iapply os.peOk_null
      rw [decide_eq_false heo2]
      try wp_auto
      ihave Hst := os.rmAllOutP_out _ _ _ _ _ _ $$ Hst
      by_cases heo20 : eo = W64 20
      · rw [decide_eq_true heo20]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply os.model.wp_pathErrorPtr_errnoNV _ _ _ (by decide) $$ Hsys as %pe %hpn Hpe
        try wp_auto
        ihave Hst := os.rmAllOutP_of _ _ _ _ _ True trivial $$ Hst
        wp_for_post
        iapply HΦ' $$ %pe %True %(fun h0 => absurd h0 hpn)
        iframe
      rw [decide_eq_false heo20]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply os.model.wp_pathErrorPtr_errnoV _ _ _ heo $$ Hsys as %pe Hpe
      try wp_auto
      wp_for_post
      rm_tailS pe
    · simp only [decide_eq_true (show eo = W64 0 from heo), Bool.not_true]
      try wp_auto
      unfold os.rmPresent
      icases Hpr with ⟨%hJ', Hb, HJ, %hsub⟩
      icases (os.osPathS_halves R d qd j).2 $$ Hp with ⟨Hp1, Hp2⟩
      icases os.osPathS_borrow R d b j J qd.half h hb hJ $$ [Hp1 Hb] with ⟨%ε, Hpc, Hback⟩
      · iframe
      -- the chunks read through `fd`
      obtain ⟨fresh, hfresh⟩ : ∃ b : Bool, b = true := ⟨_, rfl⟩
      obtain ⟨rs, hrs⟩ : ∃ rs : List GoString, rs = [] := ⟨_, rfl⟩
      obtain ⟨rr0, -⟩ : ∃ r0 : Nat, r0 = 0 := ⟨_, rfl⟩
      ihave Hfd : osDirFdS fd J (if fresh then .idle else .reading (.only []) rr0 rs) $$ [Hfd]
      · subst hfresh; simp only [↓reduceIte]; iexact Hfd
      ihave Hpu : ⌜(fresh = true → rs = []) ∧ EntsSub hJ'.cur hJ0.cur⌝ $$ []
      · ipureintro; subst hrs; exact ⟨fun _ => rfl, hsub⟩
      clear hfresh hrs hsub
      wp_for_bind
      iloeb as IHc generalizing %fresh %rs %rr0 %r0 %hJ' Hpu Hfd HJ Hpc Hpool Hrerr Hrr Hg HΦ' Hperm Hp2 Hback Hpfd
      wp_for_step
      for_cond
      icases Hpu with %Hpu
      obtain ⟨hfr, hsub⟩ := Hpu
      try wp_auto
      wp_apply wp_slice_literal (V := GoString) []
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, Hcap⟩
      simp only [go.arrayLiteralSize, List.foldl]
      generalize hsl0 : slice.mk _ _ _ = sl0
      obtain ⟨cs, hcs⟩ : ∃ cs : List GoString, cs = [] := ⟨_, rfl⟩
      ihave Hsl : sl0 ↦* cs $$ [Hsl]
      · subst hcs; iexact Hsl
      ihave Hpr : ⌜(fresh = true → rs = []) ∧ (∀ x ∈ cs, NameOk x)⌝ $$ []
      · ipureintro; subst hcs; exact ⟨hfr, by simp⟩
      clear hcs hsl0 hfr
      try wp_auto
      -- one chunk's read
      wp_for_bind
      iloeb as IHr generalizing %fresh %rs %rr0 %cs %sl0 Hpr Hfd Hsl Hcap
      wp_for_step
      for_cond
      icases Hpr with %Hpr
      obtain ⟨hfr, hin⟩ := Hpr
      try wp_auto
      by_cases hfull : sl0.len = W64 1024
      -- the chunk is full: it ends here (Go: `Readdirnames(1024)`)
      try rw [decide_eq_true hfull]
      try wp_auto
      wp_for_post_core
      iclear IHr
      ihave Hrd : (∃ (rv : w64) (en : Bool) (phx : DirPhS), re_ptr ↦ rv ∗ end_ptr ↦ en ∗
          osDirFdS fd J phx ∗ ⌜(rv ≠ 0 → rv ≠ W64 2) ∧ (rv = 0 → en = false → ∃ fresh' rr0' rs',
            phx = (if fresh' then .idle else .reading (.only []) rr0' rs') ∧ (fresh' = true → rs' = []))⌝ :
          IProp GF) $$ [re «end» Hfd]
      · iexists _, _, _; iframe; ipureintro
        exact ⟨fun h0 => absurd rfl h0, fun _ _ => ⟨fresh, rr0, rs, rfl, hfr⟩⟩
      rotate_left
      -- one more name, the end, or an error
      try rw [decide_eq_false hfull]
      try wp_auto
      wp_stub os.fsDirReadNext.impl
      ihave Hn0 : osNames J (.only []) (DFrac.own 1) NamesH.empty $$ []
      · iapply os.osNames_empty
      wp_apply wp_osDirReadNextGenS' R fd J (.only []) rr0 rs fresh (DFrac.own 1) NamesH.empty
        (osPathS R (child d b) (DFrac.own ε) J) (fun st => st.lookup (child d b) = some (.dir J)) False
        (fun st Γn hR hcoh => by
          iintro HA Hpc
          icases osPathS_lookup hR hcoh (child d b) _ J $$ HA Hpc with %h1
          ipureintro; exact h1)
        (fun st _ hl hn => hn (reach_of_lookup hl)) hfr (fun _ => Nat.zero_le _)
        CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hfd Hn0 Hpc
        as %v Hn0 Hpc ⟨%rr0', %hr1, %hr2, Hv⟩
      iclear Hn0
      icases Hv with (⟨%c, %hv, Hfd⟩ | ⟨%hv, Hfd⟩ | ⟨%e, %hv, Hfd⟩)
      · -- a name, appended to the chunk
        obtain ⟨rfl, hc, -⟩ := hv
        try wp_auto
        wp_apply wp_slice_literal (V := GoString) [c]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
        try wp_auto
        wp_for_post
        inext
        iapply IHr $$ %false %(c :: rs) %rr0' %(cs ++ [c]) %sl' [] [Hfd] Hsl Hcap [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
        · ipureintro
          refine ⟨fun h => absurd h Bool.false_ne_true, fun x hx => ?_⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact hin x hx
          · rw [List.mem_singleton.1 hx]; exact hc
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hfd
      -- the directory's end
      obtain ⟨rfl, -⟩ := hv
      try wp_auto
      wp_for_post_core
      iclear IHr
      ihave Hrd : (∃ (rv : w64) (en : Bool) (phx : DirPhS), re_ptr ↦ rv ∗ end_ptr ↦ en ∗
          osDirFdS fd J phx ∗ ⌜(rv ≠ 0 → rv ≠ W64 2) ∧ (rv = 0 → en = false → ∃ fresh' rr0' rs',
            phx = (if fresh' then .idle else .reading (.only []) rr0' rs') ∧ (fresh' = true → rs' = []))⌝ :
          IProp GF) $$ [re «end» Hfd]
      · iexists _, _, _; iframe; ipureintro
        exact ⟨fun h0 => absurd rfl h0, fun _ h => by cases h⟩
      rotate_left
      -- an error
      obtain ⟨he, rfl, hgo, -⟩ := hv
      try wp_auto
      by_cases he4 : e = W64 4
      · rw [decide_eq_true he4]
        try wp_auto
        wp_for_post
        inext
        iapply IHr $$ %false %rs %rr0' %cs %sl0 [] [Hfd] Hsl Hcap [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
        · ipureintro; exact ⟨fun h => absurd h Bool.false_ne_true, hin⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hfd
      rw [decide_eq_false he4]
      try wp_auto
      try simp only [decide_eq_false (show e ≠ W64 0 from he), Bool.not_false]
      try wp_auto
      wp_for_post_core
      iclear IHr
      ihave Hrd : (∃ (rv : w64) (en : Bool) (phx : DirPhS), re_ptr ↦ rv ∗ end_ptr ↦ en ∗
          osDirFdS fd J phx ∗ ⌜(rv ≠ 0 → rv ≠ W64 2) ∧ (rv = 0 → en = false → ∃ fresh' rr0' rs',
            phx = (if fresh' then .idle else .reading (.only []) rr0' rs') ∧ (fresh' = true → rs' = []))⌝ :
          IProp GF) $$ [re «end» Hfd]
      · iexists _, _, _; iframe; ipureintro
        exact ⟨fun _ h2 => hgo (by rw [h2]; rfl), fun h0 => absurd h0 he⟩
      all_goals
        icases Hrd with ⟨%rv, %en, %phx, Hre, Hend, Hfd, %hx⟩
        try wp_auto
        by_cases hrv : rv = W64 0
        rotate_left
        · -- a read error: the fd closed, an error returned
          simp only [decide_eq_false hrv, Bool.not_false]
          try wp_auto
          wp_stub os.fsDirClose.impl
          wp_apply wp_osDirCloseS fd J phx CoPset.subseteq_top $$ Hos Hfd as %ec
          rm_restoreS hsub
          try wp_auto
          rw [decide_eq_false (hx.1 hrv)]
          try wp_auto
          wp_apply os.modelErrno.wp_proof
          try wp_auto
          wp_apply modelPathError_osErr osErrAll _ _ rv hrv $$ Hsys as %pe0 #Hok
          try wp_auto
          wp_apply os.model.wp_pathErrorPtrN _ _ _ $$ Hok as %pe ⟨%hpn, Hpe⟩
          try wp_auto
          ihave Hst := os.rmAllOutP_of _ _ _ _ _ True trivial $$ Hst
          wp_for_post
          wp_for_post
          iapply HΦ' $$ %pe %True %(fun h0 => absurd h0 hpn)
          iframe
        simp only [decide_eq_true hrv, Bool.not_true]
        try wp_auto
        -- the chunk's names removed
        icases ownSlice_len sl0 _ _ $$ Hsl with %Hlen
        obtain ⟨k0, hk0⟩ : ∃ k : Nat, k = 0 := ⟨_, rfl⟩
        ihave Hkp : (k_ptr ↦ W64 ((k0 : Nat) : Int) : IProp GF) $$ [k]
        · subst hk0; iexact k
        ihave Hpe : ⌜k0 ≤ cs.length ∧ EntsSub hJ'.cur hJ0.cur⌝ $$ []
        · ipureintro; exact ⟨by omega, hsub⟩
        clear hk0 hsub
        wp_for_bind
        iloeb as IHe generalizing %k0 %r0 %hJ' Hpe Hkp Hrerr Hrr HJ Hpool Hsl Hcap Hg HΦ' Hperm Hp2 Hpc Hback Hfd
        wp_for_step
        for_cond
        icases Hpe with %hpe
        obtain ⟨hk, hsubk⟩ := hpe
        have h1 := Hlen.1
        have h2 := Hlen.2
        by_cases hkn : k0 = cs.length
        · rw [decide_eq_false (show ¬ sint.Z (W64 ((k0 : Nat) : Int)) < sint.Z sl0.len by
            rw [hkn, h1]; word)]
          for_cond
          cases en
          · -- `end` false: another chunk, or not
            try wp_auto
            wp_apply internal.gomodel.wp_Choose as %y -
            cases y
            · try wp_auto
              rm_chunkEndMore
            · try wp_auto
              obtain ⟨fresh', rr0', rs', hphx, hfr'⟩ := hx.2 hrv rfl
              subst hphx
              wp_for_post
              inext
              iapply IHc $$ %fresh' %rs' %rr0' %r0 %hJ' [] Hfd HJ Hpc Hpool Hrerr Hrr Hg HΦ' Hperm Hp2 Hback Hpfd [$] [$] [$] [$] [$] [$] [$]
              · ipureintro; exact ⟨hfr', hsubk⟩
          · try wp_auto
            rm_chunkEndLast
        · rw [decide_eq_true (show sint.Z (W64 ((k0 : Nat) : Int)) < sint.Z sl0.len by
            have : k0 < cs.length := by omega
            rw [h1] at this; word)]
          for_cond
          have hkl : k0 < cs.length := by omega
          try rw [ite_eq_left (show 0 ≤ sint.Z (W64 ((k0 : Nat) : Int)) ∧
              sint.Z (W64 ((k0 : Nat) : Int)) < sint.Z sl0.len by
            constructor <;> word)]
          obtain ⟨c, hcget⟩ : ∃ c, cs[k0]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
          wp_apply wp_load_slice_index sl0 (sint.Z (W64 ((k0 : Nat) : Int))) cs (DFrac.own 1) c
            (by word) $$ [Hsl] as Hsl
          · iframe; ipureintro
            rw [show (sint.Z (W64 ((k0 : Nat) : Int))).toNat = k0 by word]; exact hcget
          have hcN : NameOk c := hin c (List.mem_of_getElem? hcget)
          imod os.osNames_split1 R J c hJ' $$ Hsi HJ with ⟨Hc, Hr⟩
          iunfold os.rmPool at Hpool
          icases Hpool with ⟨%pool, Hpw, %hpool⟩
          have hlp : pool.length ≤ n := by
            rw [hpool.length]; simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          have hcovc : SubCover pool ((hJ'.restrict J (.only [c])).cur !! c) := by
            rw [os.restrict_only_cur]
            rcases hcc : hJ'.cur !! c with _ | ⟨i | K⟩
            · exact SubCover.not_dir (fun _ h => by cases h)
            · exact SubCover.not_dir (fun _ h => by cases h)
            · exact subCover_pool hcov hrk hpool (hsubk c _ hcc)
          wp_apply ih fd phx (child d b) c J R ε (hJ'.restrict J (.only [c])) pool q g t sg pg hlp hcN
            hcovc (ClRanked.pool hrk hpool) hqg (hkg.trans (hkd b).symm) $$ [Hpc Hfd Hc Hpw Hperm Hg]
            as %pe ⟨Hpc, Hfd, Hperm, Hg, Hpe, Hout⟩
          · rw [hkd b]; iframe; iframe #
          rw [hkd b]
          iunfold os.rmSubOut at Hout
          icases Hout with ⟨%hc', %pool', Hc, Hpw, %hout⟩
          ihave Hpool : os.rmPool l1 l2 $$ [Hpw]
          · unfold os.rmPool; iexists pool'; iframe; ipureintro; exact hout.2.1.trans hpool
          imod os.osNames_merge1 R J c hc' (hJ'.restrict J (.except [c])) $$ Hsi Hc Hr
            with ⟨%h'', HJ, %hm⟩
          have hsub'' : EntsSub h''.cur hJ0.cur := os.entsSub_merge1' hsubk hout.1 hm
          try wp_auto
          wp_apply os.model.wp_prefixPath pe b $$ Hpe as Hpe
          try wp_auto
          by_cases hrn : r0 = null
          · rw [decide_eq_true hrn]
            try wp_auto
            wp_for_post
            rw [show W64 ((k0 : Nat) : Int) + W64 1 = W64 ((k0 + 1 : Nat) : Int) by word]
            inext
            iapply IHe $$ %(k0 + 1) %pe %h'' [] Hkp Hrerr Hpe HJ Hpool Hsl Hcap Hg HΦ' Hperm Hp2 Hpc Hback Hfd [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
            · ipureintro; exact ⟨by omega, hsub''⟩
          · rw [decide_eq_false hrn]
            try wp_auto
            wp_for_post
            rw [show W64 ((k0 : Nat) : Int) + W64 1 = W64 ((k0 + 1 : Nat) : Int) by word]
            inext
            iapply IHe $$ %(k0 + 1) %r0 %h'' [] Hkp Hrerr Hrr HJ Hpool Hsl Hcap Hg HΦ' Hperm Hp2 Hpc Hback Hfd [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
            · ipureintro; exact ⟨by omega, hsub''⟩


theorem os.model.wp_removeAllFrom_sub (n : Nat) : os.rmSubSpec (GF := GF) n := by
  induction n with
  | zero =>
    intro pfd ph d b j R qd h cl q g t sg pg hlen hb hcov hrk hqg hkg
    refine os.model.wp_removeAllFrom_subLeaf pfd ph d b j R qd h cl q g t sg pg hb (fun J hJ => ?_)
    obtain ⟨hJ0, hm⟩ := hcov J hJ J (.refl J)
    have := List.length_pos_of_mem hm
    omega
  | succ n ih =>
    intro pfd ph d b j R qd h cl q g t sg pg hlen hb hcov hrk hqg hkg
    rcases hJ : h.cur !! b with _ | ⟨i | J⟩
    · exact os.model.wp_removeAllFrom_subLeaf pfd ph d b j R qd h cl q g t sg pg hb
        (fun J h' => by rw [hJ] at h'; cases h')
    · exact os.model.wp_removeAllFrom_subLeaf pfd ph d b j R qd h cl q g t sg pg hb
        (fun J h' => by rw [hJ] at h'; cases h')
    · rw [hJ] at hcov
      obtain ⟨hJ0, hm⟩ := hcov J rfl J (.refl J)
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
      iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hpfd, Hn, Hcl, Hperm, Hg, #Hlsg⟩ HΦ
      icases os.osClaimsW_take l1 l2 _ $$ Hcl with ⟨Hpw, HJ⟩
      ihave Hst : rmAllOut j b J h hJ0 $$ [Hn HJ]
      · iapply os.rmPresent_out; unfold os.rmPresent; iexists hJ0; iframe; ipureintro
        exact EntsSub.refl _
      ihave Hpool : os.rmPool l1 l2 $$ [Hpw]
      · unfold os.rmPool; iexists l1 ++ l2; iframe; ipureintro; exact ClsSub.refl _
      wp_apply os.model.wp_removeAllFrom_subDir n ih pfd ph d b j J R qd h hJ0 l1 l2 q g t sg pg hlen
        hb hJ hcov hrk hqg hkg $$ [Hp Hpfd Hst Hpool Hperm Hg] as %pe ⟨Hp, Hpfd, Hperm, Hg, Hpe, Hres⟩
      · iframe; iframe #
      iapply HΦ
      iframe
      iapply os.rmSubOutP_out $$ Hres

end proof

end EtcdGrove
end Perennial

end
