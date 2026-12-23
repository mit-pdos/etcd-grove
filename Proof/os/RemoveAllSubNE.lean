/- Lean-first (no Rocq counterpart).

The proof of `os.RemoveAll.specSubSNE` (`Spec/os/RemoveAllNE.lean`): `os.RemoveAll(d/b)` with no
error (`FsNoErr`) and fitting paths (`PathFits d`, `PathFits (child d b)`), returning `nil` with
`b` gone and the subtree's claims holding some of what they held (#92, option 2a′).

Each pass of `modelRemoveAllFrom` on a directory `J` tracks the names `rs` already read on its fd:
`osNames J (.except rs)` stays untouched since the read began (`hRem.next ≤ rr0`), so each
`DirReadNext` shrinks the read's name set (`wp_osDirReadNextShrinkS`, `osNames_restrict_next`) and
moves the read name into `osNames J (.only rs)` with `PathFits` (invariant I-F, `FsTreeWf.fits`).
Even if a full chunk continues on the same fd and re-reads an already-removed name (whose recursive
call may fail on `unlinkat` of an absent name), every still-present name stays in `.except rs`
until read and removed, so at EOF `hRem.cur = ∅` and after the chunk's removals `hSeen.cur = ∅`;
merging yields `J` empty, `modelRmdiratLoop` returns 0, and `if e4 == 0 || e4 == 2 { return nil }`
succeeds regardless of any stale child error in `rerr`. Untrusted.
-/
module

public import Proof.AbstractBullets
public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.RemoveAllRec
public import Proof.os.RemoveAllAbsentNE
public import Spec.os.RemoveAllNE

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -4% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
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

/-! ## Helper lemmas on `NameSet` and `NamesH` -/

theorem os.entsSub_noneNE {a b : Ents} {x : GoString} (h : EntsSub a b) (hb : b !! x = none) :
    a !! x = none := by
  rcases ha : a !! x with _ | n
  · rfl
  · rw [h x n ha] at hb; cases hb

theorem os.ent_empty_iff {e : Ents} : e = ∅ ↔ ∀ x, e !! x = none :=
  (GMap.lookup_empty_iff e).symm

theorem os.restrictN_eq_empty {N : NameSet} {e : Ents} (h : ∀ x, N.Mem x → e !! x = none) :
    restrictN N e = ∅ := by
  apply (GMap.lookup_empty_iff _).1
  intro x
  by_cases hx : N.Mem x
  · rw [restrictN_lookup _ _ _ hx]; exact h x hx
  · exact restrictN_lookup_not _ _ _ hx

/-! ## No-error loop lemmas -/

/-- `unlink` loop on a file `p/c` under `FsNoErrAt (child p c)`: returns 0 with `c` gone. -/
theorem os.model.wp_unlinkLoop_fileNE (p c : GoString) (R : Roots) (J i : Ino) (dq : DFrac)
    (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hfi : hc.cur !! c = some (.file i))
    (hne : FsNoErrAt (child p c)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osNames J (.only [c]) (DFrac.own 1) hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelUnlinkLoop)) (Val #(child p c)))
    {{ RET #(0 : w64); osPathS R p dq J ∗ osCallPerm (callKey R p) qc ∗
        ∃ hc', osNames J (.only [c]) (DFrac.own 1) hc' ∗
          ⌜EntsSub hc'.cur hc.cur ∧ hc'.cur !! c = none⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osNames_next R J _ _ hc CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlink.impl
  wp_apply +noauto wp_osCallBeginS R _ qc hc.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osUnlinkSW R p c J i dq hc t s0 qc hcN hfi hs CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %hw Hperm Hp Hres
  obtain rfl := hw hne
  unfold osNamesAfter
  icases Hres with (⟨%he, -⟩ | ⟨%x, -, Hn⟩)
  · exact absurd rfl he
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp Hperm
  iexists _
  iframe Hn
  ipureintro
  refine ⟨EntsSub.restrictN_delete (EntsSub.refl _), ?_⟩
  simp [NamesH.log, restrictN_lookup _ _ _ (show (NameSet.only [c]).Mem c by simp [NameSet.Mem])]

/-- `open` loop (read-only) on a directory `p` under `FsNoErrAt p`: returns `(fd, 0)` with a fresh
shared directory fd. -/
theorem os.model.wp_openLoop_spineNE (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp)
    (hne : FsNoErrAt p) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelOpenLoop)) (Val #p))
    {{ (fd : w64), RET (PairV #fd #(0 : w64)); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
        osDirFdS fd j .idle }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HΦ
  wp_for_step
  try wp_auto
  wp_open_stub
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osOpenDirSW R p j dq t s0 qc CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hk as %fd %e %- %hw Hperm Hp Hfd
  try wp_auto
  rcases hw hne with rfl | rfl
  · ihave Hfd := Hfd $$ %rfl
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
  · iclear Hfd
    try rw [decide_eq_true (show EINTR = W64 4 by decide)]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp HΦ [$] [$] [$]

/-- `unlinkat` loop on a file `c` under `AtNoErr c`: returns 0 with `c` gone. -/
theorem os.model.wp_unlinkatLoop_fileNE (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots)
    (J i : Ino) (dq : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c)
    (hfi : hc.cur !! c = some (.file i)) (hat : AtNoErr c) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗
        osNames J (.only [c]) (DFrac.own 1) hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #c)) (Val #(child p c)))
    {{ RET #(0 : w64); osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osCallPerm (callKey R p) qc ∗
        ∃ hc', osNames J (.only [c]) (DFrac.own 1) hc' ∗
          ⌜EntsSub hc'.cur hc.cur ∧ hc'.cur !! c = none⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
  imod osNames_next R J _ _ hc CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlinkat.impl
  wp_apply +noauto wp_osCallBeginS R _ qc hc.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  ihave Hk : osCallSG (GF := GF) t s0 (child p c) qc none $$ [Hk]
  · unfold osCallSG; iexact Hk
  wp_apply +noauto wp_osUnlinkatS R p c J i dq pfd ph hc t s0 qc none hcN hfi (.inl hs)
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hfd Hn Hk as %e %hw Hperm Hp Hfd Hres
  obtain rfl := hw hat
  iunfold osCallPermG at Hperm
  icases osCallPerm_unchild R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  unfold osNamesAfter
  icases Hres with (⟨%he, -⟩ | ⟨%x, -, Hn⟩)
  · exact absurd rfl he
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp Hfd Hperm
  iexists _
  iframe Hn
  ipureintro
  refine ⟨EntsSub.restrictN_delete (EntsSub.refl _), ?_⟩
  simp [NamesH.log, restrictN_lookup _ _ _ (show (NameSet.only [c]).Mem c by simp [NameSet.Mem])]

/-- `unlinkat` loop on a directory `b` under `AtNoErr b`: returns `EISDIR`. -/
theorem os.model.wp_unlinkatLoop_dirNE (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino)
    (R : Roots) (dq : DFrac) (h : NamesH) (qc : Qp) (hb : NameOk b)
    (hJ : h.cur !! b = some (.dir J)) (hat : AtNoErr b) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osDirFdS pfd j ph ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osCallPerm (callKey R d) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #b)) (Val #(child d b)))
    {{ RET #EISDIR; osPathS R d dq j ∗ osDirFdS pfd j ph ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osCallPerm (callKey R d) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hb, Hperm⟩
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  imod osLogLb_0 with #Hlb
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlinkat.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osUnlinkatS_none R d b j dq pfd ph (.only [b]) (DFrac.own 1) h t s0 qc hb hbN
    (fun i hi => by rw [hJ] at hi; cases hi) CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hfd Hb Hk as %e %- %hw Hperm Hp Hfd Hb
  obtain rfl := hw hat ⟨J, hJ⟩
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe

/-- `unlinkat(AT_REMOVEDIR)` loop on an empty directory `b` (`J`) under `AtNoErr b`: returns 0
with `b` gone. -/
theorem os.model.wp_rmdiratLoop_emptyNE (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino)
    (R : Roots) (qd : Qp) (h hJ : NamesH) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hkg : callKey R pg = callKey R (child d b)) (hb : NameOk b) (hJ' : h.cur !! b = some (.dir J))
    (hemp : hJ.cur = ∅) (hqg : q + g = 1) (hat : AtNoErr b) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
      (App (App (App (Val (@! os.modelRmdiratLoop)) (Val #pfd)) (Val #b)) (Val #(child d b)))
    {{ RET #(0 : w64); osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        osNames J (.except []) (DFrac.own 1) hJ ∗ osCallPerm (callKey R d) q ∗
        osGuardS t sg pg g ∗
        ∃ h', osNames j (.only [b]) (DFrac.own 1) h' ∗
          ⌜EntsSub h'.cur h.cur ∧ h'.cur !! b = none⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hb, HJ, Hperm, Hg, #Hlsg⟩
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdirat.impl
  wp_apply +noauto wp_osCallBeginS R _ q sg CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlsg as %t1 %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  ihave Hk : osCallSG (GF := GF) t1 s0 (child d b) q (some (t, (sg, pg), g)) $$ [Hk Hg]
  · unfold osCallSG; dsimp only; iframe
  have hwh : WholeG R (child d b) q s0 (some (t, (sg, pg), g)) := ⟨congrArg Subtype.val hqg, hs, hkg⟩
  wp_apply +noauto wp_osRmdiratS R d b j J (DFrac.own qd) pfd ph h hJ t1 s0 q
    (some (t, (sg, pg), g)) hwh hb hJ' hemp CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hfd Hb HJ Hk as %e %hw Hperm Hp Hfd HJ Hres
  obtain rfl := hw hat
  isimp only [osCallPermG] at Hperm
  icases Hperm with ⟨Hperm, Hg⟩
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  unfold osNamesAfter
  icases Hres with (⟨%he, -⟩ | ⟨%x, -, Hb⟩)
  · exact absurd rfl he
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp Hfd HJ Hperm Hg
  iexists _
  iframe Hb
  ipureintro
  refine ⟨EntsSub.restrictN_delete (EntsSub.refl _), ?_⟩
  simp [NamesH.log, restrictN_lookup _ _ _ (show (NameSet.only [b]).Mem b by simp [NameSet.Mem])]

/-! ## Recursive no-error `modelRemoveAllFrom` -/

/-- **`removeAllFrom(pfd, d, b)` under `FsNoErr`**, with `PathFits b` whenever `b` is present:
always leaves `b` absent (`rmSubOut … True`), and returns `null` when `b` was present. When `b`
was already absent (e.g. a stale name re-read on the same fd after a full chunk), `pe` may be a
valid error pointer, which the enclosing directory's successful `rmdirat` discards. -/
abbrev os.rmSubSpecNE (n : Nat) : Prop :=
  ∀ (pfd : w64) (ph : DirPhS) (d b : GoString) (j : Ino) (R : Roots) (qd : Qp) (h : NamesH)
    (cl : List Claim) (q g : Qp) (t sg : Nat) (pg : GoString),
  cl.length ≤ n → NameOk b → SubCover cl (h.cur !! b) → ClRanked cl → q + g = 1 →
  callKey R pg = callKey R d → FsNoErr → ((h.cur !! b).isSome → PathFits b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osDirFdS pfd j ph ∗ osNames j (.only [b]) (DFrac.own 1) h ∗ osClaimsW cl ∗
      osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
    (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #d)) (Val #b))
  {{ (pe : Loc), RET #pe; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗ osCallPerm (callKey R d) q ∗
      osGuardS t sg pg g ∗ os.peOk pe ∗ ⌜(h.cur !! b).isSome → pe = null⌝ ∗
      os.rmSubOut j b h cl True }}

/-- `removeAllFrom` of a name holding a file or nothing under `FsNoErr`. -/
theorem os.model.wp_removeAllFrom_subLeafNE (pfd : w64) (ph : DirPhS) (d b : GoString) (j : Ino)
    (R : Roots) (qd : Qp) (h : NamesH) (cl : List Claim) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hb : NameOk b) (hnd : ∀ J, h.cur !! b ≠ some (.dir J)) (hfs : FsNoErr)
    (hfit : (h.cur !! b).isSome → PathFits b) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osDirFdS pfd j ph ∗ osNames j (.only [b]) (DFrac.own 1) h ∗ osClaimsW cl ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #d)) (Val #b))
    {{ (pe : Loc), RET #pe; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ os.peOk pe ∗
        ⌜(h.cur !! b).isSome → pe = null⌝ ∗ os.rmSubOut j b h cl True }} := by
  rcases hcur : h.cur !! b with _ | ⟨i | J⟩
  · iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hpfd, Hn, Hcl, Hperm, Hg, #Hlsg⟩ HΦ
    wp_apply os.model.wp_removeAllFrom_leaf pfd ph d b R j (DFrac.own qd) (DFrac.own 1) h q hb hnd
      (.inl rfl) $$ [Hp Hpfd Hn Hperm] as %pe ⟨Hp, Hpfd, Hperm, Hpe, %h', Hn, %hlo⟩
    · iframe; iframe #
    iapply HΦ
    iframe Hp Hpfd Hperm Hg Hpe
    isplitr
    · ipureintro; intro hs; cases hs
    unfold os.rmSubOut
    iexists h', cl
    iframe
    ipureintro
    exact ⟨hlo.1.1, ClsSub.refl cl, fun _ => os.entsSub_noneNE hlo.1.1 hcur⟩
  · have hat : AtNoErr b := ⟨hfs.on, hfit (by simp [hcur])⟩
    wp_start as ⟨#Hos, #Hsi, Hp, Hpfd, Hn, Hcl, Hperm, Hg, #Hlsg⟩
    try wp_auto
    try rw [show d ++ [47#8] ++ b = child d b by simp [child, slashB]]
    wp_apply os.model.wp_unlinkatLoop_fileNE pfd ph d b R j i (DFrac.own qd) h q hb hcur hat
      $$ [Hp Hpfd Hn Hperm] as ⟨Hp, Hpfd, Hperm, %h', Hn, %hlo⟩
    · iframe; iframe #
    try rw [decide_eq_true (rfl : W64 0 = W64 0)]
    try wp_auto
    iapply HΦ
    iframe Hp Hpfd Hperm Hg
    isplitr
    · iapply os.peOk_null
    isplitr
    · ipureintro; intro _; rfl
    unfold os.rmSubOut
    iexists h', cl
    iframe
    ipureintro
    exact ⟨hlo.1, ClsSub.refl cl, fun _ => hlo.2⟩
  · exact absurd hcur (hnd J)

set_option maxHeartbeats 6000000 in
/-- **`removeAllFrom(pfd, d, b)` of a directory `J` under `FsNoErr` and `PathFits b`**: returns
`null` with `b` gone and `J`'s claim + pool holding some of what they held. -/
theorem os.model.wp_removeAllFrom_subDirNE (n : Nat) (ih : os.rmSubSpecNE (GF := GF) n)
    (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino) (R : Roots) (qd : Qp) (h hJ0 : NamesH)
    (l1 l2 : List Claim) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hlen : (l1 ++ (J, NameSet.except [], hJ0) :: l2).length ≤ n + 1) (hb : NameOk b)
    (hJ : h.cur !! b = some (.dir J))
    (hcov : SubCover (l1 ++ (J, NameSet.except [], hJ0) :: l2) (some (.dir J)))
    (hrk : ClRanked (l1 ++ (J, NameSet.except [], hJ0) :: l2)) (hqg : q + g = 1)
    (hkg : callKey R pg = callKey R d) (hfs : FsNoErr) (hfb : PathFits b) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osDirFdS pfd j ph ∗ osNames j (.only [b]) (DFrac.own 1) h ∗
        osNames J (.except []) (DFrac.own 1) hJ0 ∗ os.rmPool l1 l2 ∗ osCallPerm (callKey R d) q ∗
        osGuardS t sg pg g ∗ osLogLb sg }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #d)) (Val #b))
    {{ RET #null; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗
        os.rmSubOut j b h (l1 ++ (J, NameSet.except [], hJ0) :: l2) True }} := by
  have hatb : AtNoErr b := ⟨hfs.on, hfb⟩
  wp_start as ⟨#Hos, #Hsi, Hp, Hpfd, Hb, HJ, Hpool, Hperm, Hg, #Hlsg⟩
  icases osPathS_callKey R d _ j $$ Hp with ⟨Hp, %hkd⟩
  try wp_auto
  try rw [show d ++ [47#8] ++ b = child d b by simp [child, slashB]]
  wp_apply os.model.wp_unlinkatLoop_dirNE pfd ph d b j J R (DFrac.own qd) h q hb hJ hatb
    $$ [Hp Hpfd Hb Hperm] as ⟨Hp, Hpfd, Hb, Hperm⟩
  · iframe; iframe #
  try wp_auto
  try simp only [show EISDIR = W64 21 by decide]
  try wp_auto
  obtain ⟨r0, hr0⟩ : ∃ r : Loc, r = null := ⟨_, rfl⟩
  ihave Hrerr : (rerr_ptr ↦ r0 : IProp GF) $$ [rerr]
  · rw [hr0]; iexact rerr
  ihave Hrr : os.peOk r0 $$ []
  · rw [hr0]; iapply os.peOk_null
  clear hr0
  obtain ⟨hJ', hhJ'⟩ : ∃ hJ' : NamesH, hJ' = hJ0 := ⟨hJ0, rfl⟩
  ihave HJ : osNames J (.except []) (DFrac.own 1) hJ' $$ [HJ]
  · subst hhJ'; iexact HJ
  ihave Hsub : ⌜EntsSub hJ'.cur hJ0.cur⌝ $$ []
  · ipureintro; subst hhJ'; exact EntsSub.refl _
  clear hhJ'
  -- the passes
  wp_for_bind
  iloeb as IH generalizing %r0 %hJ' Hsub Hrerr Hrr Hp Hpfd Hb HJ Hpool Hperm Hg HΦ
  wp_for_step
  for_cond
  icases Hsub with %hsub
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  wp_apply os.model.wp_openatLoop pfd ph d b R j (DFrac.own qd) (.only [b]) (DFrac.own 1) h hb hbN
    $$ [Hp Hpfd Hb] as %fd %eo ⟨Hp, Hpfd, Hb, %hne, Ho⟩
  · iframe; iframe #
  have heo0 : eo = 0 := hne hatb ⟨J, hJ⟩
  icases Ho with (%heo | ⟨-, %K, %hK, Hfd⟩)
  · exact absurd heo0 heo
  rw [hJ] at hK; cases hK
  simp only [heo0]
  try wp_auto
  icases (os.osPathS_halves R d qd j).2 $$ Hp with ⟨Hp1, Hp2⟩
  icases os.osPathS_borrow R d b j J qd.half h hb hJ $$ [Hp1 Hb] with ⟨%ε, Hpc, Hback⟩
  · iframe
  -- split J's whole claim into `Hrem` (`.except rs`, untouched since `rr0`) and `Hseen` (`.only rs`)
  obtain ⟨fresh, hfresh⟩ : ∃ b : Bool, b = true := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs : List GoString, rs = [] := ⟨_, rfl⟩
  obtain ⟨rr0, -⟩ : ∃ r0 : Nat, r0 = 0 := ⟨_, rfl⟩
  obtain ⟨hRem, hhRem⟩ : ∃ hRem : NamesH, hRem = hJ' := ⟨_, rfl⟩
  obtain ⟨hSeen, hhSeen⟩ : ∃ hSeen : NamesH, hSeen = NamesH.empty := ⟨_, rfl⟩
  ihave Hfd : osDirFdS fd J (if fresh then .idle else .reading (.except rs) rr0 rs) $$ [Hfd]
  · subst hfresh; simp only [↓reduceIte]; iexact Hfd
  ihave Hrem : osNames J (.except rs) (DFrac.own 1) hRem $$ [HJ]
  · subst hrs hhRem; iexact HJ
  ihave Hseen : osNames J (.only rs) (DFrac.own 1) hSeen $$ []
  · subst hrs hhSeen; iapply os.osNames_empty
  ihave Hpu : ⌜(fresh = true → rs = []) ∧ (fresh = false → hRem.next ≤ rr0) ∧
      EntsSub hRem.cur hJ0.cur ∧ hSeen.cur = ∅⌝ $$ []
  · ipureintro; subst hfresh hrs hhRem hhSeen
    exact ⟨fun _ => rfl, (fun h => by cases h), hsub, rfl⟩
  clear hfresh hrs hhRem hhSeen hsub
  -- the chunks read through `fd`
  wp_for_bind
  iloeb as IHc generalizing %fresh %rs %rr0 %r0 %hRem %hSeen Hpu Hfd Hrem Hseen Hpc Hpool Hrerr Hrr Hg HΦ Hperm Hp2 Hback Hpfd
  wp_for_step
  for_cond
  icases Hpu with %Hpu
  obtain ⟨hfr, hnext, hsubRem, hseenEmp⟩ := Hpu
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
  ihave Hpr : ⌜(fresh = true → rs = []) ∧ (fresh = false → hRem.next ≤ rr0) ∧
      EntsSub hRem.cur hJ0.cur ∧ EntsSub hSeen.cur hJ0.cur ∧
      (∀ x ∈ cs, NameOk x ∧ x ∈ rs) ∧
      (∀ x, (hSeen.cur !! x).isSome → x ∈ cs ∧ PathFits x)⌝ $$ []
  · ipureintro; subst hcs
    refine ⟨hfr, hnext, hsubRem, ?_, by simp, ?_⟩
    · intro x n hx; rw [hseenEmp] at hx; simp at hx
    · intro x hx; rw [hseenEmp] at hx; simp at hx
  clear hcs hsl0 hfr hnext hsubRem hseenEmp
  try wp_auto
  -- one chunk's read
  wp_for_bind
  iloeb as IHr generalizing %fresh %rs %rr0 %cs %sl0 %hRem %hSeen Hpr Hfd Hrem Hseen Hsl Hcap
  wp_for_step
  for_cond
  icases Hpr with %Hpr
  obtain ⟨hfr, hnext, hsubRem, hsubSeen, hin, hseenInv⟩ := Hpr
  try wp_auto
  by_cases hfull : sl0.len = W64 1024
  -- the chunk is full: it ends here
  try rw [decide_eq_true hfull]
  try wp_auto
  wp_for_post_core
  iclear IHr
  ihave Hrd : (∃ (en : Bool) (phx : DirPhS), end_ptr ↦ en ∗ osDirFdS fd J phx ∗
      osNames J (.except rs) (DFrac.own 1) hRem ∗ osNames J (.only rs) (DFrac.own 1) hSeen ∗
      ⌜(en = false → phx = (if fresh then .idle else .reading (.except rs) rr0 rs) ∧
          (fresh = true → rs = []) ∧ (fresh = false → hRem.next ≤ rr0)) ∧
       (en = true → hRem.cur = ∅) ∧
       EntsSub hRem.cur hJ0.cur ∧ EntsSub hSeen.cur hJ0.cur ∧
       (∀ x ∈ cs, NameOk x ∧ x ∈ rs) ∧
       (∀ x, (hSeen.cur !! x).isSome → x ∈ cs ∧ PathFits x)⌝ : IProp GF) $$ [«end» Hfd Hrem Hseen]
  · iexists _, _; iframe; ipureintro
    exact ⟨fun _ => ⟨rfl, hfr, hnext⟩, (fun h => by cases h), hsubRem, hsubSeen, hin, hseenInv⟩
  rotate_left
  -- one more name, the end, or an error (error is refuted by FsNoErrIno + J reachable)
  try rw [decide_eq_false hfull]
  try wp_auto
  wp_stub os.fsDirReadNext.impl
  wp_apply wp_osDirReadNextShrinkS R fd J (.except rs) rr0 rs fresh (DFrac.own 1) hRem
    (osPathS R (child d b) (DFrac.own ε) J) (fun st => st.lookup (child d b) = some (.dir J)) False
    (fun st Γn hR hcoh => by
      iintro HA Hpc
      icases osPathS_lookup hR hcoh (child d b) _ J $$ HA Hpc with %h1
      ipureintro; exact h1)
    (fun st _ hl hn => hn (reach_of_lookup hl)) hfr hnext
    (fun c => .except (c :: rs)) (fun c x hx => by
      simp only [NameSet.Mem, List.mem_cons, not_or] at hx ⊢; exact hx.2)
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hfd Hrem Hpc
    as %v Hrem Hpc ⟨%rr0', %hr1, %hr2, Hv⟩
  icases Hv with (⟨%c, %hv, Hfd⟩ | ⟨%hv, Hfd⟩ | ⟨%e, %hv, Hfd⟩)
  · -- a name `c`, moved from `Hrem` into `Hseen` and appended to `cs`
    obtain ⟨rfl, hcOk, hcMem, hcFit⟩ := hv
    have hremNext' : hRem.next ≤ rr0' := by
      cases fresh
      · rw [hr1 rfl]; exact hnext rfl
      · exact hr2 rfl
    -- learn `(hRem.restrict J N').next ≤ hRem.next` and `restrictN (.except rs) hRem.cur = hRem.cur`
    imod osNames_restrict_next R J (.except rs) (DFrac.own 1) hRem CoPset.subseteq_top $$ Hsi Hrem
      with ⟨Hrem, %hresNext⟩
    imod osNames_restrictCur R J (.only rs) (DFrac.own 1) hSeen CoPset.subseteq_top $$ Hsi Hseen
      with ⟨Hseen, %hseenCur⟩
    -- split `[c]` out of `Hrem`
    imod osNames_split R J (.except rs) [c] hRem CoPset.subseteq_top $$ Hsi Hrem with ⟨Hc, Hrem'⟩
    have hdiffSame : ((NameSet.except rs).diff [c]).Same (.except (c :: rs)) := by
      intro x; by_cases hxr : x ∈ rs <;> by_cases hxc : x = c <;>
        simp [NameSet.Mem, NameSet.diff, hxr, hxc]
    imod osNames_rekey R J _ (.except (c :: rs)) _ hdiffSame CoPset.subseteq_top $$ Hsi Hrem' with Hrem'
    have hremNext'' : (hRem.restrict J ((NameSet.except rs).diff [c])).next ≤ rr0' := by
      have h1 := hresNext ((NameSet.except rs).diff [c]) (fun x hx => ((NameSet.except rs).mem_diff [c] x).1 hx |>.1)
      omega
    have hsubRem' : EntsSub (hRem.restrict J ((NameSet.except rs).diff [c])).cur hJ0.cur := by
      intro x n hx; simp only [NamesH.restrict] at hx
      exact hsubRem x n (EntsSub.restrictN _ _ x n hx)
    -- merge `Hc` into `Hseen`
    have hunion : ∀ x, (NameSet.only (c :: rs)).Mem x ↔
        ((NameSet.except rs).inter [c]).Mem x ∨ (NameSet.only rs).Mem x := by
      intro x
      by_cases hxr : x ∈ rs <;> by_cases hxc : x = c <;>
        simp [NameSet.Mem, NameSet.inter, hxr, hxc]
      all_goals exact (Classical.em _).symm
    imod osNames_merge R J ((NameSet.except rs).inter [c]) (.only rs) (.only (c :: rs)) _ hSeen
      hunion CoPset.subseteq_top $$ Hsi Hc Hseen with ⟨%hSeen', Hseen', %hmSeen⟩
    imod osNames_restrictCur R J (.only (c :: rs)) (DFrac.own 1) hSeen' CoPset.subseteq_top $$ Hsi Hseen'
      with ⟨Hseen', %hseenCur'⟩
    have hseenCurEq1 : ∀ x, ((NameSet.except rs).inter [c]).Mem x →
        hSeen'.cur !! x = hRem.cur !! x := by
      intro x hx
      have h1 := congrArg (fun h => h.cur !! x) hmSeen.1
      simp only [NamesH.restrict] at h1
      rw [restrictN_lookup _ _ _ hx, restrictN_lookup _ _ _ hx, restrictN_lookup _ _ _ hx] at h1
      exact h1
    have hseenCurEq2 : ∀ x, (NameSet.only rs).Mem x → hSeen'.cur !! x = hSeen.cur !! x := by
      intro x hx
      have h1 := congrArg (fun h => h.cur !! x) hmSeen.2.1
      simp only [NamesH.restrict] at h1
      rw [restrictN_lookup _ _ _ hx, restrictN_lookup _ _ _ hx] at h1
      exact h1
    have hsubSeen' : EntsSub hSeen'.cur hJ0.cur := by
      intro x n hx
      have hxMem : (NameSet.only (c :: rs)).Mem x := Classical.byContradiction fun hn => by
        rw [← hseenCur', restrictN_lookup_not _ _ _ hn] at hx; cases hx
      rcases (hunion x).1 hxMem with hx1 | hx2
      · rw [hseenCurEq1 x hx1] at hx; exact hsubRem x n hx
      · rw [hseenCurEq2 x hx2] at hx; exact hsubSeen x n hx
    have hseenInv' : ∀ x, (hSeen'.cur !! x).isSome → x ∈ cs ++ [c] ∧ PathFits x := by
      intro x hx
      have hxMem : (NameSet.only (c :: rs)).Mem x := Classical.byContradiction fun hn => by
        rw [← hseenCur', restrictN_lookup_not _ _ _ hn] at hx; cases hx
      rcases (hunion x).1 hxMem with hx1 | hx2
      · have hx1' := ((NameSet.except rs).mem_inter [c] x).1 hx1
        have hxc : x = c := by simpa using hx1'.2
        subst hxc
        exact ⟨by simp, hcFit hx1'.1⟩
      · rw [hseenCurEq2 x hx2] at hx
        obtain ⟨hmem, hfitx⟩ := hseenInv x hx
        exact ⟨List.mem_append_left _ hmem, hfitx⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [c]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    wp_for_post
    inext
    iapply IHr $$ %false %(c :: rs) %rr0' %(cs ++ [c]) %sl'
      %(hRem.restrict J ((NameSet.except rs).diff [c])) %hSeen' [] [Hfd] Hrem' Hseen' Hsl Hcap
      [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
    · ipureintro
      refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => hremNext'', hsubRem', hsubSeen', ?_, hseenInv'⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨h1, h2⟩ := hin x hx; exact ⟨h1, List.mem_cons_of_mem c h2⟩
      · rw [List.mem_singleton.1 hx]; exact ⟨hcOk, List.mem_cons_self ..⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hfd
  -- the directory's end: every name of `.except rs` is absent!
  obtain ⟨rfl, hend⟩ := hv
  imod osNames_restrictCur R J (.except rs) (DFrac.own 1) hRem CoPset.subseteq_top $$ Hsi Hrem
    with ⟨Hrem, %hremCur⟩
  have hremEmp : hRem.cur = ∅ := by
    rw [← hremCur]
    apply os.restrictN_eq_empty
    intro x hx
    cases hxx : hRem.cur !! x with
    | none => rfl
    | some n =>
      have hxr := hend x hx (by simp [hxx])
      exact absurd hxr hx
  try wp_auto
  wp_for_post_core
  iclear IHr
  ihave Hrd : (∃ (en : Bool) (phx : DirPhS), end_ptr ↦ en ∗ osDirFdS fd J phx ∗
      osNames J (.except rs) (DFrac.own 1) hRem ∗ osNames J (.only rs) (DFrac.own 1) hSeen ∗
      ⌜(en = false → phx = (if fresh then .idle else .reading (.except rs) rr0 rs) ∧
          (fresh = true → rs = []) ∧ (fresh = false → hRem.next ≤ rr0)) ∧
       (en = true → hRem.cur = ∅) ∧
       EntsSub hRem.cur hJ0.cur ∧ EntsSub hSeen.cur hJ0.cur ∧
       (∀ x ∈ cs, NameOk x ∧ x ∈ rs) ∧
       (∀ x, (hSeen.cur !! x).isSome → x ∈ cs ∧ PathFits x)⌝ : IProp GF) $$ [«end» Hfd Hrem Hseen]
  · iexists _, _; iframe; ipureintro
    exact ⟨(fun h => by cases h), fun _ => hremEmp, hsubRem, hsubSeen, hin, hseenInv⟩
  rotate_left
  -- an error: impossible under FsNoErrIno while J is reachable
  · obtain ⟨-, -, hgo, hneIno⟩ := hv
    exact (hgo (hneIno hfs.on)).elim
  all_goals
    clear hfr hnext hsubRem hsubSeen hin hseenInv
    icases Hrd with ⟨%en, %phx, Hend, Hfd, Hrem, Hseen, %hx⟩
    obtain ⟨hxFalse, hxTrue, hsubRem, hsubSeen, hin, hseenInv⟩ := hx
    try wp_auto
    try simp only [decide_eq_true (rfl : W64 0 = W64 0), Bool.not_true]
    try wp_auto
    -- the chunk's names removed
    icases ownSlice_len sl0 _ _ $$ Hsl with %Hlen
    obtain ⟨k0, hk0⟩ : ∃ k : Nat, k = 0 := ⟨_, rfl⟩
    ihave Hkp : (k_ptr ↦ W64 ((k0 : Nat) : Int) : IProp GF) $$ [k]
    · subst hk0; iexact k
    ihave Hpe : ⌜k0 ≤ cs.length ∧ EntsSub hSeen.cur hJ0.cur ∧
        (∀ x, (hSeen.cur !! x).isSome → (∃ i, k0 ≤ i ∧ cs[i]? = some x) ∧ PathFits x)⌝ $$ []
    · ipureintro; subst hk0
      refine ⟨Nat.zero_le _, hsubSeen, fun x hx => ?_⟩
      obtain ⟨hmem, hfitx⟩ := hseenInv x hx
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨⟨i, Nat.zero_le _, by rw [List.getElem?_eq_getElem hi, hget]⟩, hfitx⟩
    clear hk0 hsubSeen hseenInv
    wp_for_bind
    iloeb as IHe generalizing %r0 %hSeen %k0 Hpe Hkp Hrerr Hrr Hseen Hpool Hsl Hcap Hg HΦ Hperm Hp2 Hpc Hback Hfd Hrem
    wp_for_step
    for_cond
    icases Hpe with %hpe
    obtain ⟨hk, hsubSeen, hseenInv⟩ := hpe
    have h1 := Hlen.1
    have h2 := Hlen.2
    by_cases hkn : k0 = cs.length
    · rw [decide_eq_false (show ¬ sint.Z (W64 ((k0 : Nat) : Int)) < sint.Z sl0.len by
        rw [hkn, h1]; word)]
      for_cond
      have hseenEmp : hSeen.cur = ∅ := by
        apply (GMap.lookup_empty_iff _).1
        intro x
        cases hxx : hSeen.cur !! x with
        | none => rfl
        | some n =>
          obtain ⟨⟨i, hi, hget⟩, -⟩ := hseenInv x (by simp [hxx])
          have hlt : i < cs.length := Classical.byContradiction fun hge => by
            rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          omega
      cases en
      · -- `end` false: another chunk on `fd`, or close `fd` and another pass
        try wp_auto
        wp_apply internal.gomodel.wp_Choose as %y -
        cases y
        · -- end this pass: merge `Hrem` and `Hseen`, close `fd`, restore, next pass
          try wp_auto
          wp_for_post
          imod osNames_merge R J (.except rs) (.only rs) (.except []) hRem hSeen
            (fun x => by by_cases hxr : x ∈ rs <;> simp [NameSet.Mem, hxr]) CoPset.subseteq_top
            $$ Hsi Hrem Hseen with ⟨%hJ'', HJ, %hmJ⟩
          wp_stub os.fsDirClose.impl
          wp_apply wp_osDirCloseS fd J phx CoPset.subseteq_top $$ Hos Hfd as %ec
          have hsubJ'' : EntsSub hJ''.cur hJ0.cur := by
            intro x n hxn
            by_cases hxr : x ∈ rs
            · have hmx : (NameSet.only rs).Mem x := hxr
              have heq := congrArg (fun h => h.cur !! x) hmJ.2.1
              simp only [NamesH.restrict] at heq
              rw [restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx] at heq
              rw [heq] at hxn; exact hsubSeen x n hxn
            · have hmx : (NameSet.except rs).Mem x := hxr
              have heq := congrArg (fun h => h.cur !! x) hmJ.1
              simp only [NamesH.restrict] at heq
              rw [restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx] at heq
              rw [heq] at hxn; exact hsubRem x n hxn
          icases Hback $$ Hpc with ⟨Hp1, Hb⟩
          ihave Hp := (os.osPathS_halves R d qd j).1 $$ [Hp1 Hp2]
          · iframe
          try wp_auto
          wp_for_post
          inext
          iapply IH $$ %r0 %hJ'' [] Hrerr Hrr Hp Hpfd Hb HJ Hpool Hperm Hg HΦ [$] [$] [$] [$] [$]
          ipureintro; exact hsubJ''
        · -- another chunk on the same `fd`
          try wp_auto
          obtain ⟨hphx, hfr', hnext'⟩ := hxFalse rfl
          subst hphx
          wp_for_post
          inext
          iapply IHc $$ %fresh %rs %rr0 %r0 %hRem %hSeen [] Hfd Hrem Hseen Hpc Hpool Hrerr Hrr Hg HΦ Hperm Hp2 Hback Hpfd [$] [$] [$] [$] [$] [$] [$]
          ipureintro; exact ⟨hfr', hnext', hsubRem, hseenEmp⟩
      · -- `end` true: `hRem.cur = ∅` and `hSeen.cur = ∅`, so `J` is empty; `rmdirat` returns 0!
        have hremEmp : hRem.cur = ∅ := hxTrue rfl
        try wp_auto
        wp_for_post
        imod osNames_merge R J (.except rs) (.only rs) (.except []) hRem hSeen
          (fun x => by by_cases hxr : x ∈ rs <;> simp [NameSet.Mem, hxr]) CoPset.subseteq_top
          $$ Hsi Hrem Hseen with ⟨%hJ'', HJ, %hmJ⟩
        wp_stub os.fsDirClose.impl
        wp_apply wp_osDirCloseS fd J phx CoPset.subseteq_top $$ Hos Hfd as %ec
        have hJEmp : hJ''.cur = ∅ := by
          apply (GMap.lookup_empty_iff _).1
          intro x
          by_cases hxr : x ∈ rs
          · have hmx : (NameSet.only rs).Mem x := hxr
            have heq := congrArg (fun h => h.cur !! x) hmJ.2.1
            simp only [NamesH.restrict] at heq
            rw [restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx] at heq
            rw [heq, hseenEmp]; rfl
          · have hmx : (NameSet.except rs).Mem x := hxr
            have heq := congrArg (fun h => h.cur !! x) hmJ.1
            simp only [NamesH.restrict] at heq
            rw [restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx] at heq
            rw [heq, hremEmp]; rfl
        icases Hback $$ Hpc with ⟨Hp1, Hb⟩
        ihave Hp := (os.osPathS_halves R d qd j).1 $$ [Hp1 Hp2]
        · iframe
        try wp_auto
        wp_for_post
        wp_apply os.model.wp_rmdiratLoop_emptyNE pfd ph d b j J R qd h hJ'' q g t sg pg
          (hkg.trans (hkd b).symm) hb hJ hJEmp hqg hatb $$ [Hp Hpfd Hb HJ Hperm Hg]
          as ⟨Hp, Hpfd, HJ, Hperm, Hg, %h', Hb, %hrm⟩
        · iframe; iframe #
        try rw [decide_eq_true (rfl : W64 0 = W64 0)]
        try wp_auto
        iapply HΦ
        iframe Hp Hpfd Hperm Hg
        iunfold os.rmPool at Hpool
        icases Hpool with ⟨%pool, Hpw, %hpool⟩
        obtain ⟨a1, a2, rfl, h1p, h2p⟩ := hpool.split
        have hsubJ'' : EntsSub hJ''.cur hJ0.cur := by
          intro x n hx; rw [hJEmp] at hx; simp at hx
        have hcl : ClsSub (a1 ++ (J, NameSet.except [], hJ'') :: a2)
            (l1 ++ (J, NameSet.except [], hJ0) :: l2) :=
          h1p.append ⟨rfl, hsubJ'', h2p⟩
        unfold os.rmSubOut
        iexists h', a1 ++ (J, NameSet.except [], hJ'') :: a2
        iframe Hb
        isplitl [Hpw HJ]
        · iapply os.osClaimsW_put a1 a2 (J, NameSet.except [], hJ''); iframe
        ipureintro
        exact ⟨hrm.1, hcl, fun _ => hrm.2⟩
    · -- `k0 < cs.length`: remove `cs[k0]` by `ih`
      rw [decide_eq_true (show sint.Z (W64 ((k0 : Nat) : Int)) < sint.Z sl0.len by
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
      obtain ⟨hcN, hcrs⟩ := hin c (List.mem_of_getElem? hcget)
      -- split `[c]` out of `Hseen : osNames J (.only rs) (DFrac.own 1) hSeen`
      imod osNames_split R J (.only rs) [c] hSeen CoPset.subseteq_top $$ Hsi Hseen with ⟨Hc, Hrest⟩
      have hciSame : ((NameSet.only rs).inter [c]).Same (.only [c]) := by
        intro x; simp only [NameSet.Mem, NameSet.inter, List.mem_filter, List.mem_singleton, decide_eq_true_eq]
        constructor
        · intro hx; exact hx.2
        · intro hx; subst hx; exact ⟨hcrs, rfl⟩
      imod osNames_rekey R J _ (.only [c]) _ hciSame CoPset.subseteq_top $$ Hsi Hc with Hc
      have hcCurEq : (hSeen.restrict J ((NameSet.only rs).inter [c])).cur !! c = hSeen.cur !! c := by
        simp only [NamesH.restrict]
        exact restrictN_lookup _ _ _ ((hciSame c).2 (by simp [NameSet.Mem]))
      have hcFit : ((hSeen.restrict J ((NameSet.only rs).inter [c])).cur !! c).isSome → PathFits c := by
        intro hs; rw [hcCurEq] at hs; exact (hseenInv c hs).2
      iunfold os.rmPool at Hpool
      icases Hpool with ⟨%pool, Hpw, %hpool⟩
      have hlp : pool.length ≤ n := by
        rw [hpool.length]; simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      have hcovc : SubCover pool ((hSeen.restrict J ((NameSet.only rs).inter [c])).cur !! c) := by
        rw [hcCurEq]
        rcases hcc : hSeen.cur !! c with _ | ⟨i | K⟩
        · exact SubCover.not_dir (fun _ h => by cases h)
        · exact SubCover.not_dir (fun _ h => by cases h)
        · exact subCover_pool hcov hrk hpool (hsubSeen c _ hcc)
      wp_apply ih fd phx (child d b) c J R ε (hSeen.restrict J ((NameSet.only rs).inter [c])) pool
        q g t sg pg hlp hcN hcovc (ClRanked.pool hrk hpool) hqg (hkg.trans (hkd b).symm) hfs hcFit
        $$ [Hpc Hfd Hc Hpw Hperm Hg] as %pe ⟨Hpc, Hfd, Hperm, Hg, Hpe, -, Hout⟩
      · rw [hkd b]; iframe; iframe #
      rw [hkd b]
      iunfold os.rmSubOut at Hout
      icases Hout with ⟨%hc', %pool', Hc, Hpw, %hout⟩
      ihave Hpool : os.rmPool l1 l2 $$ [Hpw]
      · unfold os.rmPool; iexists pool'; iframe; ipureintro; exact hout.2.1.trans hpool
      -- merge `Hc` back into `Hrest` to rebuild `Hseen'`
      imod osNames_rekey R J (.only [c]) ((NameSet.only rs).inter [c]) hc'
        (fun x => (hciSame x).symm) CoPset.subseteq_top $$ Hsi Hc with Hc
      have hmSplit : ∀ x, (NameSet.only rs).Mem x ↔
          ((NameSet.only rs).inter [c]).Mem x ∨ ((NameSet.only rs).diff [c]).Mem x := by
        intro x
        by_cases hxc : x = c <;> simp [NameSet.Mem, NameSet.inter, NameSet.diff, hxc]
      imod osNames_merge R J ((NameSet.only rs).inter [c]) ((NameSet.only rs).diff [c]) (.only rs)
        hc' (hSeen.restrict J ((NameSet.only rs).diff [c])) hmSplit CoPset.subseteq_top $$ Hsi Hc Hrest
        with ⟨%hSeen', Hseen', %hmSeen'⟩
      imod osNames_restrictCur R J (.only rs) (DFrac.own 1) hSeen' CoPset.subseteq_top $$ Hsi Hseen'
        with ⟨Hseen', %hseenCur'⟩
      have hseen'c : hSeen'.cur !! c = none := by
        have hmx : ((NameSet.only rs).inter [c]).Mem c := (hciSame c).2 (by simp [NameSet.Mem])
        have heq := congrArg (fun h => h.cur !! c) hmSeen'.1
        simp only [NamesH.restrict] at heq
        rw [restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx] at heq
        rw [heq]; exact hout.2.2 trivial
      have hseen'ne : ∀ x, x ≠ c → hSeen'.cur !! x = hSeen.cur !! x := by
        intro x hxc
        by_cases hxr : x ∈ rs
        · have hmx : ((NameSet.only rs).diff [c]).Mem x := by
            simp [NameSet.Mem, NameSet.diff, hxr, hxc]
          have heq := congrArg (fun h => h.cur !! x) hmSeen'.2.1
          simp only [NamesH.restrict] at heq
          rw [restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx, restrictN_lookup _ _ _ hmx] at heq
          exact heq
        · have hmn : ¬ (NameSet.only rs).Mem x := hxr
          rw [← hseenCur', restrictN_lookup_not _ _ _ hmn]
          cases hxx : hSeen.cur !! x with
          | none => rfl
          | some n =>
            obtain ⟨⟨i, -, hgi⟩, -⟩ := hseenInv x (by simp [hxx])
            exact absurd (hin x (List.mem_of_getElem? hgi)).2 hxr
      have hsubSeen' : EntsSub hSeen'.cur hJ0.cur := by
        intro x n hxn
        by_cases hxc : x = c
        · subst hxc; rw [hseen'c] at hxn; cases hxn
        · rw [hseen'ne x hxc] at hxn; exact hsubSeen x n hxn
      have hseenInv' : ∀ x, (hSeen'.cur !! x).isSome →
          (∃ i, k0 + 1 ≤ i ∧ cs[i]? = some x) ∧ PathFits x := by
        intro x hx
        by_cases hxc : x = c
        · subst hxc; rw [hseen'c] at hx; cases hx
        · rw [hseen'ne x hxc] at hx
          obtain ⟨⟨i, hi, hgi⟩, hfitx⟩ := hseenInv x hx
          have hine : i ≠ k0 := by
            intro heq; subst heq; rw [hcget] at hgi; cases hgi; exact hxc rfl
          exact ⟨⟨i, by omega, hgi⟩, hfitx⟩
      try wp_auto
      wp_apply os.model.wp_prefixPath pe b $$ Hpe as Hpe
      try wp_auto
      by_cases hrn : r0 = null
      · rw [decide_eq_true hrn]
        try wp_auto
        wp_for_post
        rw [show W64 ((k0 : Nat) : Int) + W64 1 = W64 ((k0 + 1 : Nat) : Int) by word]
        inext
        iapply IHe $$ %pe %hSeen' %(k0 + 1) [] Hkp Hrerr Hpe Hseen' Hpool Hsl Hcap Hg HΦ Hperm Hp2 Hpc Hback Hfd Hrem
          [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
        ipureintro; exact ⟨by omega, hsubSeen', hseenInv'⟩
      · rw [decide_eq_false hrn]
        try wp_auto
        wp_for_post
        rw [show W64 ((k0 : Nat) : Int) + W64 1 = W64 ((k0 + 1 : Nat) : Int) by word]
        inext
        iapply IHe $$ %r0 %hSeen' %(k0 + 1) [] Hkp Hrerr Hrr Hseen' Hpool Hsl Hcap Hg HΦ Hperm Hp2 Hpc Hback Hfd Hrem
          [$] [$] [$] [$] [$] [$] [$] [$] [$] [$]
        ipureintro; exact ⟨by omega, hsubSeen', hseenInv'⟩

/-- **`removeAllFrom` under `FsNoErr`**, by induction on the number of claims. -/
theorem os.model.wp_removeAllFrom_subNE (n : Nat) : os.rmSubSpecNE (GF := GF) n := by
  induction n with
  | zero =>
    intro pfd ph d b j R qd h cl q g t sg pg hlen hb hcov hrk hqg hkg hfs hfit
    refine os.model.wp_removeAllFrom_subLeafNE pfd ph d b j R qd h cl q g t sg pg hb (fun J hJ => ?_) hfs hfit
    obtain ⟨hJ0, hm⟩ := hcov J hJ J (.refl J)
    have := List.length_pos_of_mem hm
    omega
  | succ n ih =>
    intro pfd ph d b j R qd h cl q g t sg pg hlen hb hcov hrk hqg hkg hfs hfit
    by_cases hdir : ∃ J, h.cur !! b = some (.dir J)
    · obtain ⟨J, hJ⟩ := hdir
      have hfb : PathFits b := hfit (by simp [hJ])
      rw [hJ] at hcov
      obtain ⟨hJ0, hm⟩ := hcov J rfl J (.refl J)
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
      iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hpfd, Hn, Hcl, Hperm, Hg, #Hlsg⟩ HΦ
      icases os.osClaimsW_take l1 l2 _ $$ Hcl with ⟨Hpw, HJ⟩
      ihave Hpool : os.rmPool l1 l2 $$ [Hpw]
      · unfold os.rmPool; iexists l1 ++ l2; iframe; ipureintro; exact ClsSub.refl _
      wp_apply os.model.wp_removeAllFrom_subDirNE n ih pfd ph d b j J R qd h hJ0 l1 l2 q g t sg pg
        hlen hb hJ hcov hrk hqg hkg hfs hfb $$ [Hp Hpfd Hn HJ Hpool Hperm Hg]
        as ⟨Hp, Hpfd, Hperm, Hg, Hres⟩
      · iframe; iframe #
      iapply HΦ
      iframe Hp Hpfd Hperm Hg Hres
      isplitr
      · iapply os.peOk_null
      ipureintro; intro _; rfl
    · exact os.model.wp_removeAllFrom_subLeafNE pfd ph d b j R qd h cl q g t sg pg hb
        (fun J h' => hdir ⟨J, h'⟩) hfs hfit

/-- `rmdir` loop on an empty directory `d/b` (`J`) under `FsNoErrAt (child d b)`: returns 0 with
`b` gone. -/
theorem os.model.wp_rmdirLoop_emptyNE (d b : GoString) (j J : Ino) (R : Roots) (qd : Qp)
    (h hJ : NamesH) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hkg : callKey R pg = callKey R (child d b)) (hb : NameOk b) (hJ' : h.cur !! b = some (.dir J))
    (hemp : hJ.cur = ∅) (hqg : q + g = 1) (hne : FsNoErrAt (child d b)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
        osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
      (App (Val (@! os.modelRmdirLoop)) (Val #(child d b)))
    {{ RET #(0 : w64); osPathS R d (DFrac.own qd) j ∗
        osNames J (.except []) (DFrac.own 1) hJ ∗ osCallPerm (callKey R d) q ∗
        osGuardS t sg pg g ∗
        ∃ h', osNames j (.only [b]) (DFrac.own 1) h' ∗
          ⌜EntsSub h'.cur h.cur ∧ h'.cur !! b = none⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hb, HJ, Hperm, Hg, #Hlsg⟩
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdir.impl
  wp_apply +noauto wp_osCallBeginS R _ q sg CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlsg as %t1 %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osRmdirSGW R d b j J (DFrac.own qd) h hJ t1 s0 t sg pg q g hqg hs hkg hb hJ'
    hemp CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hb HJ Hk Hg
    as %e %hw Hperm Hg Hp HJ Hres
  obtain rfl := hw hne
  unfold osNamesAfter
  icases Hres with (⟨%he, -⟩ | ⟨%x, -, Hb⟩)
  · exact absurd rfl he
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp HJ Hperm Hg
  iexists _
  iframe Hb
  ipureintro
  refine ⟨EntsSub.restrictN_delete (EntsSub.refl _), ?_⟩
  simp [NamesH.log, restrictN_lookup _ _ _ (show (NameSet.only [b]).Mem b by simp [NameSet.Mem])]

/-- `rmdir` loop on a non-empty directory `d/b` (`J`) under `FsNoErrAt (child d b)`: returns
`ENOTEMPTY`. -/
theorem os.model.wp_rmdirLoop_nonemptyNE (d b : GoString) (j J : Ino) (R : Roots) (qd : Qp)
    (h hJ : NamesH) (c : GoString) (q : Qp) (hb : NameOk b) (hJ' : h.cur !! b = some (.dir J))
    (hc : (hJ.cur !! c).isSome) (hne : FsNoErrAt (child d b)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
        osCallPerm (callKey R d) q }}
      (App (Val (@! os.modelRmdirLoop)) (Val #(child d b)))
    {{ RET #ENOTEMPTY; osPathS R d (DFrac.own qd) j ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
        osCallPerm (callKey R d) q }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hb, HJ, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdir.impl
  wp_apply +noauto wp_osCallBeginS R _ q 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t1 %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  rw [← Qp.half_add_half qd]
  icases (osPathS_frac R d qd.half qd.half j).1 $$ Hp with ⟨Hp1, Hp2⟩
  icases os.osPathS_borrow R d b j J qd.half h hb hJ' $$ [Hp1 Hb] with ⟨%ε, Hpc, Hback⟩
  · iframe
  wp_apply +noauto wp_osRmdirS_nonemptyW R d b j J (.except []) (DFrac.own qd.half) (DFrac.own ε)
    (DFrac.own 1) hJ c t1 s0 q hb (by simp [NameSet.Mem]) hc CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp2 Hpc HJ Hk as %e %- %hw Hperm Hp2 Hpc HJ
  obtain rfl := hw hne
  icases Hback $$ Hpc with ⟨Hp1, Hb⟩
  ihave Hp := (osPathS_frac R d qd.half qd.half j).2 $$ [Hp1 Hp2]
  · iframe
  rw [Qp.half_add_half qd]
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe

/-! ## Top-level `os.RemoveAll.wp_proofSubSNE` -/

theorem os.RemoveAll.wp_proofSubSNE : os.RemoveAll.specSubSNE (GF := GF) (hG := hG) := by
  intro d b j R qd h cl hb hcov hrk hfs hfd hfb
  have hat : FsNoErrAt (child d b) := ⟨hfs.on, hfb⟩
  have hatd : FsNoErrAt d := ⟨hfs.on, hfd⟩
  rcases hcur : h.cur !! b with _ | ⟨i | J⟩
  · -- absent: `unlink` and `rmdir` both answer `ENOENT`
    wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hcl, Hperm⟩
    icases os.osPathS_facts R d _ j b hb $$ Hp with %hpf
    obtain ⟨hd, hp⟩ := hpf
    try wp_auto
    try rw [decide_eq_false (show child d b ≠ [] by simp [child])]
    try wp_auto
    wp_apply os.endsWithDot.wp_proofChild d b hb
    imod osLogLb_0 with #Hlb
    icases (os.osCallPerm_halves _ 1).2 $$ Hperm with ⟨Hg, Hperm⟩
    icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
    try wp_auto
    wp_stub os.fsWithCall.impl
    wp_apply +noauto wp_osCallBeginGuardS R _ (1 : Qp).half 0 CoPset.subseteq_top
      CoPset.subseteq_top $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
    try wp_auto
    wp_apply os.model.wp_unlinkLoop_absentW d b R j (.only [b]) (DFrac.own qd) (DFrac.own 1) h
      (1 : Qp).half hb (by simp [NameSet.Mem]) hcur $$ [Hp Hn Hperm] as %e ⟨%he, Hp, Hn, Hperm⟩
    · iframe; iframe #
    obtain rfl := he.2 hat
    try wp_auto
    wp_apply os.model.wp_rmdirLoop_absentW d b R j (.only [b]) (DFrac.own qd) (DFrac.own 1) h
      (1 : Qp).half hb (by simp [NameSet.Mem]) hcur $$ [Hp Hn Hperm] as %e1 ⟨%he1, Hp, Hn, Hperm⟩
    · iframe; iframe #
    obtain rfl := he1.2 hat
    try wp_auto
    wp_apply wp_osLstatDirGuardS R (child d b) t sg (1 : Qp).half hp CoPset.subseteq_top
      CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
    icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
    iapply HΦ
    iframe Hp
    isplitl [Hperm Hg]
    · iapply (os.osCallPerm_halves _ (1 : Qp)).1; iframe
    iexists h, cl
    iframe
    ipureintro; exact ⟨EntsSub.refl _, ClsSub.refl _, hcur⟩
  · -- file: `Remove`'s `unlink` returns 0
    wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hcl, Hperm⟩
    icases os.osPathS_facts R d _ j b hb $$ Hp with %hpf
    obtain ⟨hd, hp⟩ := hpf
    try wp_auto
    try rw [decide_eq_false (show child d b ≠ [] by simp [child])]
    try wp_auto
    wp_apply os.endsWithDot.wp_proofChild d b hb
    imod osLogLb_0 with #Hlb
    icases (os.osCallPerm_halves _ 1).2 $$ Hperm with ⟨Hg, Hperm⟩
    icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
    try wp_auto
    wp_stub os.fsWithCall.impl
    wp_apply +noauto wp_osCallBeginGuardS R _ (1 : Qp).half 0 CoPset.subseteq_top
      CoPset.subseteq_top $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
    try wp_auto
    wp_apply os.model.wp_unlinkLoop_fileNE d b R j i (DFrac.own qd) h (1 : Qp).half hb hcur hat
      $$ [Hp Hn Hperm] as ⟨Hp, Hperm, %h', Hn, %hlo⟩
    · iframe; iframe #
    try rw [decide_eq_true (rfl : W64 0 = W64 0)]
    try wp_auto
    wp_apply wp_osLstatDirGuardS R (child d b) t sg (1 : Qp).half hp CoPset.subseteq_top
      CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
    icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
    iapply HΦ
    iframe Hp
    isplitl [Hperm Hg]
    · iapply (os.osCallPerm_halves _ (1 : Qp)).1; iframe
    iexists h', cl
    iframe
    ipureintro; exact ⟨hlo.1, ClsSub.refl cl, hlo.2⟩
  · -- directory `J`
    rw [hcur] at hcov
    obtain ⟨hJ0, hm⟩ := hcov J rfl J (.refl J)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
    wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hcl, Hperm⟩
    icases os.osPathS_facts R d _ j b hb $$ Hp with %hpf
    obtain ⟨hd, hp⟩ := hpf
    icases osPathS_callKey R d _ j $$ Hp with ⟨Hp, %hkd⟩
    try wp_auto
    try rw [decide_eq_false (show child d b ≠ [] by simp [child])]
    try wp_auto
    wp_apply os.endsWithDot.wp_proofChild d b hb
    imod osLogLb_0 with #Hlb
    icases (os.osCallPerm_halves _ 1).2 $$ Hperm with ⟨Hg, Hperm⟩
    icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
    try wp_auto
    wp_stub os.fsWithCall.impl
    wp_apply +noauto wp_osCallBeginGuardS R _ (1 : Qp).half 0 CoPset.subseteq_top
      CoPset.subseteq_top $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
    try wp_auto
    have hqg : (1 : Qp).half + (1 : Qp).half = 1 := Qp.half_add_half 1
    icases os.osClaimsW_take l1 l2 _ $$ Hcl with ⟨Hpw, HJ⟩
    ihave Hpool : os.rmPool l1 l2 $$ [Hpw]
    · unfold os.rmPool; iexists l1 ++ l2; iframe; ipureintro; exact ClsSub.refl _
    wp_apply os.model.wp_unlinkLoop_nofile d b R j (DFrac.own qd) (DFrac.own 1) h (1 : Qp).half hb
      (fun i hi => by rw [hcur] at hi; cases hi) $$ [Hp Hn Hperm] as %e ⟨%he0, %heW, Hp, Hn, Hperm⟩
    · iframe; iframe #
    obtain rfl := heW hat ⟨J, hcur⟩
    try rw [decide_eq_false (show EISDIR ≠ W64 0 by decide)]
    try wp_auto
    by_cases hne : ∃ c, (hJ0.cur !! c).isSome
    · -- `J` is non-empty: `rmdir` returns `ENOTEMPTY`, then `open(d)` + `modelRemoveAllFrom`
      obtain ⟨c, hc⟩ := hne
      wp_apply os.model.wp_rmdirLoop_nonemptyNE d b j J R qd h hJ0 c (1 : Qp).half hb hcur hc hat
        $$ [Hp Hn HJ Hperm] as ⟨Hp, Hn, HJ, Hperm⟩
      · iframe; iframe #
      try wp_auto
      try simp only [show ENOTEMPTY ≠ W64 20 by decide, decide_eq_false, Bool.not_false]
      try wp_auto
      wp_apply os.splitPath.wp_proofChild d b hb hd
      wp_apply os.model.wp_openLoop_spineNE d R j (DFrac.own qd) (1 : Qp).half hatd
        $$ [Hp Hperm] as %fd ⟨Hp, Hperm, Hfd⟩
      · iframe; iframe #
      try wp_auto
      try simp only [decide_eq_true (rfl : W64 0 = W64 0), Bool.not_true]
      try wp_auto
      wp_stub os.fsFdKind.impl
      wp_apply wp_osFdKindDirS fd j .idle CoPset.subseteq_top $$ Hos Hfd as Hfd
      try wp_auto
      wp_apply os.model.wp_removeAllFrom_subDirNE (l1 ++ (J, NameSet.except [], hJ0) :: l2).length
        (os.model.wp_removeAllFrom_subNE _) fd .idle d b j J R qd h hJ0 l1 l2 (1 : Qp).half
        (1 : Qp).half t sg (child d b) (Nat.le_succ _) hb hcur hcov hrk hqg (hkd b) hfs
        (pathFits_of_child_name hfb) $$ [Hp Hfd Hn HJ Hpool Hperm Hg]
        as ⟨Hp, Hfd, Hperm, Hg, Hout⟩
      · iframe; iframe #
      try wp_auto
      wp_stub os.fsDirClose.impl
      wp_apply wp_osDirCloseS fd j _ CoPset.subseteq_top $$ Hos Hfd as %ec
      try rw [decide_eq_true (rfl : (null : Loc) = null)]
      try wp_auto
      wp_apply wp_osLstatDirGuardS R (child d b) t sg (1 : Qp).half hp CoPset.subseteq_top
        CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
      icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
      iunfold os.rmSubOut at Hout
      icases Hout with ⟨%hh', %cl'', Hn', Hcl', %hpo⟩
      iapply HΦ
      iframe Hp
      isplitl [Hperm Hg]
      · iapply (os.osCallPerm_halves _ (1 : Qp)).1; iframe
      iexists hh', cl''
      iframe
      ipureintro; exact ⟨hpo.1, hpo.2.1, hpo.2.2 trivial⟩
    · -- `J` is empty: `rmdir` returns 0
      have hemp : hJ0.cur = ∅ := by
        apply (GMap.lookup_empty_iff _).1
        intro c
        cases hcc : hJ0.cur !! c with
        | none => rfl
        | some _ => exact absurd ⟨c, by simp [hcc]⟩ hne
      wp_apply os.model.wp_rmdirLoop_emptyNE d b j J R qd h hJ0 (1 : Qp).half (1 : Qp).half t sg
        (child d b) rfl hb hcur hemp hqg hat $$ [Hp Hn HJ Hperm Hg]
        as ⟨Hp, HJ, Hperm, Hg, %h', Hn', %hrm⟩
      · iframe; iframe #
      try rw [decide_eq_true (rfl : W64 0 = W64 0)]
      try wp_auto
      wp_apply wp_osLstatDirGuardS R (child d b) t sg (1 : Qp).half hp CoPset.subseteq_top
        CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
      icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
      iunfold os.rmPool at Hpool
      icases Hpool with ⟨%pool, Hpw, %hpool⟩
      obtain ⟨a1, a2, rfl, h1p, h2p⟩ := hpool.split
      have hcl : ClsSub (a1 ++ (J, NameSet.except [], hJ0) :: a2)
          (l1 ++ (J, NameSet.except [], hJ0) :: l2) :=
        h1p.append ⟨rfl, EntsSub.refl _, h2p⟩
      iapply HΦ
      iframe Hp
      isplitl [Hperm Hg]
      · iapply (os.osCallPerm_halves _ (1 : Qp)).1; iframe
      iexists h', a1 ++ (J, NameSet.except [], hJ0) :: a2
      iframe Hn'
      isplitl [Hpw HJ]
      · iapply os.osClaimsW_put a1 a2 (J, NameSet.except [], hJ0); iframe
      ipureintro; exact ⟨hrm.1, hcl, hrm.2⟩

end proof

end EtcdGrove
end Perennial
