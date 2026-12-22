/-
The proof of `Spec/os/RemoveAbsentS.lean`: Go's `os.Remove` (`Proof/os/RemoveParts.lean` follows the
same code for a file): `ignoringEINTR` around `syscall.Unlink(name)` (the stub `fsUnlink`: `CallBegin`,
then the extension's `Unlink`), each attempt failing with no effect on a name holding no file
(`wp_osUnlinkSN_none`); then `ignoringEINTR` around `syscall.Rmdir(name)`, each attempt failing on a
name holding no directory (`wp_osRmdirSN_none`); then `&PathError{"remove", name, e}`. Each errno is
`ENOENT` where the file system does not fail on `d/b` (`FsNoErrAt`: `NoIoErr`'s `PathErrno`, the private
`unlinkAbsent_noErrAt`/`rmdirAbsent_noErrAt` and their witnessed calls; hNS H7, N3 rev. 3).
-/
module

public import Spec.os.RemoveAbsentS
public import Proof.os.PkgInit
public import Proof.os.ErrorOk
public import Proof.os.SharedExt
public import Proof.os.UnlinkN
public import Proof.os.IgnoringEINTR
public import Proof.os.RemoveAllNE

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section step
variable [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] [S : ExtSemantics fsExt] [FsSemOk]
variable {tf : GoTypeFns}

/-- `unlink(2)` of a covered `d/b` holding nothing, `d` a directory: `ENOENT` (`NoIoErr`'s `PathErrno`). -/
private theorem unlinkAbsent_noErrAt {d b : GoString} {j : Ino} {k : Nat} (hne : FsNoErrAt (child d b))
    {h : GMap Loc (NonAtomic val)} {st : OsState} {g : Unit} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState} {g' : Unit}
    (hd : st.lookup d = some (.dir j)) (hb : NameOk b) (hlk : st.lookup (child d b) = none)
    (hs : S.step tf "Unlink" (PairV (osTokV k) (#(child d b))) h st g e' h' st' g') :
    e' = Val (#ENOENT) := by
  obtain ⟨⟨Sio, -, h1, -, hp⟩, hfit⟩ := hne
  have hcov : IoCovers Sio "Unlink" (PairV (osTokV k) (#(child d b))) st :=
    ⟨k, child d b, rfl, hp _ rfl, hfit⟩
  have hno : ¬ ∃ e'' st'', IsFsStep "Unlink" (PairV (osTokV k) (#(child d b))) st e'' st'' ∧
      ErrnoZero "Unlink" e'' := by
    rintro ⟨e'', st'', ⟨p2, k2, s2, hv2, -, -, hr⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv2
    simp only [ErrnoZero] at hz
    rcases hr with ⟨-, i, -, -, hli, -⟩ | ⟨e, he, rfl, -⟩
    · rw [hlk] at hli; cases hli
    · injection hz with hz; exact he (go.intoVal_inj hz)
  obtain ⟨k3, p3, hv3, habs, -⟩ := noIoErr_pathErrno (Sio := Sio) hs hcov hno
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv3
  exact habs ⟨hlk, ⟨_, parent_child hd hb⟩⟩

/-- `rmdir(2)` of a covered `d/b` holding nothing, `d` a directory: `ENOENT` (`NoIoErr`'s `PathErrno`). -/
private theorem rmdirAbsent_noErrAt {d b : GoString} {j : Ino} {k : Nat} (hne : FsNoErrAt (child d b))
    {h : GMap Loc (NonAtomic val)} {st : OsState} {g : Unit} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState} {g' : Unit}
    (hd : st.lookup d = some (.dir j)) (hb : NameOk b) (hlk : st.lookup (child d b) = none)
    (hs : S.step tf "Rmdir" (PairV (osTokV k) (#(child d b))) h st g e' h' st' g') :
    e' = Val (#ENOENT) := by
  obtain ⟨⟨Sio, -, h1, -, hp⟩, hfit⟩ := hne
  have hcov : IoCovers Sio "Rmdir" (PairV (osTokV k) (#(child d b))) st :=
    ⟨k, child d b, rfl, hp _ rfl, hfit⟩
  have hno : ¬ ∃ e'' st'', IsFsStep "Rmdir" (PairV (osTokV k) (#(child d b))) st e'' st'' ∧
      ErrnoZero "Rmdir" e'' := by
    rintro ⟨e'', st'', ⟨p2, k2, s2, hv2, -, -, hr⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv2
    simp only [ErrnoZero] at hz
    rcases hr with ⟨-, J', -, -, ⟨hli, -⟩, -⟩ | ⟨e, he, rfl, -⟩
    · rw [hlk] at hli; cases hli
    · injection hz with hz; exact he (go.intoVal_inj hz)
  obtain ⟨k3, p3, hv3, habs, -⟩ := noIoErr_pathErrno (Sio := Sio) hs hcov hno
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv3
  exact habs ⟨hlk, ⟨_, parent_child hd hb⟩⟩

end step

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- `wp_osUnlinkSN_none` with its errno witnessed: `ENOENT` where the file system does not fail on `d/b`. -/
private theorem wp_osUnlinkSN_noneW (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hbN : N.Mem b) (hn : h.cur !! b = none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ ⌜FsNoErrAt (child d b) → e = ENOENT⌝ -∗
        osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Unlink" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  have hnf : ∀ i, h.cur !! b ≠ some (.file i) := fun i hi => by rw [hn] at hi; cases hi
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_fs_postSh "Unlink" _ (by simp [val.isPanic]) R
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ dqn h st Γn hR hcoh)
    (fun w => FsNoErrAt (child d b) → w = #ENOENT)
    (fun _ st _ e' _ _ _ hP hw _ hst => by
      by_cases hne : FsNoErrAt (child d b)
      · have := unlinkAbsent_noErrAt hne hP.1 hb (by rw [pathNames_child hw hP hb hbN]; exact hn) hst
        exact ⟨_, this, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := unlink_isVal hst
        exact ⟨r, hr, fun h0 => absurd h0 hne⟩)
    hE' Φ $$ Hsi [Hp Hn]
  · iframe
  iintro ⟨Hp, Hn⟩
  iapply wp_osUnlinkSN_none R d b j N dq dqn h k s0 q hb hbN hnf hE hE' _ $$ Hinv Hsi Hp Hn Hk
  iintro %e %he Hperm Hp Hn %hw
  iapply HΦ $$ %e %he [] Hperm Hp Hn
  ipureintro; intro hne; exact go.intoVal_inj (hw hne)

/-- `wp_osRmdirSN_none` with its errno witnessed: `ENOENT` where the file system does not fail on `d/b`. -/
private theorem wp_osRmdirSN_noneW (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hbN : N.Mem b) (hn : h.cur !! b = none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ ⌜FsNoErrAt (child d b) → e = ENOENT⌝ -∗
        osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Rmdir" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  have hnd : ∀ J, h.cur !! b ≠ some (.dir J) := fun J hJ => by rw [hn] at hJ; cases hJ
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_fs_postSh "Rmdir" _ (by simp [val.isPanic]) R
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ dqn h st Γn hR hcoh)
    (fun w => FsNoErrAt (child d b) → w = #ENOENT)
    (fun _ st _ e' _ _ _ hP hw _ hst => by
      by_cases hne : FsNoErrAt (child d b)
      · have := rmdirAbsent_noErrAt hne hP.1 hb (by rw [pathNames_child hw hP hb hbN]; exact hn) hst
        exact ⟨_, this, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := rmdir_isVal hst
        exact ⟨r, hr, fun h0 => absurd h0 hne⟩)
    hE' Φ $$ Hsi [Hp Hn]
  · iframe
  iintro ⟨Hp, Hn⟩
  iapply wp_osRmdirSN_none R d b j N dq dqn h k s0 q hb hbN hnd hE hE' _ $$ Hinv Hsi Hp Hn Hk
  iintro %e %he Hperm Hp Hn %hw
  iapply HΦ $$ %e %he [] Hperm Hp Hn
  ipureintro; intro hne; exact go.intoVal_inj (hw hne)

end specs

end Fs

namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.Remove.wp_proofAbsentS : os.Remove.specAbsentS (GF := GF) (hG := hG) := by
  intro d b j N R dq dqn h qc hb hbN hn
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  try wp_auto
  rw [recv_eq_func_mk]
  -- the unlink loop
  wp_apply (os.ignoringEINTR.wp_proof _
    iprop(name_ptr ↦ child d b ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h)
    (fun e => iprop(⌜e ≠ W64 0⌝ ∗ ⌜FsNoErrAt (child d b) → e = ENOENT⌝ ∗ name_ptr ↦ child d b ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h)))
    $$ [name Hp Hperm Hn] as %e ⟨%he0, %hwe, Hname, Hp, Hperm, Hn⟩
  · iframe
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, Hn⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    try wp_auto
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsUnlink.impl
    wp_apply +noauto wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
    iclear Hls
    wp_apply +noauto Fs.wp_osUnlinkSN_noneW R d b j N dq dqn h t s0 qc hb hbN hn
      CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he %hw Hperm Hp Hn
    try wp_auto
    wp_apply errnoErr.wp_proof
    try wp_auto
    iapply HΦ'
    try dsimp only
    by_cases he4 : e = W64 4
    · ileft
      isplitr
      · ipureintro; exact he4
      iframe
    · iright
      isplitr
      · ipureintro; exact he4
      iframe
      isplitr
      · ipureintro; exact he
      ipureintro; exact hw
  have h0 : ¬ e = 0 := he0
  simp only [errnoErr, h0, ↓reduceIte]
  try wp_auto
  rw [recv_eq_func_mk]
  -- the rmdir loop
  wp_apply (os.ignoringEINTR.wp_proof _
    iprop(name_ptr ↦ child d b ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h)
    (fun e1 => iprop(⌜e1 ≠ W64 0⌝ ∗ ⌜FsNoErrAt (child d b) → e1 = ENOENT⌝ ∗ name_ptr ↦ child d b ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h)))
    $$ [Hname Hp Hperm Hn] as %e1 ⟨%he1, %hwe1, Hname, Hp, Hperm, Hn⟩
  · iframe
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, Hn⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    try wp_auto
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsRmdir.impl
    wp_apply +noauto wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t1 %s1 %hs1 Hk1 Hls1
    iclear Hls1
    wp_apply +noauto Fs.wp_osRmdirSN_noneW R d b j N dq dqn h t1 s1 qc hb hbN hn
      CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk1 as %e1 %he1 %hw1 Hperm Hp Hn
    try wp_auto
    wp_apply errnoErr.wp_proof
    try wp_auto
    iapply HΦ'
    try dsimp only
    by_cases he4 : e1 = W64 4
    · ileft
      isplitr
      · ipureintro; exact he4
      iframe
    · iright
      isplitr
      · ipureintro; exact he4
      iframe
      isplitr
      · ipureintro; exact he1
      ipureintro; exact hw1
  have he1' : ¬ e1 = 0 := he1
  simp only [errnoErr, he1', ↓reduceIte]
  try wp_auto
  by_cases h20 : e1 = W64 20
  · subst h20
    try simp only [decide_true, Bool.not_true]
    iapply wp_fupd
    try wp_auto
    wp_alloc pe as Hpe
    iStructNamed Hpe
    ipersist Op
    ipersist Path
    ipersist Err
    try wp_auto
    imodintro
    ihave #HE : os.errnoPathErr (GF := GF)
        (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) e $$ []
    · unfold os.errnoPathErr
      iexists pe, _, _
      isplitr
      · ipureintro; rfl
      isimp only [errnoErr, h0, ↓reduceIte]
      isplitr
      · iexact Op
      isplitr
      · iexact Path
      iexact Err
    iapply HΦ
    isplitr
    · ipureintro; intro hc; cases hc
    isplitr
    · iapply os.errnoPathErr_fmtErrorOkOrNil _ e h0 $$ Hsys HE
    iframe
    iexists e
    isplitr
    · ipureintro; exact h0
    isplitr
    · iexact HE
    ipureintro; exact hwe
  · try simp only [decide_eq_false h20, Bool.not_false]
    iapply wp_fupd
    try wp_auto
    wp_alloc pe as Hpe
    iStructNamed Hpe
    ipersist Op
    ipersist Path
    ipersist Err
    try wp_auto
    imodintro
    ihave #HE : os.errnoPathErr (GF := GF)
        (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) e1 $$ []
    · unfold os.errnoPathErr
      iexists pe, _, _
      isplitr
      · ipureintro; rfl
      isimp only [errnoErr, he1', ↓reduceIte]
      isplitr
      · iexact Op
      isplitr
      · iexact Path
      iexact Err
    iapply HΦ
    isplitr
    · ipureintro; intro hc; cases hc
    isplitr
    · iapply os.errnoPathErr_fmtErrorOkOrNil _ e1 he1' $$ Hsys HE
    iframe
    iexists e1
    isplitr
    · ipureintro; exact he1'
    isplitr
    · iexact HE
    ipureintro; exact hwe1

end proof

end EtcdGrove
end Perennial
