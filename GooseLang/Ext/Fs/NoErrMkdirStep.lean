/- Lean-first (no Rocq counterpart).

`mkdir(2)` of a covered `d/b` (`FsNoErrAt`, `NoErrRemoveSteps.lean`), a name holding nothing in the
directory `d`: errno 0 (`mkdir_noErrAt`), from `NoIoErr` (the semantics' `Mkdir` always has a success
there, `IsFsStep`'s first case). The shared-mode spec with its errno witnessed, `wp_osMkdirSW`
(`wp_osMkdirS` through `wp_fs_postSh`, as `wp_osUnlinkSW`). For `os.Mkdir`'s no-error spec
(`fileutil.CreateDirAll.specNE`, 2026-12-11). Untrusted.
-/
module

public import GooseLang.Ext.Fs.NoErrRemoveSteps
public import GooseLang.Ext.Fs.WpPostShared
public import GooseLang.Ext.Fs.TreeShared
public import GooseLang.Ext.Fs.TreeSharedCallEnd

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section step
variable [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] [S : ExtSemantics fsExt] [FsSemOk]
variable {tf : GoTypeFns}

/-- **`mkdir(2)` of a covered `d/b` holding nothing**, `d` a directory: errno 0. -/
theorem mkdir_noErrAt {d b : GoString} {j : Ino} {k : Nat} (hne : FsNoErrAt (child d b))
    {h : GMap Loc (NonAtomic val)} {st : OsState} {g : Unit} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState} {g' : Unit}
    (hd : st.lookup d = some (.dir j)) (hb : NameOk b) (hw : FsTreeWf st)
    (hnone : st.tree.entry j b = none)
    (hs : S.step tf "Mkdir" (PairV (osTokV k) (#(child d b))) h st g e' h' st' g') :
    e' = Val (#(0 : w64)) := by
  obtain ⟨⟨Sio, -, h1, -, hp⟩, hfit⟩ := hne
  have hst := (fsStepV_of_ne (by decide) (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ hs)).1
  have hcov : IoCovers Sio "Mkdir" (PairV (osTokV k) (#(child d b))) st :=
    ⟨k, child d b, rfl, hp _ rfl, hfit⟩
  have hl : st.lookup (child d b) = none := by rw [lookup_child hw.roots hd hb, hnone]
  obtain ⟨p', k', s0, hv, htn, hcall, -⟩ := hst
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv
  exact noIoErr_step (Sio := Sio) hs hcov
    ⟨_, ((st.metaEnd k).takeIno.metaDo (MetaOp.mkdir j b st.fs.nextIno) s0),
      ⟨child d b, k, s0, rfl, htn, hcall, .inl ⟨hfit, j, b, hl, parent_child hd hb, .inl ⟨rfl, rfl⟩⟩⟩, rfl⟩

/-- A `mkdir(2)` step's result is a value. -/
theorem mkdir_isVal {k : Nat} {p : GoString}
    {h : GMap Loc (NonAtomic val)} {st : OsState} {g : Unit} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState} {g' : Unit}
    (hs : S.step tf "Mkdir" (PairV (osTokV k) (#p)) h st g e' h' st' g') : ∃ r : val, e' = Val r := by
  have hst := (fsStepV_of_ne (by decide) (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ hs)).1
  obtain ⟨p', k', s0, -, -, -, hr⟩ := hst
  rcases hr with ⟨-, j, b, -, -, ⟨-, rfl⟩ | ⟨e, -, rfl, -⟩⟩ | ⟨e, -, rfl, -⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end step

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **`mkdir(2)` of the free name `d/b`**, `wp_osMkdirS` with its errno witnessed: 0 when the file
system does not fail on `d/b`. -/
theorem wp_osMkdirSW (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH)
    (k s0 : Nat) (hb : NameOk b) (hbN : N.Mem b) (hn : h.cur !! b = none) (hE : ↑osN ⊆ E)
    (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N (DFrac.own 1) h -∗ osCallS (L := L) k s0 (child d b) 1 -∗
      (∀ e : w64, ⌜FsNoErrAt (child d b) → e = 0⌝ -∗ osCallPerm (L := L) (callKey R d) 1 -∗
        osPathS (L := L) R d dq j -∗
        ((⌜e ≠ 0⌝ ∗ osNames (L := L) j N (DFrac.own 1) h) ∨
         ∃ x J, osLogged (L := L) x (⟨.mkdir j b J, s0⟩ : LogEntry) ∗
           osNames (L := L) j N (DFrac.own 1) (h.log x (⟨.mkdir j b J, s0⟩ : LogEntry) (restrictN N (<[b := .dir J]> h.cur))) ∗
           ∃ hJ, osNames (L := L) J (.except []) (DFrac.own 1) hJ ∗ ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝) -∗
        Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Mkdir" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_fs_postSh "Mkdir" _ (by simp [val.isPanic]) R
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N (DFrac.own 1) h)
    (fun st => PathNames st d j N h)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ _ h st Γn hR hcoh)
    (fun w => FsNoErrAt (child d b) → w = #(0 : w64))
    (fun _ st _ e' _ _ _ hP hw _ hst => by
      by_cases hne : FsNoErrAt (child d b)
      · have := mkdir_noErrAt hne hP.1 hb hw (by rw [hP.2 b hbN, hn]) hst
        exact ⟨_, this, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := mkdir_isVal hst
        exact ⟨r, hr, fun h0 => absurd h0 hne⟩)
    hE' Φ $$ Hsi [Hp Hn]
  · iframe
  iintro ⟨Hp, Hn⟩
  iapply wp_osMkdirS R d b j N dq h k s0 hb hbN hn hE hE' _ $$ Hinv Hsi Hp Hn Hk
  iintro %e Hperm Hp Hres %hw
  iapply HΦ $$ %e [] Hperm Hp Hres
  ipureintro; intro hne; exact go.intoVal_inj (hw hne)

end specs

end Fs
end Perennial

end
