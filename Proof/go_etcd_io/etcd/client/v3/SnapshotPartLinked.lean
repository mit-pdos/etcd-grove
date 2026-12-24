/- Open the initially absent .part file of SaveWithVersion. -/
module

public import Proof.os.OpenFileTruncS
public import Proof.os.WriteFileLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Open the part name `b` with O_WRONLY | O_CREATE | O_TRUNC and PrivateFileMode.
On success the name points to the empty file owned by the caller, ready for
`wp_copy_snapshot`. On error a previous interrupted attempt may have created it. -/
theorem wp_open_part [os.Assumptions] [go.BasicIntoValInj]
    (d b : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (h : NamesH)
    (hb : NameOk b) (hnone : h.cur !! b = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (.own 1) h }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child d b)))
        (Val #(W64 1 ||| W64 64 ||| W64 512))) (Val #(W32 0o600)))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err);
        osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
        ((∃ (fd : w64) (i : Ino) (h' : NamesH),
            ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ h'.cur !! b = some (.file i)⌝ ∗
            osNames j (.only [b]) (.own 1) h' ∗ os.ownFile f fd (child d b) (.own 1) ∗
            osFd fd (.own 1) ⟨i, false, true, none, none⟩ ∗ os.ownOff f (W64 0) ∗ trFile i True) ∨
         (⌜err ≠ interface.nil ∧ f = null ∧ ¬ (FsNoErrOn (· = child d b) ∧ PathFits (child d b))⌝ ∗
          fmtErrorOkOrNil err ∗
          (osNames j (.only [b]) (.own 1) h ∨
            ∃ (i : Ino) (h' : NamesH), ⌜h'.cur !! b = some (.file i)⌝ ∗
              osNames j (.only [b]) (.own 1) h' ∗ trFile i False))) }} := by
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΦ
  icases (osNames_join j _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave Hau := os.osAU_triv (osNames j (.only [b]) (DFrac.own (1 : Qp).half) h)
    (crOut j (.only [b]) b h (DFrac.own (1 : Qp).half)) $$ Hr
  iapply os.OpenFile.wp_proofCreateTruncS d b (W64 1 ||| W64 64 ||| W64 512) (W32 0o600) R j
    (.own qd) h (1 : Qp).half (1 : Qp).half qc (crOut j (.only [b]) b h (DFrac.own (1 : Qp).half))
    (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide)
    (by decide) hb hnone (Qp.half_add_half 1) $$ [$Hpkg $Hos $Hsi $Hp $Hperm $Hq $Hau]
  inext
  iintro %f %err ⟨Hp, Hperm, %o, HQ, Hout, Htr, Hr⟩
  ihave Hout := os.crOut_join j b h o $$ [$HQ $Hout]
  iapply HΦ
  iframe Hp Hperm
  icases Hr with (⟨%fd, %i, ⟨%herr, %hfd, %hio⟩, Hf, Ho, Hfd⟩ | ⟨%herr, Hfe, %hfail⟩)
  · subst err
    rcases o with _ | ⟨x, s, i'⟩
    · simp only [crIno, hnone] at hio; cases hio
    change i = i' at hio
    subst i'
    ileft
    dsimp only [crOut, crTr]
    icases Hout with ⟨-, -, Hn⟩
    iexists fd, i, h.log x (crEnt j b i s) (<[b := .file i]> h.cur)
    iframe Hn Hf Ho
    isplitr
    · ipureintro; exact ⟨rfl, hfd, by simp [NamesH.log]⟩
    isplitl [Hfd]
    · have heq : openFd i (W64 1 ||| W64 64 ||| W64 512 ||| W64 0x80000) =
          ⟨i, false, true, none, none⟩ := rfl
      rw [heq]
      iexact Hfd
    iapply trFile_mono i (interface.nil = interface.nil) True (fun _ => rfl) $$ Htr
  · iright
    ihave #Hfe' := errReadableOrNil_fmt err $$ Hfe
    iframe Hfe'
    isplitr
    · ipureintro; exact ⟨herr.1, herr.2, hfail⟩
    ihave Htr := os.crTr_false _ o $$ Htr
    rcases o with _ | ⟨x, s, i⟩
    · dsimp only [crOut]; ileft; iexact Hout
    iright
    dsimp only [crOut, crTr]
    icases Hout with ⟨-, -, Hn⟩
    iexists i, h.log x (crEnt j b i s) (<[b := .file i]> h.cur)
    isplitr
    · ipureintro; simp [NamesH.log]
    isplitl [Hn]
    · iexact Hn
    iexact Htr

end Perennial.EtcdGrove.backend.SnapshotPipe
