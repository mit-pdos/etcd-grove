/- Offline restore creates a sibling WAL directory between database calls.
Directory creation takes the whole permission for the output root. Keep
that permission separate from the database's path and inode, lending it
only while opening the database. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode Fs backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

/-- A closed database file with the root of the output directory fixed. -/
def loanFile (R : Roots) (parent path : GoString) (D : Data) : IProp GF :=
  iprop(∃ (d b : GoString) (dq : DFrac) (j : Ino) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ PathFits path ∧ callKey R d = callKey R parent⌝ ∗
    osInv ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j (.only [b]) (DFrac.own 1) h ∗
    bbolt.nameHolds h b D)

/-- The matching name claim while the backend owns the open file. -/
def loanBPath (R : Roots) (parent : GoString) (γv : VDB) (path : GoString) : IProp GF :=
  iprop(∃ (i : Ino) (d b : GoString) (dq : DFrac) (j : Ino) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path ∧
      callKey R d = callKey R parent⌝ ∗
    inoCur γv (1 : Qp).half i ∗ osInv ∗ osSharedInv R ∗ osPathS R d dq j ∗
    osNames j (.only [b]) (DFrac.own 1) h)

theorem loanFile_fileHolds (R : Roots) (parent path : GoString) (D : Data) (qc : Qp)
    (hne : FsNoErr) :
    loanFile (GF := GF) R parent path D ∗ osCallPerm (callKey R parent) qc ⊢ fileHolds path D := by
  obtain ⟨Sio, hino, hio, hlock, hpath⟩ := hne
  letI : FsNoErrAll := ⟨Sio, hino, hpath, hio, hlock⟩
  unfold loanFile fileHolds
  rw [onFs_eq]
  iintro ⟨⟨%d, %b, %dq, %j, %h, %hp, #Hinv, #Hsi, Hdir, Hn, Hfile⟩, Hperm⟩
  iunfold fileHoldsF
  iexists R, d, b, dq, j, qc, h
  obtain ⟨hp, hb, hfit, hkey⟩ := hp
  rw [hkey]
  iframe Hinv Hsi Hdir Hperm Hn Hfile
  ipureintro; exact ⟨hp, hb, hfit⟩

/-- Closing the backend gives back the data at the claimed inode.
The root permission is still available for directory operations. -/
theorem loanBPath_join (R : Roots) (parent : GoString) (γv : VDB) (path : GoString)
    (D : Data) (hne : FsNoErr) :
    loanBPath (GF := GF) R parent γv path ∗ bClosed γv D ⊢ loanFile R parent path D := by
  obtain ⟨Sio, hino, hio, hlock, hpath⟩ := hne
  letI : FsNoErrAll := ⟨Sio, hino, hpath, hio, hlock⟩
  unfold loanBPath bClosed loanFile
  rw [onFs_eq]
  iintro ⟨⟨%i, %d, %b, %dq, %j, %h, %hp, Hi, #Hinv, #Hsi, Hdir, Hn⟩, ⟨%i', Hi', Hfile⟩⟩
  ihave %he := inoCur_agree γv _ _ i i' $$ [$Hi $Hi']
  subst he
  obtain ⟨hp, hb, hi, hfit, hkey⟩ := hp
  iexists d, b, dq, j, h
  iframe Hinv Hsi Hdir Hn
  isplitr
  · ipureintro; exact ⟨hp, hb, hfit, hkey⟩
  iunfold bbolt.nameHolds
  ileft
  iexists i
  iframe Hfile
  ipureintro; exact hi

end Perennial.EtcdGrove.restore
