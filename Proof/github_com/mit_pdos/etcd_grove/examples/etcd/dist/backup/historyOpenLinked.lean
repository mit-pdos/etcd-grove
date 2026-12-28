/- Open the private images before and after Restore using bbolt's ordinary
caller-owned file resources. Keep the directory permission for Restore. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.historyLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.historyStatLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [backup.Assumptions] [S : ExtSemantics fsExt] [FsSemOk] [hf : HasExt fsExt]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- For the private copy preceding Restore, keep the directory path and
the same fraction of its call permission. A fitting path and the
filesystem premise rule out both Open errors. -/
theorem historyOpen_named (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp)
    (h : NamesH) (D : backend.Data) (hb : NameOk b)
    (hne : FsNoErr) (hfit : PathFits (child d b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv ∗ osSharedInv R ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osNames j (.only [b]) (.own 1) h ∗ bbolt.nameHolds h b D ⊢
    historyOpen (child d b) D iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) qc) := by
  iintro ⟨#Hpkg, #Hinv, #Hsi, Hpath, Hperm, Hnames, Hfile⟩
  iunfold historyOpen
  iexists iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
    osNames j (.only [b]) (.own 1) h ∗ bbolt.nameHolds h b D)
  isplitl [Hpath Hperm Hnames Hfile]
  · iframe
  iintro %opts !> %Φ ⟨⟨Hpath, Hperm, Hnames, Hfile⟩, Hopts⟩ HΦ
  ihave ⟨Hfile, %hnd⟩ := bbolt.nameHolds_notDir h b D $$ Hfile
  have hopen := bbolt.wp_Open_private (GF := GF) (hG := hG) (.caller false)
    (backend.dbNs (child d b)) 0 R d b dq j qc h (W32 384) opts (.own 1) bbolt.optsZero D
    hb rfl trivial
  dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openGotM] at hopen
  ihave Hbo : bbolt.optsAtNoErrS opts (.own 1) bbolt.optsZero false $$ [Hopts]
  · iunfold bbolt.optsAtNoErrS
    iexists _
    iframe Hopts
    ipureintro
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, by change sint.Z (W64 0) ≤ 0xFFFFFFFFFFFF; decide⟩, by simp⟩
  wp_apply hopen $$ [$Hpkg $Hinv $Hsi $Hpath $Hperm $Hnames $Hbo Hfile]
    as %db %err ⟨-, Hpath, Hperm, %oc, -, Hres⟩
  · have hdn := backend.dbNs_osN (child d b)
    have hok := bbolt.optsZero_ok
    iframe %hdn %hok
    isplitl [Hfile]
    · ileft; iexact Hfile
    ileft; ipureintro; rfl
  iapply HΦ
  icases Hres with (⟨%he, %γ, %i, %hn, #Hdb, #Hino, Hst, Hcl, Hw, -⟩ | %herr)
  · iframe %he Hpath Hperm
    iapply historyHandle_of_bolt db γ i D hn.2.1
    iframe Hdb Hino Hcl Hw Hst
  exact (herr.2 hnd).elim (fun h => (h hne).elim) (fun h => (h hfit).elim)

/-- For the restored image the caller no longer needs directory access. -/
theorem historyOpen_fileF [backend.FsNoErrAll] (path : GoString) (D : backend.Data) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ backend.fileHoldsF path D ⊢
    historyOpen path D iprop(True) := by
  iintro ⟨#Hpkg, Hf⟩
  iunfold backend.fileHoldsF at Hf
  icases Hf with ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, Hf⟩
  obtain ⟨rfl, hb, hfit⟩ := hp
  obtain ⟨Sio, hi, hpath, h1, h2⟩ := (inferInstance : backend.FsNoErrAll).ok
  have hne : FsNoErr := ⟨Sio, hi, h1, h2, hpath⟩
  ihave Ho := historyOpen_named R d b dq j qc h D hb hne hfit $$ [$Hpkg $Hf]
  iunfold historyOpen at Ho
  icases Ho with ⟨%P, HP, #Hopen⟩
  iunfold historyOpen
  iexists P
  iframe HP
  iintro %opts !> %Φ Hpre HΦ
  wp_apply Hopen $$ %_ [$Hpre] as %db %err ⟨%he, Hhandle, -⟩
  iapply HΦ
  iframe %he Hhandle

/-- A closed backend's file already packages the filesystem instances. -/
theorem historyOpen_file (path : GoString) (D : backend.Data) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ backend.fileHolds path D ⊢
    historyOpen path D iprop(True) := by
  unfold backend.fileHolds
  cases h : backend.theFs GF with
  | none =>
    rw [backend.onFs_none h]
    iintro ⟨-, %hf⟩
    exact hf.elim
  | some c =>
    obtain ⟨S', ok, he, ne⟩ := c
    have heq : S' = S := he.sem_eq.symm.trans hf.sem_eq
    subst S'
    letI : backend.FsNoErrAll := ne
    rw [backend.onFs_eq]
    exact historyOpen_fileF path D

end Perennial.EtcdGrove.etcd_dist
end
