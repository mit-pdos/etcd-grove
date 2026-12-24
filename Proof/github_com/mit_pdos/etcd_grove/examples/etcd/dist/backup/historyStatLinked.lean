/- Check that the restored file exists before opening it with O_CREATE. -/
module
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.os.StatNE
public import Proof.runtime.RootClaim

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
variable [backup.Assumptions] [go.BasicIntoValInj]

/-- A missing file would have both metadata fields zero. Restore has
written index and term one, so Stat succeeds and leaves the file intact. -/
theorem wp_historyStat (path : GoString) (D : backend.Data)
    (hmeta : metaIs D (W64 1, W64 1)) :
    {{ backend.fileHolds (GF := GF) path D }}
      (App (Val (@! os.Stat)) (Val #path))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err);
      ⌜err = GoInterface.nil⌝ ∗ backend.fileHolds path D }} := by
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileHolds, backend.onFs_none hfs]
    iintro %Φ %hf -
    exact hf.elim
  simp only [backend.fileHolds, backend.onFs_some hfs, backend.fileHoldsF]
  iintro %Φ ⟨%R, %d, %b, %dq, %j, %qc, %h, ⟨%hp, %hb, %hfit⟩,
    #Hinv, #Hsi, Hpath, Hperm, Hn, Hnh⟩ HΦ
  subst hp
  unfold bbolt.nameHolds
  icases Hnh with (⟨%i, %hi, Hfm⟩ | %habs)
  · have hne : FsNoErrAt (child d b) := fsNoErrAt_of_all hfit
    wp_apply os.Stat.wp_proofFileAnySW d b R j i (.only [b]) dq (DFrac.own 1) h qc hb
      (by simp [NameSet.Mem]) hi $$ [$Hinv $Hsi $Hpath $Hn $Hperm]
      as %fi %err ⟨Hpath, Hn, Hperm, Hor⟩
    icases Hor with (⟨%fs, %sz, %he, -⟩ | %he)
    · iapply HΦ
      isplitr
      · ipureintro; exact he.1
      iexists R, d, b, dq, j, qc, h
      iframe Hpath Hperm Hn Hinv Hsi
      isplitr
      · ipureintro; exact ⟨rfl, hb, hfit⟩
      ileft
      iexists i
      iframe Hfm
      ipureintro; exact hi
    · exact (he.2 hne).elim
  · have hz := m0_of_metaEmpty (D := D) (by simp [habs.2, GMap.lookup_empty]) hmeta
    exact absurd hz (by decide)

end Perennial.EtcdGrove.etcd_dist
end
