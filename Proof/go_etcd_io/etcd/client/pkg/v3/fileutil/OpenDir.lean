/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/OpenDir.lean`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Proof.os.NsAbove
public import Proof.os.NsSOk
public import Proof.os.NsSNE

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
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions] [go.BasicIntoValInj]

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proof :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG) := by
  intro p R j dq qc
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm⟩
  wp_auto
  by_cases hne : FsNoErr ∧ PathFits p
  · -- no error: `os.Open.wp_dirSNE` (as `wp_proofNE`)
    wp_apply os.Open.wp_dirSNE p R j dq qc hne.1.on hne.2 $$ [Hinv Hsi Hp Hperm]
      as %f %err ⟨Hp, Hperm, Hr⟩
    · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
    iapply HΦ
    iframe Hp Hperm
    ileft; iexact Hr
  · -- otherwise the witness is `hne`
    wp_apply os.Open.wp_dirSOk p R j dq qc $$ [Hinv Hsi Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
    · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
    iapply HΦ
    iframe Hp Hperm
    icases Hr with (Hr | ⟨%herr, Hfe, Hk⟩)
    · ileft; iexact Hr
    · iright
      isplitr
      · ipureintro; exact herr
      iframe Hfe Hk
      ipureintro
      by_cases hF : FsNoErr
      · exact Or.inr fun hP => hne ⟨hF, hP⟩
      · exact Or.inl hF

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofNE :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG) := by
  intro p R j dq qc hne hfit
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm⟩
  wp_auto
  wp_apply os.Open.wp_dirSNE p R j dq qc hne hfit $$ [Hinv Hsi Hp Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  iexact Hr

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofAboveRoot :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRoot (GF := GF) (hG := hG) := by
  intro p R hp
  wp_start as ⟨#Hinv, #Hsi, #Hab⟩
  wp_auto
  wp_apply os.Open.wp_aboveS p R (os.aboveRoot_rootsAbove hp) $$ []
    as %f %err Hr
  · (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  iexact Hr

end proof

end EtcdGrove
end Perennial
