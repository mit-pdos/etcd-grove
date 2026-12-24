/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/OpenDir.lean`.
-/
module

public import Proof.errors.OsErr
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
  wp_apply os.Open.wp_proofDirSOk p R j dq qc $$ [Hinv Hsi Hp Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  iexact Hr

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofNE :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG) := by
  intro p R j dq qc hne hfit
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm⟩
  wp_auto
  wp_apply os.Open.wp_proofDirSNE p R j dq qc hne hfit $$ [Hinv Hsi Hp Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  iexact Hr

/-- `wp_proofAboveRoot` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofAboveRootErr (E : GoInterface → IProp GF) [OsErr E] :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRootErr E (GF := GF) (hG := hG) := by
  intro p R hp
  wp_start as ⟨#Hinv, #Hsi, #Hab⟩
  wp_auto
  wp_apply os.Open.wp_proofAboveSErr E p R (os.aboveRoot_rootsAbove hp) $$ []
    as %f %err Hr
  · (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  iexact Hr

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofAboveRoot :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRoot (GF := GF) (hG := hG) :=
  go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofAboveRootErr (fmtErrorOk (GF := GF) (hG := hG))

end proof

end EtcdGrove
end Perennial
