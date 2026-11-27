/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/OpenDirNE.lean`: `os.Open.wp_dirSNE`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDirNE
public import Proof.os.NsSNE

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.wp_proofNE :
    go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG) := by
  intro _ _ _ Sio _ _ p R j dq qc hS
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm⟩
  wp_auto
  wp_apply os.Open.wp_dirSNE Sio p R j dq qc hS $$ [Hinv Hsi Hp Hperm]
    as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, -, Hd⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  iframe Hp Hperm
  isplitr
  · ipureintro; exact herr
  iexists fd
  iframe Hf Hd

end proof

end EtcdGrove
end Perennial
