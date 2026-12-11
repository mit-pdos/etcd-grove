/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/TouchDirAllTouchDir.lean`: `fileutil.TouchDirAll.wp_dirG` with
the probe `IsDirWriteable.specDir` (the claim on `.touch` as `T`; the probe's `Q err` an error with the claim
unchanged), from the trivial log bound. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllTouchDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableDir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllGen
public import Proof.os.SharedExt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [bivi : go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

theorem fileutil.TouchDirAll.wp_proofTouchDir
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_CheckDirPermission : go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission.spec (GF := GF)
      (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_IsDirWriteableD : go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specDir (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG))
    (hSyncAbove : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG)) :
    fileutil.TouchDirAll.specTouchDir (GF := GF) (hG := hG) := by
  intro lg R d J J' dq qc N q h hlen hmem hd
  wp_start_folded as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn⟩
  imod osLogLb_0 with #Hlb
  wp_apply (fileutil.TouchDirAll.wp_dirG wp_Exist wp_Clean wp_Dir wp_CheckDirPermission wp_ZError wp_Warn hSync
      hSyncAbove hStatAbove lg R J 0 d dq qc
      (osNames J N (DFrac.own q) h)
      (fun err => iprop(⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J N (DFrac.own q) h))
      (wp_IsDirWriteableD d R J J' dq N (DFrac.own q) qc h hlen hmem hd))
    $$ [Hp Hperm Hn] as %err Hpost
  · iframe; iframe #
  iapply HΦ
  icases Hpost with (⟨%hne, #Hfe, -, -, Hn⟩ | ⟨⟨%hne, #Hfe, -, -, Hn⟩, -⟩)
  · iframe Hn; iframe #; ipureintro; exact hne
  · iframe Hn; iframe #; ipureintro; exact hne

end proof

end EtcdGrove
end Perennial
