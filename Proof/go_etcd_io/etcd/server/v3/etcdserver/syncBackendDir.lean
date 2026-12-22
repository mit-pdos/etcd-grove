/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/syncBackendDir.lean` (fsdir, 2026-12-09): `cfg.BackendPath()`,
`filepath.Dir` of it (the snapshot directory, `config.dirModel_backendPathOf`), then `storage.syncDir`'s proof
(`Proof/go_etcd_io/etcd/server/v3/storage/syncDir.lean`), the code being the same: `fileutil.OpenDir`'s no-error spec,
`fileutil.Fsync`'s directory spec (its error refuted by `FsNoErrOn`) and the close of a directory fd with no error
(`os.File.Close.wp_proofDirSNE`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir
public import Spec.path.filepath.Dir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Proof.os.CloseNE
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `ServerConfig`'s `TypeRepr` from its `TypeAssumptions` (as `removeBackendDurably.lean`'s). -/
private instance (priority := high) sbd_serverConfig_typeRepr :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
private instance (priority := high) sbd_serverConfig_typeRepr_u :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.underlying
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)

theorem syncBackendDir.wp_proof
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_OpenDir : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG))
    (wp_Fsync : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    syncBackendDir.spec (GF := GF) (hG := hG) := by
  intro _ _ _ cfg R j dq qc n hlen hne hfit
  have hne' := hne
  obtain ⟨Sio, hino, h1, h2, -⟩ := hne'
  haveI := h1; haveI := h2
  have hino' : FsNoErrIno := ⟨Sio, hino, h1, h2, fun _ h => h.elim⟩
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hfppkg : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
  · iPkgInit
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  try wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  wp_apply (wp_BackendPath cfg_ptr DFrac.discard cfg.DataDir' hlen) $$ [$Hcfgpkg $DataDirF] as -
  try wp_auto
  wp_apply wp_Dir (config.backendPathOf cfg.DataDir') as %pd %hpd
  rw [config.dirModel_backendPathOf] at hpd
  subst pd
  try wp_auto
  wp_apply (wp_OpenDir (config.snapDirOf cfg.DataDir') R j dq qc hne hfit) $$ [Hp Hperm]
    as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, Hfd⟩
  · iframe; iframe #
  subst herr
  try wp_auto
  wp_apply (wp_Fsync f fd (config.snapDirOf cfg.DataDir') (DFrac.own 1) R j .idle n) $$ [Hf Hfd]
    as %e ⟨Hf, Hfd, He⟩
  · iframe; iframe #
  icases He with (⟨%he, -⟩ | ⟨%he, #Hc⟩)
  · exact (he.2 hino').elim
  subst he
  try wp_auto
  wp_apply os.File.Close.wp_proofDirSNE hino f fd (config.snapDirOf cfg.DataDir') j .idle $$ [Hf Hfd]
  · iframe; iframe #
  iintro -
  try wp_auto
  iapply HΦ
  iframe Hp Hperm Hc

end proof

end EtcdGrove
end Perennial
