/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean` (hNS H7, N3). `os.Remove` of the
backend path (`os.Remove.specAbsentS` when `db` names nothing, `specFileSncNFmt` when it names a file), its error
against `os.ErrNotExist` (`errors.IsPathErrnoNotExist.spec`, on the errno both give), then the snapshot directory's
`OpenDir`, `Fsync` and `Close`: with no error on the backend's paths (`FsNoErrOn`) the no-error specs
(`OpenDir.specNE`, `Fsync.specDirS`'s error arm refuted, `Close.wp_proofDirSNE`) and the fsync's `osCommitLb` past the
unlink's index; otherwise any outcome (`OpenDir.spec`, `Close.wp_proofDirS`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably
public import Spec.os.RemoveAbsentS
public import Spec.os.RemoveN
public import Spec.errors.IsPathErrnoNotExist
public import Spec.path.filepath.Dir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.os.NsS
public import Proof.os.CloseNE
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.config.PathFits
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

/-- `ServerConfig`'s `TypeRepr` from its `TypeAssumptions` (as `OpenSnapshotBackend.lean`'s). -/
private instance (priority := high) rbd_serverConfig_typeRepr :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
private instance (priority := high) rbd_serverConfig_typeRepr_u :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.underlying
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)

/-- The backend path is the name `db` of the snapshot directory. -/
private theorem backendPath_child (dd : GoString) :
    config.backendPathOf dd = child (config.snapDirOf dd) go!"db" := rfl

/-- No error on the backend's paths: none on its own path, nor on the directory's. -/
private theorem noErrAt_db [ExtSemantics Fs.fsExt] {dd : GoString} (hfit : Fs.DirFits dd)
    (h : FsNoErrOn (backendPathsOf dd)) : FsNoErrAt (child (config.snapDirOf dd) go!"db") :=
  ⟨h.mono (fun p hp => .inl (by rw [hp]; rfl)), by rw [← backendPath_child]; exact config.pathFits_backendPathOf hfit⟩

theorem removeBackendDurably.wp_proof
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_RmAbs : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj],
      os.Remove.specAbsentS (GF := GF) (hG := hG))
    (wp_RmFile : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj],
      os.Remove.specFileSncNFmt (GF := GF) (hG := hG))
    (wp_IsNE : errors.IsPathErrnoNotExist.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_OpenDir : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG))
    (wp_OpenDirNE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG))
    (wp_Fsync : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    removeBackendDurably.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ cfg R J N dq qc q r h Q hdb hq hfit
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by have := hfit.1; omega
  have hbp : PathFits (child (config.snapDirOf cfg.DataDir') go!"db") := by
    rw [← backendPath_child]; exact config.pathFits_backendPathOf hfit
  have hsd : PathFits (config.snapDirOf cfg.DataDir') := pathFits_of_child hbp
  have hdbOk : NameOk go!"db" := by decide
  wp_start as ⟨#Hzap, #Hos, #Hsi, Hp, Hperm, Hn, Hcase⟩
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hfppkg : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave ⟨%ee, #Hee⟩ := os.errNotExist_of_pkgInit $$ Hospkg
  try wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  wp_apply (wp_BackendPath cfg_ptr DFrac.discard cfg.DataDir' hlen) $$ [$Hcfgpkg $DataDirF] as -
  try wp_auto
  rw [backendPath_child]
  icases Hcase with (%hn | ⟨%i, %hi, Hau⟩)
  · -- `db` names nothing: `Remove` fails, `ENOENT` where the file system does not fail on it
    wp_apply (wp_RmAbs (config.snapDirOf cfg.DataDir') go!"db" J N R dq (DFrac.own q) h qc hdbOk hdb hn)
      $$ [Hp Hperm Hn] as %err ⟨%hne, #Hfe, Hp, Hperm, Hn, %e, %he0, #Herr, %hwe⟩
    · iframe; iframe #
    cases err with
    | nil => exact absurd rfl hne
    | ok ie =>
    try wp_auto
    ihave #HIs := wp_IsNE _ e he0 $$ Hospkg Herr
    wp_bind (App (App _ (Val #(GoInterface.ok ie))) (Val #ee))
    iunfold errIsNotExist at HIs
    iapply HIs $$ Hee
    inext
    try wp_auto
    by_cases hE : e = Fs.ENOENT
    · rw [decide_eq_true hE]
      try wp_auto
      iapply HΦ
      isplitr
      · iapply fmtErrorOkOrNil_nil
      iframe Hp Hperm
      isplitr
      · ipureintro; left; rfl
      ileft; iframe Hn
      ipureintro; exact hn
    · rw [decide_eq_false hE]
      try wp_auto
      iapply HΦ
      iframe Hfe Hp Hperm
      isplitr
      · ipureintro; right; intro hF; exact hE (hwe (noErrAt_db hfit hF))
      ileft; iframe Hn
      ipureintro; exact hn
  · -- `db` names the file `i`: the unlink, at the caller's update
    wp_apply (wp_RmFile (config.snapDirOf cfg.DataDir') go!"db" J i N R dq h q r qc Q hdbOk hdb hi hq)
      $$ [Hp Hperm Hn Hau] as %err ⟨#Hfe, Hp, Hperm, ⟨%o, %ho, HQ, Hout⟩, Herrc⟩
    · iframe; iframe #
    cases err with
    | ok ie =>
      -- a failed unlink: `nil` if it reported `ENOENT`, else the error; never under `FsNoErrOn`
      have hnF : ¬ FsNoErrOn (backendPathsOf cfg.DataDir') := fun hF => by
        have := ho.2 (noErrAt_db hfit hF); cases this
      icases Herrc with (%hc | ⟨%e, %he0, #Herr⟩)
      · cases hc
      try wp_auto
      ihave #HIs := wp_IsNE _ e he0 $$ Hospkg Herr
      wp_bind (App (App _ (Val #(GoInterface.ok ie))) (Val #ee))
      iunfold errIsNotExist at HIs
      iapply HIs $$ Hee
      inext
      try wp_auto
      by_cases hE : e = Fs.ENOENT
      · rw [decide_eq_true hE]
        try wp_auto
        iapply HΦ
        isplitr
        · iapply fmtErrorOkOrNil_nil
        iframe Hp Hperm
        isplitr
        · ipureintro; left; rfl
        iright
        iexists i, o
        iframe HQ Hout
        isplitr
        · ipureintro; exact hi
        iintro %hF
        exact absurd hF hnF
      · rw [decide_eq_false hE]
        try wp_auto
        iapply HΦ
        iframe Hfe Hp Hperm
        isplitr
        · ipureintro; right; exact hnF
        iright
        iexists i, o
        iframe HQ Hout
        isplitr
        · ipureintro; exact hi
        iintro %hF
        exact absurd hF hnF
    | nil =>
      -- the unlink done at `x`: the directory's fsync, past it
      obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
      iclear Herrc
      unfold rmFileOutN
      icases Hout with ⟨#Hlo, Hcl⟩
      ihave #Hlb : osLogLb (x + 1) $$ [Hlo]
      · isimp only [logOut, osLogged] at Hlo
        icases Hlo with ⟨-, -, -, #Hlb⟩
        iexact Hlb
      try wp_auto
      wp_apply wp_Dir (child (config.snapDirOf cfg.DataDir') go!"db") as %pd %hpd
      rw [← backendPath_child, config.dirModel_backendPathOf] at hpd
      subst pd
      by_cases hF : FsNoErrOn (backendPathsOf cfg.DataDir')
      · -- no error: open, sync (its commit bound past the unlink), close
        have hFd : FsNoErrOn (· = config.snapDirOf cfg.DataDir') := hF.mono (fun p hp => .inr hp)
        obtain ⟨Sio, hino, h1, h2, -⟩ := hF
        haveI := h1; haveI := h2
        have hino' : FsNoErrIno := ⟨Sio, hino, h1, h2, fun _ h => h.elim⟩
        wp_apply (wp_OpenDirNE (config.snapDirOf cfg.DataDir') R J dq qc hFd hsd) $$ [Hp Hperm]
          as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, Hfd⟩
        · iframe; iframe #
        subst herr
        try wp_auto
        wp_apply (wp_Fsync f fd (config.snapDirOf cfg.DataDir') (DFrac.own 1) R J .idle (x + 1))
          $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
        · iframe; iframe #
        icases He with (⟨%he, -⟩ | ⟨%he, #Hc⟩)
        · exact (he.2 hino').elim
        subst he
        try wp_auto
        wp_apply wp_String as %f1 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        try wp_auto
        wp_apply wp_Info cfg.Logger' _ _ $$ []
        · iframe #
        try wp_auto
        wp_apply os.File.Close.wp_proofDirSNE hino f fd (config.snapDirOf cfg.DataDir') J .idle $$ [Hf Hfd]
        · iframe; iframe #
        iintro -
        try wp_auto
        iapply HΦ
        isplitr
        · iapply fmtErrorOkOrNil_nil
        iframe Hp Hperm
        isplitr
        · ipureintro; left; rfl
        iright
        iexists i, some (x, s)
        iframe HQ Hlo Hcl
        isplitr
        · ipureintro; exact hi
        iintro -
        iexists x + 1
        iframe Hc
        ipureintro; exact ⟨x, s, rfl, Nat.lt_succ_self x⟩
      · -- any outcome: the commit wand is vacuous
        wp_apply (wp_OpenDir (config.snapDirOf cfg.DataDir') R J dq qc) $$ [Hp Hperm]
          as %f %err ⟨Hp, Hperm, Hr⟩
        · iframe; iframe #
        icases Hr with (⟨%fd, %herr, Hf, Hfd⟩ | ⟨%herr, #Hfe', -⟩)
        · subst herr
          try wp_auto
          wp_apply (wp_Fsync f fd (config.snapDirOf cfg.DataDir') (DFrac.own 1) R J .idle (x + 1))
            $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
          · iframe; iframe #
          icases He with (⟨%he, #Hfe', -⟩ | ⟨%he, -⟩)
          · cases e with
            | nil => exact absurd rfl he.1
            | ok ie =>
              try wp_auto
              wp_apply os.File.Close.wp_proofDirS f fd (config.snapDirOf cfg.DataDir') J .idle $$ [Hf Hfd] as %e' -
              · iframe; iframe #
              try wp_auto
              iapply HΦ
              isplitr
              · iapply fmtErrorOkOrNil_of $$ Hfe'
              iframe Hp Hperm
              isplitr
              · ipureintro; right; exact hF
              iright
              iexists i, some (x, s)
              iframe HQ Hlo Hcl
              isplitr
              · ipureintro; exact hi
              iintro %hF'
              exact absurd hF' hF
          · subst he
            try wp_auto
            wp_apply wp_String as %f1 -
            wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
            isplitr
            · ipureintro; rfl
            iintro %fsl ⟨-, -⟩
            try wp_auto
            wp_apply wp_Info cfg.Logger' _ _ $$ []
            · iframe #
            try wp_auto
            wp_apply os.File.Close.wp_proofDirS f fd (config.snapDirOf cfg.DataDir') J .idle $$ [Hf Hfd]
              as %e' ⟨#Hfe', -⟩
            · iframe; iframe #
            try wp_auto
            iapply HΦ
            iframe Hfe' Hp Hperm
            isplitr
            · ipureintro; right; exact hF
            iright
            iexists i, some (x, s)
            iframe HQ Hlo Hcl
            isplitr
            · ipureintro; exact hi
            iintro %hF'
            exact absurd hF' hF
        · obtain ⟨herr, rfl⟩ := herr
          cases err with
          | nil => exact absurd rfl herr
          | ok ie =>
            try wp_auto
            iapply HΦ
            iframe Hfe' Hp Hperm
            isplitr
            · ipureintro; right; exact hF
            iright
            iexists i, some (x, s)
            iframe HQ Hlo Hcl
            isplitr
            · ipureintro; exact hi
            iintro %hF'
            exact absurd hF' hF

end proof

end EtcdGrove
end Perennial
