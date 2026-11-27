/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/OpenSnapshotBackend.lean` (D22 S-f, 2026-10-19).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__DBFilePath
public import Spec.fmt.Errorf
public import Spec.os.Rename
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__SnapDir
public import Spec.go_etcd_io.etcd.server.v3.storage.syncSnapDir
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
-- (wal-link L2, T1) the only opener of the sealed take token
import all Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `ServerConfig`'s `TypeRepr` from its `TypeAssumptions` (as `InvServer.lean`'s): the struct's
`IntoValTyped` is built from those of its fields, some of axiomatized types. -/
instance (priority := high) osb_serverConfig_typeRepr :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
instance (priority := high) osb_serverConfig_typeRepr_u :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.underlying
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)

theorem storage.OpenSnapshotBackend.wp_proof
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_DBFilePath : snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG))
    (wp_Errorf : EtcdGrove.fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_OpenBackend : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (wp_SnapDir : config.ServerConfig.SnapDir.spec (GF := GF) (hG := hG))
    (wp_syncSnapDir : storage.syncSnapDir.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG)) :
    storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg ss sn mp hk dq dq' md P D W Pk K γo R' hdd
  wp_start as ⟨#Hss, Hmdp, Hsm, Hhd, Hpo, Hpre⟩
  iunfold snapHeld at Hhd
  icases Hhd with ⟨Hf, HR'⟩
  ihave #Hraftpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_GetIndex $$ [$Hraftpb $Hsm] as Hsm
  wp_apply wp_DBFilePath $$ [$Hss $Hf] as %p %err ⟨Hf, Hp⟩
  icases Hp with (%Hp | ⟨%Herr, Hok⟩)
  · obtain ⟨rfl, rfl⟩ := Hp
    wp_auto
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamed Hcf
    wp_apply (wp_BackendPath _ _ _ hdd) $$ [$DataDir] as -
    -- (S5) the rename, with no error: the file at the backend path, the snapshot's name free
    have hpar := snap.snapDBPath_parent cfg.DataDir' md.Index'
    wp_apply (wp_Rename _ _ _ _ hpar) $$ [$Hf $Hpo] as %err2 ⟨%Hr, Hf, Hfree⟩
    subst Hr
    wp_auto
    -- (pr-nocrash etcd#22518) `cfg.SnapDir()`, the directory of both names, synced: no error
    wp_apply (wp_SnapDir _ _ _ hdd) $$ [$DataDir] as -
    try wp_auto
    have hsync := wp_syncSnapDir (config.snapDirOf cfg.DataDir') (snap.snapDBName md.Index')
      (snap.snapDBName_nameOk _)
    rw [show Fs.child (config.snapDirOf cfg.DataDir') (snap.snapDBName md.Index') =
      snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index' from rfl] at hsync
    wp_apply hsync $$ [Hfree] as %err3 ⟨%He3, -⟩
    · iframe #; iexact Hfree
    subst He3
    wp_auto
    -- `cfg.Logger.Info(...)`: the logger is `openPre`'s (not nil)
    iunfold storage.openPre at Hpre
    icases Hpre with ⟨%Hc, #Hzl, Hg, #Hh, Hmk, %Hvoff⟩
    ihave %Hlnn := zapLoggerOk_ne_null _ $$ Hzl
    rw [decide_eq_false Hlnn]
    wp_auto
    ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    wp_apply wp_String _ _ $$ [$Hzap] as %f0 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply wp_Info cfg.Logger' _ _ $$ [$Hzap $Hzl]
    try wp_auto
    ihave Hpre : storage.openPre cfg
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P D W Pk K $$ [Hg Hmk]
    · iunfold storage.openPre
      iframe Hzl Hg Hh Hmk
      isplitr
      · ipureintro; exact Hc
      ipureintro; exact Hvoff
    ihave Hf := backend.fileAt_fileHolds _ _ $$ Hf
    wp_apply wp_OpenBackend cfg _ P D W Pk K $$ [$Hpkg $Hf $Hpre] as %b %γ ⟨Hnew, #Hhka, #Hbf, Hpo⟩
    iapply HΦ
    iframe Hmdp Hsm
    ileft
    isplitr
    · ipureintro; rfl
    iexists b, γ
    iframe Hnew Hhka Hpo Hbf HR'
    ipureintro; rfl
  · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr.1
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply wp_Errorf $$ [$Hfmt $Hsl Hok] as %e -
    · fmt_args_intro
      isplitl [Hok]
      · iapply fmt.argOkAt_of_fmtErrorOkOrNil
        isplitr
        · ipureintro; decide
        · iapply fmtErrorOkOrNil_of $$ Hok
      · itrivial
    iapply HΦ
    iframe Hmdp Hsm
    iright
    iframe Hpo
    isplitr
    · ipureintro
      exact ⟨nofun, rfl, fun h => Herr.2 h.1⟩
    iunfold snapHeld; iframe Hf HR'

end proof

end EtcdGrove
end Perennial
