/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapNewWAL.lean` (claim #34, stage 4,
2026-11-25): the metadata (`marshalWALMetadata`: `walMetaEnc nodeID cid`; until 2026-12-01 the hypothesis
`pbutil.MustMarshalMessage.specMeta`), `wal.Create` in the
fresh WAL area (`wal.Create.specSrv`: it succeeds, the WAL opened), no `SetUnsafeNoFsync`
(`cfg.UnsafeNoFsync` false), the record. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapNewWAL
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.marshalWALMetadata
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IDFrac
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateSrv
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_uber_org.zap.Logger__Panic
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapNewWAL.wp_proof
    (hMeta : marshalWALMetadata.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.specFrac (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hCreate : wal.Create.specSrv (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG)) :
    bootstrapNewWAL.spec (GF := GF) (hG := hG) := by
  intro cfg c bc dq dqc cid Hnf a Q1 Q2
  wp_start as ⟨#Hzlg, Hwp, Hus, Hc, Hcid⟩
  iunfold bootFs.walPartK at Hwp
  icases Hwp with ⟨%Hwd, Hwa, %Hgeo, %Hne⟩
  -- the area's pure facts and (AR-10 graceful rows, 2026-12-03) its persistent part, for the share `Create` gives back
  iunfold walAreaFreshFree at Hwa
  icases Hwa with ⟨%Hfa, #Hao, Hwa⟩
  ihave Hwa : walAreaFreshFree a (srvWalDirOf cfg.DataDir') $$ [Hwa]
  · iunfold walAreaFreshFree
    iframe Hwa Hao
    ipureintro; exact Hfa
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, %Hcnn⟩
  iStructNamedPrefix Hc "C"
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  try wp_auto
  -- `cl.cl.ID()`
  wp_apply (hID bc.cl' dqc cid) $$ [Hcid] as Hcid
  · iframe Hcid
  try wp_auto
  -- `marshalWALMetadata(uint64(cl.nodeID), uint64(cl.cl.ID()))`
  wp_apply (hMeta bc.nodeID' cid) as %md ⟨Hmd, -⟩
  try wp_auto
  imod ownSlice_persist md _ _ $$ Hmd with #Hmd
  -- `wal.Create(cfg.Logger, cfg.WALDir(), metadata)`
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as -
  · iframe DedicatedWALDirF; try iframe #
  rw [Hwd]
  -- (hNS H7, S1) the two updates, the caller's
  iunfold wal.createUs at Hus
  wp_apply (hCreate cfg.Logger' (srvWalDirOf cfg.DataDir') md bc.nodeID' cid a Q1 Q2 Hne) $$ [Hwa Hus]
    as %w %err ⟨%Herr, %h, ⟨%Hhw, %Hha, %Hhd⟩, Hwo, Hmi, Hpr, HQ2, Hpc⟩
  · iframe Hwa Hus; try iframe #
  subst Herr
  try wp_auto
  rw [Hnf]
  try wp_auto
  iapply HΦ
  iexists (bootstrappedWAL.mk cfg.Logger' false w null slice.nil null null)
  iframe
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitl [Hwo Hmi Hpr HQ2 Hpc]
  · iunfold wal.bootOkQ
    iexists h
    iframe HQ2
    obtain ⟨hdir, hin, hca, -⟩ := Hfa
    obtain ⟨jd, hjd, hne⟩ := Hgeo
    subst Hha
    isplitr
    · ipureintro; rfl
    isplitl [Hwo Hmi Hpr]
    · iapply wal.bootOkL_intro
      have hdw : h.dir = cfg.DedicatedWALDir' := by rw [Hwd]; exact Hhd
      have hun : IsUnder h.r h.dir := by
        rw [hin.2]
        exact Or.inr ⟨go!"wal", by simp [slashB]⟩
      iframe Hwo Hmi Hpr
      isplitr
      · ipureintro; exact Hhw
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact hdw
      ipureintro
      exact ⟨⟨jd, hjd⟩, hne, hun, Hwd⟩
    -- (AR-10 graceful rows, 2026-12-03) the area's share, from the pieces `Create` gives back
    iapply (walAreaHeld_intro h.toWalA 1 hin hca) $$ [Hpc]
    iframe Hao Hpc
  iapply typedPointsto_combine _ _ _ Hcnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

end EtcdGrove
end Perennial
