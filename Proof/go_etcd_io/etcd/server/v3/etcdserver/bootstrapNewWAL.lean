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

/-- (hNS H7, N6) `wal.Create.specSrv`'s `Q1` here: the client owns the WAL directory, so the rename hands it the fresh
WAL's fragment and the clean record. -/
private def srvQ1 (a : WalA GF) (md : List w8) (i : Nat) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(WalFs.walDiskAtI a.dir i (walDurFresh md) ∗ WalFs.walCleanI a.dir i)

/-- (hNS H7, N6) `wal.Create.specSrv`'s `Q2` here: the history handle and the area's crash token. -/
private def srvQ2 (a : WalA GF) (h : WalH GF) : IProp GF :=
  iprop(walHistH h [] true ∗ (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)))

/-- (hNS H7, N6) **`wal.Create.specSrv`'s pre from the fresh area**: the area's rows, and the two updates introduced
from owned resources, the rename's from `walAbsent` (`walAreaFreshA_iffK`), the end update from `Q1 i` and the crash
token. -/
private theorem createSrv_pre (a : WalA GF) (dir : GoString) (md : List w8) :
    walAreaFreshA a dir ⊢ walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(
        (AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜wal.ExistFalseOk o⌝ }>
            @ WalFs.walAuMask, ∅
          <{ WalFs.walDiskAtI a.dir i (walDurFresh md) ∗ WalFs.walCleanI a.dir i,
             COMM srvQ1 a md i }>) ∗
        (∀ (i : Nat) (h : WalH GF), ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = md⌝ -∗ srvQ1 a md i -∗
          notCrashed -∗ AU <{ WalFs.walDiskAtI a.dir i (walDurFresh md) }> @ WalFs.walAuMask, ∅
            <{ walHistH h [] true, COMM notCrashed ∗ srvQ2 a h }>))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  icases (walAreaFreshA_iffK a dir).1 $$ Ha with ⟨Hk, Hct, Hab⟩
  iframe Hk
  isplitl [Hab]
  · iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iunfold WalFs.walAbsent at Hab
    iunfold WalFs.walDirIs at Hab
    icases Hab with ⟨%M, %I, HM, HI, %hM⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists WalFs.incOf I a.dir, none
    isplitl [HM HI]
    · isplitl
      · iunfold WalFs.walDirIsI
        iexists M, I
        iframe HM HI
        ipureintro; exact ⟨hM, rfl⟩
      · ipureintro; exact Or.inl rfl
    isplit
    · iintro ⟨Hd, -⟩
      imod Hclose with -
      imodintro
      iunfold WalFs.walAbsent
      iunfold WalFs.walDirIs
      iunfold WalFs.walDirIsI at Hd
      icases Hd with ⟨%M', %I', HM, HI, %h1, -⟩
      iexists M', I'
      iframe HM HI
      ipureintro; exact h1
    · iintro Hpost
      imod Hclose with -
      imodintro
      unfold srvQ1
      iexact Hpost
  · iintro %i %h %hh HQ Hnc
    obtain ⟨rfl, -, -⟩ := hh
    unfold srvQ1
    icases HQ with ⟨Hd, -⟩
    iauintro
    unfold atomic_acc
    isimp only [texist_nil, tforall_nil, Std.Tele.app]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iframe Hd
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iframe
    · iintro Hh
      imod Hclose with -
      imodintro
      iframe Hnc
      unfold srvQ2
      iframe Hh Hct

theorem bootstrapNewWAL.wp_proof
    (hMeta : marshalWALMetadata.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.specFrac (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hCreate : wal.Create.specSrv (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG)) :
    bootstrapNewWAL.spec (GF := GF) (hG := hG) := by
  intro cfg c bc dq dqc cid Hnf
  wp_start as ⟨#Hzlg, Hwp, Hc, Hcid⟩
  iunfold bootFs.walPart at Hwp
  icases Hwp with ⟨%Hwd, %a, Hwa, %Hgeo⟩
  icases walAreaFreshA_facts a _ $$ Hwa with ⟨%Hfa, Hwa⟩
  -- (AR-10 graceful rows, 2026-12-03) the area's persistent part, for the share `Create` gives back
  icases walAreaFreshA_ok a _ $$ Hwa with ⟨#Hao, Hwa⟩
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
  -- (hNS H7, N6) the two updates, from the area's disk fragment and crash token
  icases createSrv_pre a _ (walMetaEnc bc.nodeID' cid) $$ Hwa with ⟨Hwa, Hus⟩
  wp_apply (hCreate cfg.Logger' (srvWalDirOf cfg.DataDir') md bc.nodeID' cid a
      (srvQ1 a (walMetaEnc bc.nodeID' cid)) (srvQ2 a)) $$ [Hwa Hus]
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
  · iapply wal.bootOk_intro
    iexists h
    rw [Hwd]
    unfold srvQ2
    icases HQ2 with ⟨Hhh, Hct⟩
    ihave Ho : walOpenedH h (srvWalDirOf cfg.DataDir') bc.nodeID' cid walFresh [] true $$ [Hwo Hhh Hmi]
    · unfold walOpenedH
      iframe Hwo Hhh Hmi
      ipureintro; exact ⟨rfl, Hhd⟩
    iframe Ho Hpr
    obtain ⟨hdir, hin, hca, -⟩ := Hfa
    obtain ⟨jd, hjd, hne⟩ := Hgeo
    subst Hha
    isplitr
    · ipureintro; exact Hhw
    isplitl [Hct]
    · iexact Hct
    isplitr
    · ipureintro
      refine ⟨⟨jd, hjd⟩, hne, ?_, rfl⟩
      rw [hin.2]
      exact Or.inr ⟨go!"wal", by simp [slashB]⟩
    -- (AR-10 graceful rows, 2026-12-03) the area's share, from the pieces `Create` gives back
    iexists 1
    iapply (walAreaHeld_intro h.toWalA 1 hin hca) $$ [Hpc]
    iframe Hao Hpc
  iapply typedPointsto_combine _ _ _ Hcnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

end EtcdGrove
end Perennial
