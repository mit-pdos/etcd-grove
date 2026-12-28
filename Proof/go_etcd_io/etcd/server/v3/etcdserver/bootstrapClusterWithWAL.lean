/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapClusterWithWAL.lean` (bootstrap restart S3,
2026-11-30): `IsDirWriteable(cfg.MemberDir())` at the program's file-extension instances (its error wrapped
by `fmt.Errorf`), `ShouldDiscover()`'s warning, `NewCluster` with `WithMaxLearners`' option (an owned
cluster, no members), `Members()` of the owned cluster (`Members.specOwned`) into
`ValidateMaxLearnerConfig`, its error returned, else `SetID` of the WAL metadata's ids and the record.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterWithWAL
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__MemberDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ShouldDiscover
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.fmt.Errorf
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.WithMaxLearners
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersOwned
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ValidateMaxLearnerConfig
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetID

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

/-- `bootstrapClusterWithWAL.wp_proofRun` for any predicate of the error (p2-su-err). -/
theorem bootstrapClusterWithWAL.wp_proofRunErr (E : GoInterface → IProp GF) (Er : GoInterface → IProp GF) [hA : ErrAny Er] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF)
    (hMD : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hIDW : runProbeErr E cfg Q)
    (hWrap : bootstrapClusterWithWAL.wrapErr E Er (GF := GF) (hG := hG))
    (hSD : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hWML : membership.WithMaxLearners.spec (GF := GF) (hG := hG))
    (hNC : membership.NewCluster.spec (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.specOwned (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.specErr Er (GF := GF) (hG := hG))
    (hSetID : membership.RaftCluster.SetID.spec (GF := GF) (hG := hG)) :
    clusterWithRunErr Er cfg Q := by
  intro mp dqm mt
  wp_start as ⟨%Hp, #Hzlg, Hpr, Hm⟩
  obtain ⟨hdl, hwd⟩ := Hp
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  try wp_auto
  -- `fileutil.IsDirWriteable(cfg.MemberDir())`
  wp_apply (hMD cfg_ptr DFrac.discard cfg.DataDir' hdl) as #HDD
  · iframe DataDirF
  wp_apply hIDW $$ [Hpr] as %err ⟨Hfe, Hrun⟩
  · iframe Hpr; try iframe #
  rcases err with ei | _
  · -- `return nil, fmt.Errorf("cannot write to member directory: %w", err)`
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    ihave Hfe := errOrNil_ne E (GoInterface.ok ei) (by simp) $$ Hfe
    wp_apply (hWrap _ ei) $$ [Hsl2 Hfe] as %ee Hee
    · iframe Hsl2 Hfe; try iframe #
    try wp_auto
    iapply HΦ
    iframe Hm
    ileft
    iexact Hee
  icases Hrun with (%Hbad | Hpr)
  · exact False.elim (Hbad rfl)
  try wp_auto
  -- `if cfg.ShouldDiscover() { cfg.Logger.Warn(...) }`
  wp_apply (hSD cfg_ptr cfg) $$ [] as %sd -
  · iframe #
  cases sd
  rotate_left
  focus
    try wp_auto
    wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd) as #HWD
    · iframe DedicatedWALDirF
    wp_apply hStr as %f0 -
    try (· iframe #)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply hWarn
    try (· iframe #)
  all_goals
    try wp_auto
    -- `cl := membership.NewCluster(cfg.Logger, membership.WithMaxLearners(cfg.MaxLearners))`
    wp_apply hWML cfg.MaxLearners' $$ [] as %f #Hf
    try (· iframe #)
    wp_apply wp_slice_literal (V := GoFunc)
    isplitr
    · ipureintro; rfl
    iintro %osl ⟨Hosl, -⟩
    imod ownSlice_persist $$ Hosl with #Hosl
    wp_apply (hNC cfg.Logger' _ f cfg.MaxLearners') $$ [] as %c ⟨%Hcnn, Hcl⟩
    · iframe #
    try wp_auto
    iunfold membership.clusterOwned at Hcl
    icases Hcl with ⟨%lgc, %rp, %dp, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
      Hrmm, Hdg, Hdgv, Hml, Hvc⟩
    -- `membership.ValidateMaxLearnerConfig(cfg.MaxLearners, cl.Members(), false)`
    wp_apply (hMembers c 1 ∅ ∅ (by simp [GMap.map_size_empty])) $$ [$Hmpkg $Hmu $Hmem0]
      as %sl ⟨Hmu, Hmem0, %ls, Hls⟩
    try wp_auto
    wp_apply (hVMLC _ sl ls _) $$ [$Hmpkg $Hls] as %verr ⟨-, Hev⟩
    try wp_auto
    rcases verr with vi | _
    · -- `return nil, err`
      try wp_auto
      iapply HΦ
      iframe Hm
      ileft
      iapply errOrNil_ne Er _ (by simp) $$ Hev
    -- `cl.SetID(meta.nodeID, meta.clusterID)`
    try wp_auto
    icases typedPointsto_not_null_dup _ _ _ $$ Hm with ⟨Hm, %Hmnn⟩
    iStructNamedPrefix Hm "T"
    try wp_auto
    icases membership.memAt_open c 1 ∅ _ $$ Hmem0 with ⟨%mpp, Hmf, Hmp, Hmems, Hmcl⟩
    wp_apply (hSetID c mt.nodeID' mt.clusterID' (W64 0) (W64 0) (DFrac.own 1) (DFrac.own 1)
        (DFrac.own 1) (DFrac.own 1) mpp rp ∅ ∅)
      $$ [$Hmpkg $Hlid $Hcid $Hmf $Hmp $Hrm $Hrmm] as ⟨Hlid, Hcid, Hmf, Hmp, Hrm, Hrmm⟩
    ihave Hmem0 := Hmcl $$ Hmf Hmp Hmems
    try wp_auto
    ihave Hm : (mp ↦{dqm} mt : IProp GF) $$ [TnodeID TclusterID]
    · iapply typedPointsto_combine _ _ _ Hmnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe Hm
    iright
    isplitr
    · ipureintro; rfl
    iframe Hpr
    iexists bootstrappedCluster.mk slice.nil c mt.nodeID'
    iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iunfold clusterBuiltR
    iexists ∅, lgc, rp, dp
    isplitr
    · ipureintro; exact Hcnn
    iframe
    iframe #

theorem bootstrapClusterWithWAL.wp_proofRun (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF)
    (hMD : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hIDW : runProbe cfg Q)
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (hSD : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hWML : membership.WithMaxLearners.spec (GF := GF) (hG := hG))
    (hNC : membership.NewCluster.spec (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.specOwned (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.spec (GF := GF) (hG := hG))
    (hSetID : membership.RaftCluster.SetID.spec (GF := GF) (hG := hG)) :
    clusterWithRun cfg Q :=
  bootstrapClusterWithWAL.wp_proofRunErr fmtErrorOk errNe cfg Q hMD hIDW (by
      intro args_sl inner
      iintro %Φ ⟨#Hpk, Hsl, #Hin⟩ HΦ
      wp_apply hErrorf _ _ _ _ $$ [$Hsl] as %ee -
      · iframe #
        fmt_args_intro
        isplitl
        · iapply fmt.argOkAt_of_fmtErrorOkOrNil
          isplitr
          · ipureintro; decide
          · rw [← errOrNil_fmtErrorOk]
            iapply errOrNil_of $$ Hin
        · itrivial
      iapply HΦ
      ipureintro; intro h; cases h) hSD hWALDir hStr hWarn hWML hNC hMembers (membership.ValidateMaxLearnerConfig.specErr_errNe hVMLC) hSetID

theorem bootstrapClusterWithWAL.wp_proof
    (hMD : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (hIDW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (hSD : config.ServerConfig.ShouldDiscover.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hWML : membership.WithMaxLearners.spec (GF := GF) (hG := hG))
    (hNC : membership.NewCluster.spec (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.specOwned (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.spec (GF := GF) (hG := hG))
    (hSetID : membership.RaftCluster.SetID.spec (GF := GF) (hG := hG)) :
    bootstrapClusterWithWAL.spec (GF := GF) (hG := hG) := by
  intro cfg
  refine bootstrapClusterWithWAL.wp_proofRun cfg _ hMD ?_ hErrorf hSD hWALDir hStr hWarn hWML hNC hMembers hVMLC hSetID
  unfold runProbe
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [bootFs.memberProbe, backend.onFs_none hfs]
    iintro %Φ ⟨-, Hpr⟩ -
    iexfalso; iexact Hpr
  simp only [bootFs.memberProbe, backend.onFs_some hfs]
  iintro %Φ ⟨#Hpkg, Hpr⟩ HΦ
  icases Hpr with ⟨%R, %J, %dq, %hJ, %qc, ⟨%hlen, %hnone⟩, #Hinv, #Hsh, Hpath, Hperm, Hn⟩
  icases (Fs.osNames_join J (.only [go!".touch"]) _ _ hJ (Qp.half_add_half 1)).2 $$ Hn
    with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) (hG := hG) J (.only [go!".touch"]) (1 : Qp).half (touchOk J)
  ihave Hte : WalFs.tmpEnt (GF := GF) (hJ.cur !! go!".touch") $$ []
  · rw [hnone]; unfold WalFs.tmpEnt; iempintro
  iapply (@hIDW Sx okx hasx (path.joinModel [cfg.DataDir', go!"member"]) R J dq (.only [go!".touch"])
      (1 : Qp).half (1 : Qp).half qc hJ
      (fun h' => Fs.osNames J (.only [go!".touch"]) (DFrac.own (1 : Qp).half) h') hlen
      (by simp [Fs.NameSet.Mem]) (Qp.half_add_half 1))
    $$ [Hpath Hperm Hq Hr Hte]
  · iframe Hpath Hperm Hq Hr Hte; iframe #
  inext
  iintro %err ⟨#Hfe, Hpath, Hperm, %hJ', Hq, Hr, -, %Hok2⟩
  iapply HΦ
  iframe Hfe
  by_cases he : err = GoInterface.nil
  · iright
    iexists R, J, dq, hJ', qc
    iframe Hpath Hperm
    iframe #
    isplitr
    · ipureintro; exact ⟨hlen, Hok2.1 he⟩
    iapply (Fs.osNames_join J (.only [go!".touch"]) _ _ hJ' (Qp.half_add_half 1)).1
    iframe
  · ileft; ipureintro; exact he

end proof

end EtcdGrove
end Perennial
