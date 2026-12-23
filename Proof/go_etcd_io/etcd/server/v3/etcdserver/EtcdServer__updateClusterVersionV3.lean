/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__updateClusterVersionV3.lean` (`server.go`), over its body
(#102 item 11, 2026-12-22): the log line (`s.cluster.Version()` read twice, `membership.verKept`), the request
`ClusterVersionSetRequest{Ver: ver}`, `s.raftRequest` with the monitors' permission (as `publishV3`'s), and the log lines of
its outcome. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__updateClusterVersionV3
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.errors.Is
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.context.LibKeys
public import Proof.context.LibKeysChain
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- `uint64` is not an interface type (the version's proposal). -/
instance notInterface_uint64_updateClusterVersion [GooseExts] : go.NotInterface go.uint64 :=
  ⟨by unfold go.uint64; trivial⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- `&pb.InternalRaftRequest{ClusterVersionSet: r}` for `r` holding `ver`. -/
def irrClusterVersion (ver : GoString) : apply.IRRModel :=
  { apply.irrEmpty with clusterVersionSet := some ver }

/-- `updateClusterVersionV3`'s request is a monitor's (`monitorReq`), of a version that parses and is not above the
server's. -/
theorem monitorReq_irrClusterVersion (lid : w64) (ver : GoString) (hv : apply.semverValid ver)
    (hm : apply.semverAtMostServer ver) : monitorReq lid (irrClusterVersion ver) := by
  unfold monitorReq irrClusterVersion
  refine ⟨⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · simp [apply.needAdminPermission, apply.irrEmpty]
  · simp [apply.noSideEffect, apply.irrEmpty]
  · simp [apply.dispatchKind]
  · intro v h; simp only [Option.some.injEq] at h; rw [← h]; exact hv
  · intro a h; simp [apply.irrEmpty] at h
  · intro v h; simp only [Option.some.injEq] at h; rw [← h]; exact hm

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- An `errors.New` variable holds a pointer error (a target `errors.Is` takes). -/
private theorem errorsNewVar_ptr (X msg : GoString) :
    EtcdGrove.errorsNewVar (GF := GF) X msg ⊢
      ∃ e : GoInterfaceOk, globalAddr X ↦□ GoInterface.ok e ∗ ⌜ptrTarget (GoInterface.ok e)⌝ := by
  iintro #Hv
  iunfold EtcdGrove.errorsNewVar at Hv
  icases Hv with ⟨%x, #Hx, -⟩
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  iframe Hx
  ipureintro
  intro tii h
  cases h
  exact _root_.Perennial.errors.newVar_isPointerError x

/-- `errors.Is(err, target)` of an error `errors.Is` can take and a pointer target: some boolean. -/
private theorem wp_Is_any (hIs : errors.Is.spec (GF := GF) (hG := hG)) (err target : GoInterface)
    (hpt : ptrTarget target) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ applyErrIs err }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #target))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ ⟨#Hpk, #Hae⟩ HΦ
  ihave #HT := applyErrIs_tree _ $$ Hae
  ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %target
  wp_apply hIs S M err target hpt (HS.2 hpt) $$ [] as %b -
  · iframe #; ipureintro; exact HS.1
  iapply HΦ; itrivial

set_option maxRecDepth 8000 in
theorem EtcdServer.updateClusterVersionV3.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hVer : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hVStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hCl : version.Cluster.spec (GF := GF) (hG := hG))
    (hRT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.updateClusterVersionV3.spec (GF := GF) (hG := hG) := by
  intro on s ver E ρ γr
  wp_start as ⟨%Hon, %Hver, Hperm, #Hrd, #Hrvk, HT, Hid⟩
  have HT1 : 1 < threadBound GF := threadBound_gt (GF := GF)
  ihave #HrP := srvRevokeBuilt_raftPool s E $$ Hrvk
  ihave ⟨G1, HT⟩ := (threadTokFrom_succ 1 HT1).1 $$ HT
  subst Hon
  iunfold srvMonitorPermitM at Hperm
  icases Hperm with ⟨#Hreq, #HlgOk, ⟨%lid, -, #Hprop⟩⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlgf, #Hlgok⟩
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%vd, #Hvd⟩
  iunfold srvReadFieldsAtM at Hvd
  icases Hvd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%log₀, #Hlb, -⟩, -, -, -, -, -, -, -,
    -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, #Hcbg⟩⟩
  ihave #Hreq' := (isServerReqM_split ρ.kv.au s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, #Hisc, -⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hverp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hsemp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hcfgp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Herrp : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hmemp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HNV, -⟩
  ihave #HvSt := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped)
    (m := go!"etcdserver: server stopped")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
  ihave ⟨%eSt, #HeSt, %HptSt⟩ := errorsNewVar_ptr _ _ $$ HvSt
  wp_auto_lc 2
  -- `lg := s.Logger()`, with a slot of `lgMu`'s pool
  imod raftPool_borrowL (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 G1] with ⟨Hlr, Hloan⟩
  · iframe Hlc1 G1; iexact HrP
  wp_apply hLg s l $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  iapply fupd_wp
  imod raftLoanL_giveBack (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hlr] with G1
  · iframe
  ihave HT := (threadTokFrom_succ 1 HT1).2 $$ [G1 HT]
  · iframe
  imod srvRevokeBuilt_tokBorrow s E HT1 $$ [Hlc2 HT] with ⟨⟨Hlt, HRD⟩, Hln⟩
  · iframe Hlc2 HT; iexact Hrvk
  imodintro
  (try wp_auto)
  ipersist s
  ipersist ver
  ipersist lg
  wp_apply (hVer vq.cluster none) $$ [] as %v1 ⟨-, -, -, #Hk⟩
  · iframe #; iunfold membership.rcVerTok; itrivial
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝))) $$ []
  · by_cases hv1 : v1 = null
    · rw [decide_eq_true hv1]
      wp_auto
      wp_apply hCl ver as %cs -
      wp_apply hZS as %f0 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply hInfo l _ _ $$ []
      · iframe #
      ipureintro; rfl
    · rw [decide_eq_false hv1]
      wp_auto
      iunfold membership.verKept at Hk
      icases Hk with (%hk | ⟨%γcv, #Hkt⟩)
      · exact absurd hk hv1
      wp_apply (hVer vq.cluster (some (γcv, true))) $$ [] as %v2 ⟨Hv2, -, %Hr2, -⟩
      · iframe #
      have hv2 : v2 ≠ null := fun h => by have := (Hr2 γcv true rfl).1 h; cases this
      icases Hv2 with (%h2 | ⟨-, %x2, #Hx2, -⟩)
      · exact absurd h2 hv2
      wp_apply hVStr v2 _ x2 $$ [] as -
      · iframe #
      wp_apply hCl as %cs1 -
      wp_apply hZS as %f0 -
      wp_apply hCl ver as %cs2 -
      wp_apply hZS as %f1 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply hInfo l _ _ $$ []
      · iframe #
      ipureintro; rfl
  iintro %bv %hbv
  subst hbv
  wp_auto
  -- the request `membershippb.ClusterVersionSetRequest{Ver: ver}`, read-only
  ihave ⟨Hrq, %Hrqnn⟩ := typedPointsto_not_null_dup _ _ _ $$ req
  iStructNamedSuffix Hrq "R"
  ipersist VerR
  ipersist unknownFieldsR
  ihave #HufR := apply.ufRoIs_of_eq_nil go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest _ _ rfl $$ unknownFieldsR
  iclear unknownFieldsR
  ihave #Hcvs : apply.clusterVersionSetIs req_ptr ver $$ []
  · iunfold apply.clusterVersionSetIs
    iframe VerR
    ipureintro; exact Hrqnn
  -- `ctx, cancel := context.WithTimeout(s.ctx, s.Cfg.ReqTimeout())`, a child of `Background()`
  wp_apply hRT _ vq.electionTicks vq.tickMs $$ [] as %d -
  · iframe #
  wp_apply context.wp_WithTimeout ctx cd d $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, #Hcf⟩
  · iframe #
  ihave #Hcbg' := ctxValueFrom_trans' _ _ _ $$ [Hcbg Hcf]
  · iframe Hcbg Hcf
  ihave #Hlib := context.libCtxOk_bgFrom cctx $$ [Hctxp Hcbg']
  · iframe Hctxp Hcbg'
  ihave #Hspan := spanCtxOk_bgFrom' cctx $$ [Hctxp Hcbg']
  · iframe Hctxp Hcbg'
  ihave #Hst := startTimeOk_of_bgFrom cctx $$ [Hctxp Hcbg']
  · iframe Hctxp Hcbg'
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk cctx $$ Hlib
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok cctx) tok) $$ []
  · iintro !> -; iexact Htk
  (try wp_auto)
  -- `&pb.InternalRaftRequest{ClusterVersionSet: &req}`, every field but `Header` read-only
  ihave ⟨Hirr, %Hirrn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$a1»
  iStructNamed Hirr
  ipersist ID
  ipersist Range
  ipersist Put
  ipersist DeleteRange
  ipersist Txn
  ipersist Compaction
  ipersist LeaseGrant
  ipersist LeaseRevoke
  ipersist Alarm
  ipersist LeaseCheckpoint
  ipersist LeaseRevokeClaim
  ipersist LeasePrimary
  ipersist AuthEnable
  ipersist AuthDisable
  ipersist AuthStatus
  ipersist Authenticate
  ipersist AuthUserAdd
  ipersist AuthUserDelete
  ipersist AuthUserGet
  ipersist AuthUserChangePassword
  ipersist AuthUserGrantRole
  ipersist AuthUserRevokeRole
  ipersist AuthUserList
  ipersist AuthRoleList
  ipersist AuthRoleAdd
  ipersist AuthRoleDelete
  ipersist AuthRoleGet
  ipersist AuthRoleGrantPermission
  ipersist AuthRoleRevokePermission
  ipersist ClusterVersionSet
  ipersist ClusterMemberAttrSet
  ipersist DowngradeInfoSet
  ipersist DowngradeVersionTest
  ipersist unknownFields
  ihave #Hpu0 := apply.ufRoIs_of_eq_nil go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrClusterVersion ver) $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [irrClusterVersion, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [irrClusterVersion, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
    isplitr
    · iexact Hpu0
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
    iexists _; iframe #; try (ipureintro; simp)
  -- `s.raftRequest(ctx, …)`, with the monitors' permission for the request
  wp_apply hRR s E ρ cctx { cd with Deadline := some dl, PDone := iprop(True), Done_gn := γc } tok «$a1_ptr» (irrClusterVersion ver)
      (fun _ _ => iprop(True)) iprop(True) log₀ rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hlt HRD Hid Header]
    as %resp %err ⟨Hlt, HRD, Hout⟩
  · iframe; iframe #
    isplit
    · itrivial
    iapply reqPropOkMC_intro
    iapply Hprop
    ipureintro; exact monitorReq_irrClusterVersion lid ver Hver.1 Hver.2
  ihave #Hae : applyErrIs err $$ [Hout]
  · icases Hout with (⟨%hn, -⟩ | ⟨-, #Hae, -⟩)
    · rw [hn]; iapply applyErrIs_nil
    · iexact Hae
  (try wp_auto)
  wp_apply Hcancel
  iapply fupd_wp
  imod srvRevokeTokLoan_giveBack s E $$ [Hln Hlt HRD] with HT
  · iframe
  imodintro
  (try wp_auto)
  -- the outcome's log line
  wp_apply (wp_Is_any hIs err GoInterface.nil (by intro tii h; cases h)) $$ [] as %b1 -
  · iframe #
  cases b1 with
  | true =>
    (try wp_auto)
    wp_apply hCl ver as %cs -
    wp_apply hZS as %f0 -
    wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    wp_auto
    wp_apply hInfo l _ _ $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe HT
  | false =>
    (try wp_auto)
    wp_apply (wp_Is_any hIs err (GoInterface.ok eSt) HptSt) $$ [] as %b2 -
    · iframe #
    cases b2 with
    | true =>
      (try wp_auto)
      wp_apply hZE as %f0 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply hWarn l _ _ $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe HT
    | false =>
      (try wp_auto)
      wp_apply hZE as %f0 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply hWarn l _ _ $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe HT

end proof

end EtcdGrove
end Perennial
