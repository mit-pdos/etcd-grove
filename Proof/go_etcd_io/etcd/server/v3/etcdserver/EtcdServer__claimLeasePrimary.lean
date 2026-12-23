/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__claimLeasePrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): a `context.WithTimeout` child of `s.ctx`
(`srvLeadCheckOk`), the deferred `cancel`, the member id, the request's allocation, then `raftRequest`,
the claim proposed through `reqPropOk`'s lease-primary form with auth off and `reqPropOkOn`'s non-write
form with auth on (`primaryPropOk`, ledger 2026-12-07), and its error logged. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__claimLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.context.LibKeysChain
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

set_option maxHeartbeats 2000000 in
theorem EtcdServer.claimLeasePrimary.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.claimLeasePrimary.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr id
  wp_start as ⟨#Hq, #Hr, #Hid, #Hseen, Hltr, HRD, #Hidc, Hlgr⟩
  ihave ⟨%et, %tm, #Het, #Htm⟩ := isServerReqM_cfgTicks _ _ _ _ $$ Hq
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgok, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, #Hcbg⟩⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, #Hcf⟩
  · iframe #
  ihave #Hcbg' := ctxValueFrom_trans' _ _ _ $$ [Hcbg Hcf]
  · iframe Hcbg Hcf
  ihave #Hlib := context.libCtxOk_bgFrom cctx $$ [Pctx Hcbg']
  · iframe Pctx Hcbg'
  ihave #Hspan := spanCtxOk_bgFrom' cctx $$ [Pctx Hcbg']
  · iframe Pctx Hcbg'
  ihave #Hst := startTimeOk_of_bgFrom cctx $$ [Pctx Hcbg']
  · iframe Pctx Hcbg'
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk cctx $$ Hlib
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok cctx) tok) $$ []
  · iintro !> -; iexact Htk
  (try wp_auto)
  wp_apply (hM s id) $$ []
  · iframe #
  (try wp_auto)
  -- `&pb.InternalRaftRequest{LeasePrimary: &pb.LeasePrimaryRequest{MemberId: id}}`, read-only but for
  -- its header
  ihave ⟨Hv0, %Hv0nn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v0»
  iStructNamedSuffix Hv0 "A"
  ipersist MemberIdA
  ipersist unknownFieldsA
  ihave #HpuA := apply.ufRoIs_of_eq_nil go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest _ _ rfl $$ unknownFieldsA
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
  let rq : apply.IRRModel := { apply.irrEmpty with leasePrimary := some id }
  have Hk : apply.dispatchKind rq = .leasePrimary := by
    simp [rq, apply.dispatchKind, apply.irrEmpty]
  ihave #Hstamp : primaryStamp ρ.raft.raft.cl rq $$ []
  · unfold primaryStamp
    rw [if_pos Hk, show rq.leasePrimary = some id from rfl]
    dsimp only
    split
    · itrivial
    · next hn => iapply Hseen; ipureintro; exact hn
  have hprim : primaryPropOk rq :=
    ⟨Hk, by simp [rq, apply.needAdminPermission, apply.irrEmpty],
      by simp [rq, apply.noSideEffect, apply.irrEmpty]⟩
  have Hshape : ∀ lm, rqShape lm rq := fun lm =>
    ⟨fun on => ⟨by rw [Hk]; decide, by rw [Hk]; intro h; cases h⟩,
      fun log _ => by unfold apply.rqOk; rw [Hk]; exact hprim⟩
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» rq $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [rq, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leasePrimaryIs]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [rq, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leasePrimaryIs]
    isplitr
    · iexact Hpu0
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
    iexists _; iframe #; try (ipureintro; first | exact Hv0nn | simp)
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HF0
  ihave #HF : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HF0
  imod Hidc with Hc
  -- `s.raftRequest(ctx, …)`: the claim, no KV effect, its result trivial
  wp_apply hRR s E ρ cctx { cd with Deadline := some dl, PDone := iprop(True), Done_gn := γc } tok «$a1_ptr» rq
      (fun _ _ => iprop(True)) iprop(True) [] rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hltr HRD Hc Header]
    as %resp %err ⟨Hltr, HRD, -⟩
  · iframe # Hltr HRD Hc
    isplitr
    · isplit
      · itrivial
      iapply reqPropOkMC_intro
      cases hon : ρ.kv.au
      · iunfold reqPropOkM
        try dsimp only
        iframe Hstamp
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hk]; intro hk; cases hk)
        iexists (fun _ => iprop(True))
        isplitl
        · iunfold reqPropOk
          iright; iright; iright; ileft
          ipureintro; exact ⟨hprim, Hshape _, rfl⟩
        ipureintro; rfl
      · iunfold reqPropOkM
        try dsimp only
        iframe Hstamp
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hk]; intro hk; cases hk)
        iintro %hm
        iunfold reqPropOkOn
        ileft
        ipureintro
        exact ⟨Or.inr hprim, primaryPropOk_nonwrite _ hprim, Hshape .none, rfl⟩
    iexists _; iexact Header
  (try wp_auto)
  by_cases he : err = GoInterface.nil
  · subst he
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hltr HRD Hlgr
  · -- `s.Logger().Warn("failed to claim the lessor's primacy", zap.Error(err))`
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    wp_apply hZE as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hLg s _ $$ [Hlgr] as ⟨-, Hlgr⟩
    · iframe #; iframe Hlgr
    (try wp_auto)
    wp_apply hWarn _ $$ []
    · iframe #
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hltr HRD Hlgr

end proof

end EtcdGrove
end Perennial
