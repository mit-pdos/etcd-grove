/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseRevoke.lean`. Lean-first (no
Rocq counterpart); the lease-expiry plan's X6 (2026-11-04), `EtcdServer.LeaseGrant`'s proof mirrored.
Its callees: the span's (`Tracer.Start`, `WithAttributes`, `Int64`, the request's `GetID`),
`requireAuthInfo` (`nil` with auth off) and `raftRequest` (the revocation proposed through
`reqPropOk`'s revocation form, its answer `revokeAnsM`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseRevoke
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__requireAuthInfo
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__GetID
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.attribute.Int64
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem EtcdServer.LeaseRevoke.wp_proof
    (hAuth : EtcdServer.requireAuthInfo.specC (GF := GF) (hG := hG))
    (hRR0 : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hID : LeaseRevokeRequest.GetID.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hI64 : «attribute».Int64.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseRevoke.spec (GF := GF) (hG := hG) := by
  intro s E ρ ctx cd tok r id Q n
  have hRR := hRR0 s E ρ
  wp_start as ⟨%hlm, #Hsrv, #Hau, #Hn, Hlt, Hrd, #Hcred, #Hctx, #Hlib, #HtokC, #Hdis, #Hspc, #Hst, #Hreq, Hperm⟩
  iunfold leaseRevokeReqRO at Hreq
  icases Hreq with ⟨%hr, #HID, #HLU⟩
  ihave #HLU0 := HLU
  icases HLU0 with ⟨%ulu, #HLU0⟩
  ihave #HLUf := apply.ufRoIs_intro _ _ _ $$ HLU0
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  (try wp_auto)
  wp_apply hID r id _ $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply hI64 as %kv1 -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨-, -⟩
  (try wp_auto)
  wp_apply hWA as %opt -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨-, -⟩
  (try wp_auto)
  wp_apply (traceutil.Tracer.Start.spec_txn hTS) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, #Hmd1, #Hsp, #Hspw, #Hst1, #Hlibw, -⟩
  · iframe #; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hstc1 := Hst1 $$ Hst
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  -- (sweep repairs 1, B2) the request context's start time, kept by `Start`
  ihave #Hstc1 := Hst1 $$ Hst
  ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
  iunfold trace.isSpanRaw at HspR
  icases HspR with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
  -- `requireAuthInfo`: `nil` with auth off; with auth on, its error is returned
  ihave #HtokE := auth.ctxToken_transfer_gate ρ.kv.au ctx ctx1 tok $$ [$Hmd1 $HtokC]
  wp_apply hAuth s E ctx1 _ n tok ρ.kv.au $$ [Hrd] as %aerr ⟨Hrd, #HaeC, #Hfrom, -⟩
  · iframe #; iframe Hrd
  ihave #Hae := authedOutB_of_C s E.authMode n _ aerr $$ HaeC
  (try wp_auto)
  rcases aerr with ae | _
  · -- refused
    (try wp_auto)
    wp_apply HEnd
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hrd
    iright
    iunfold authedOutB at Hae
    icases Hae with ⟨#HaE, -⟩
    iframe HaE
    ipureintro; exact ⟨rfl, by intro h; cases h⟩
  ihave #Hfr := Hfrom $$ %rfl
  (try wp_auto)
  -- `&pb.InternalRaftRequest{LeaseRevoke: r}`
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
  let rq : apply.IRRModel := irrLeaseRevoke id
  have Hk : apply.dispatchKind rq = .leaseRevoke := by
    simp [rq, irrLeaseRevoke, apply.dispatchKind, apply.irrEmpty]
  have Hrk : apply.revokeKindOk rq :=
    ⟨Hk, by simp [rq, irrLeaseRevoke, apply.needAdminPermission, apply.irrEmpty],
      by simp [rq, irrLeaseRevoke, apply.noSideEffect, apply.irrEmpty]⟩
  have Hshape : rqShape ρ.kv.lm rq := by
    refine ⟨fun on => ⟨by rw [Hk]; decide, by rw [Hk]; intro h; cases h⟩, fun log hs => ?_⟩
    have hput : apply.putOk log ∧ (mvcc.stateAfter log).length ≤ 2 ^ 62 := by
      unfold rqSmall at hs; rw [Hk] at hs; exact hs
    exact (apply.rqOk_leaseRevoke _ _ _ Hk).2 ⟨hlm, Hrk, hput.1, hput.2⟩
  ipersist unknownFields
  ihave #Hpu0 := apply.ufRoIs_of_eq_nil etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» rq $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [rq, irrLeaseRevoke, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseRevokeIs]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact hr | simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; first | exact hr | simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [rq, irrLeaseRevoke, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseRevokeIs]
    isplitr
    · iexact Hpu0
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact hr | simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
    iexists _; iframe #; try (ipureintro; first | exact hr | simp)
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HF0
  ihave #HF : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HF0
  cases hon : ρ.kv.au
  · -- auth off
    rw [hon] at hRR
    ihave #HtokR : □ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> %h; cases h
    -- (#90, the deposited-update design) the client's update, fired at the commit, its result left at
    -- a token
    imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
    iunfold leaseRevokePermitM at Hperm
    have hop : reqKVOp rq = some (.leaseRevoke id) := by
      unfold reqKVOp; rw [Hk]; rfl
    imod Hcred with Hc
    wp_apply hRR ctx1 _ tok «$a1_ptr» rq
        (fun _ L => iprop(kvRes γc Q (kvModelSt ρ.kv L) ∗ grantOutK ρ.kv rq 0 γc L)) iprop(True) [] rfl
        (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hlt Hrd Hc Header Hperm] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe # Hlt Hrd Hc
      isplitl [Hperm]
      · isplit
        · itrivial
        iapply reqPropOkMC_intro
        iunfold reqPropOkM
        try dsimp only
        isplitr
        · iapply primaryStamp_other _ _ (by rw [Hk]; decide)
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hk]; intro hk; cases hk)
        iexists (fun L => iprop(kvRes γc Q (kvModelSt ρ.kv L) ∗ grantOutK ρ.kv rq 0 γc L))
        isplitl
        · iunfold reqPropOk
          iright; iright; ileft
          iunfold reqPropOkL
          ileft
          iexists .leaseRevoke id, Q, γc, γc, 0
          ihave #Hrt := rtLbImpl_of_kind (GF := GF) ρ.kv rq 0 (by rw [Hk]; decide)
          iframe Hrt
          iframe Hperm
          isplitr
          · ipureintro; exact ⟨Or.inr ⟨⟨hlm, Hrk⟩, rfl⟩, Hshape, hop, rfl⟩
          isplitr
          · iapply grantIdOwn_nonGrant ρ.kv rq (by rw [Hk]; intro hk; cases hk)
          iapply grantDepOwn_nonGrant ρ.kv rq (by rw [Hk]; intro hk; cases hk)
        ipureintro; rfl
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, -, Hok, -, #HQq, -⟩ | ⟨%Hre, #HaE, -⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader rq hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, -, -, -, -, Hans, -⟩
      have Hk' : apply.dispatchKind (apply.withHeader rq hm) = .leaseRevoke := by
        rw [← Hk]; rw [Hwire]; rfl
      iunfold revokeAnsM at Hans
      rw [if_pos Hk']
      have hlr' : (apply.withHeader rq hm).leaseRevoke = some id := rfl
      iunfold apply.revokeAnswer at Hans
      rw [hlr']
      icases Hans with ⟨%r', %Hresp, Hans⟩
      icases Hans with (⟨%Hlive, Hri⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      subst Hresp
      iunfold apply.revokeRespIs at Hri
      icases Hri with ⟨%Hrn, ⟨%log, Hhdr⟩, #Hrpb⟩
      iunfold apply.grantHdr at Hhdr
      icases Hhdr with ⟨Hown, %hh, %rv, #Hh, #Hrv, #Hic, #Hcok, %Hrvl, #Hhpb⟩
      wp_auto_lc 1
      -- (#90) the client's result, with its token
      icases HQq with ⟨#HQq, -⟩
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hrd
      ileft
      isplitr
      · ipureintro
        refine ⟨rfl, ?_⟩
        exact Hrn
      isplitl [Hown]
      · iunfold leaseRevokedResp
        iexists hh, rv
        iframe Hh Hrv Hown Hhpb Hrpb
        isplitr
        · ipureintro; intro h; subst h; simp at Hrvl; omega
        iunfold srvRevLb
        iexists log
        iframe Hic Hcok
        ipureintro; omega
      isplitr
      · iexact Hae
      isplitr
      · iexact Hfr
      iunfold leaseRevokeResM
      iexists Lq
      iexact HQ
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt Hrd
        iright
        iframe HaE
        ipureintro; exact ⟨rfl, Hne⟩
      · exact absurd rfl Hne
  · -- auth on (auth-lease S3b)
    rw [hon] at hRR
    ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> -; iapply HtokE; ipureintro; first | rfl | exact hon
    -- (auth-lease S3b) the client's update, fired at the commit when granted
    imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
    imod Hcred with Hc
    ihave ⟨%L₀, Hperm⟩ := leaseRevokePermit_reqPropOk ρ.raft ρ.kv _ _ id Q γc
      (fun _ => BIBase.Entails.rfl) ⟨hlm, Hrk⟩ $$ Hperm
    wp_apply hRR ctx1 _ tok «$a1_ptr» rq (revokeQhOn ρ.raft.raft.log ρ.kv id γc Q L₀) iprop(True) [] rfl
        (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hlt Hrd Hc Header Hperm] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe # Hlt Hrd Hc
      isplitl [Hperm]
      · isplit
        · itrivial
        iexact Hperm
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, -, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, -⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader rq hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hda, -, -, -, -, -, -, -, -, Hans, -⟩
      have Hk' : apply.dispatchKind (apply.withHeader rq hm) = .leaseRevoke := by
        rw [← Hk]; rw [Hwire]; rfl
      obtain ⟨-, -, -, Hmo, -⟩ := Hstep0
      -- (auth-lease S3b) a success is not the auth layer's refusal (whose answer is its error), so
      -- the revocation was granted (`authTie`)
      iunfold apply.dispatchAnswer at Hda
      rw [Hk']
      -- (lease timing S5 stage B) a skipped revocation's error is `ErrNotPrimary`'s, not `nil`
      icases Hda with (⟨-, Hnp⟩ | ⟨%r'', -, Hro⟩)
      · iunfold txn.errVarIs at Hnp
        icases Hnp with ⟨%e, -, %He⟩
        cases He
      ihave %Hne : ⌜o ≠ .rejected .auth⌝ $$ [Hro]
      · cases o with
        | applied _ _ => ipureintro; intro h; cases h
        | rejected k =>
          cases k
          case auth =>
            iunfold apply.revokeOutcomeIs at Hro
            simp only [apply.rejErrIs]
            icases Hro with ⟨-, %Hn, -⟩
            exact absurd rfl Hn
          all_goals (ipureintro; intro h; cases h)
      -- (ledger 2026-12-08) a client's revocation carries claim `0`
      have Hga := grantedAt_of_dispatched ρ.kv _ Lq x.log o skip (by rw [Hk']; rfl) (by rfl) Hne Hmo
      iunfold revokeAnsM at Hans
      rw [if_pos Hk']
      have hlr' : (apply.withHeader rq hm).leaseRevoke = some id := rfl
      iunfold apply.revokeAnswer at Hans
      rw [hlr']
      icases Hans with ⟨%r', %Hresp, Hans⟩
      icases Hans with (⟨%Hlive, Hri⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      subst Hresp
      iunfold apply.revokeRespIs at Hri
      icases Hri with ⟨%Hrn, ⟨%log, Hhdr⟩, #Hrpb⟩
      iunfold apply.grantHdr at Hhdr
      icases Hhdr with ⟨Hown, %hh, %rv, #Hh, #Hrv, #Hic, #Hcok, %Hrvl, #Hhpb⟩
      wp_auto_lc 1
      -- the client's result
      iunfold revokeQhOn at HQq
      iunfold grantedRes at HQq
      icases HQq with ⟨(⟨-, #HQr⟩ | ⟨%Hng, -⟩), -⟩
      rotate_left
      · exact absurd Hga Hng
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hrd
      ileft
      isplitr
      · ipureintro
        refine ⟨rfl, ?_⟩
        exact Hrn
      isplitl [Hown]
      · iunfold leaseRevokedResp
        iexists hh, rv
        iframe Hh Hrv Hown Hhpb Hrpb
        isplitr
        · ipureintro; intro h; subst h; simp at Hrvl; omega
        iunfold srvRevLb
        iexists log
        iframe Hic Hcok
        ipureintro; omega
      isplitr
      · iexact Hae
      isplitr
      · iexact Hfr
      iunfold leaseRevokeResM
      iexists hm, Lq
      iframe HpAf HQ
      isplitr
      · iexact Hhb
      ipureintro; exact ⟨Hga, Hlive.2⟩
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt Hrd
        iright
        iframe HaE
        ipureintro; exact ⟨rfl, Hne⟩
      · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
