/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseGrant.lean`. Lean-first (no
Rocq counterpart); the lease-grant plan's 2.5 (2026-11-03). Its callees: the id generator's `Next`,
the span's (`Tracer.Start`, `WithAttributes`, `Int64`, the request's `GetTTL`), `requireAuthInfo`
(`nil` with auth off) and `raftRequest` (the grant proposed through `reqPropOk`'s grant disjunct, its
answer `grantAnsM`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseGrant
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__requireAuthInfo
public import Spec.go_etcd_io.etcd.pkg.v3.idutil.Generator__Next
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__GetTTL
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
theorem EtcdServer.LeaseGrant.wp_proof
    (hNext : idutil.Generator.Next.spec (GF := GF) (hG := hG))
    (hAuth : EtcdServer.requireAuthInfo.specC (GF := GF) (hG := hG))
    (hRR0 : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hTTL : LeaseGrantRequest.GetTTL.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hI64 : «attribute».Int64.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseGrant.spec (GF := GF) (hG := hG) := by
  intro s E ρ ctx cd tok r ttl id0 Q n
  have hRR := hRR0 s E ρ
  wp_start as ⟨%hg, #Hsrv, #Hau, #Hn, Hlt, Hrd, #Hcred, #Hctx, #Hlib, #HtokC, #Hdis, #Hspc, #Hst, Hreq, Hperm⟩
  obtain ⟨hlg, hrev⟩ := hg
  iunfold leaseGrantReqOwn at Hreq
  icases Hreq with ⟨%hr, #HTTL, HID, #HLU⟩
  ihave #HLU0 := HLU
  icases HLU0 with ⟨%ulu, #HLU0⟩
  ihave #HLUf := apply.ufRoIs_intro _ _ _ $$ HLU0
  ihave ⟨⟨%v, #Hf⟩, -⟩ := (isServerReqM_split _ s E ρ).1 $$ Hsrv
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨#Hgen, #HidG, -⟩
  ihave #Pid : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  (try wp_auto)
  -- the loop: a fresh id while `r.ID` is `0`
  -- (the lease-expiry plan's E3 (b)) in the revocable mode, the generated id's claim right kept
  ihave HI : (∃ i : w64, structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" r ↦ i ∗
      (⌜i = W64 0 ∨ ρ.kv.lm ≠ .revocable⌝ ∨
        ∃ u : w64, ⌜i = u &&& leaseIdMask ∧ idPfx u = ρ.ids.pfx⌝ ∗ idUnclaimed ρ.ids u)) $$ [HID]
  · iexists _; iframe HID; ileft; ipureintro
    by_cases hm : ρ.kv.lm = .revocable
    · exact Or.inl (hrev hm)
    · exact Or.inr hm
  wp_for HI
  icases HI with ⟨HI, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · iclear Hu
    imod Hcred with Hc
    wp_apply hNext ρ.ids v.gen (srvFloorFact E) $$ [Hc] as %nid ⟨Hfr, -⟩
    · iframe #; iframe Hc
    (try wp_auto)
    wp_for_post
    iframe
    iexists _; iframe
    iright
    iunfold idFresh at Hfr
    icases Hfr with ⟨Hun, -, %Hpf⟩
    iexists nid; iframe Hun
    ipureintro; exact ⟨rfl, Hpf⟩
  have hid : i ≠ W64 0 := fun h => Hif (by subst h; rfl)
  rw [decide_eq_false hid]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipersist HI
  (try wp_auto)
  wp_apply hI64 as %kv1 -
  (try wp_auto)
  wp_apply hTTL r ttl _ $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply hI64 as %kv2 -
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
  iunfold trace.isSpan at Hsp
  icases Hsp with ⟨%si, %Hsi, #HEnd, -, -⟩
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
  -- `&pb.InternalRaftRequest{LeaseGrant: r}`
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
  let rq : apply.IRRModel := irrLeaseGrant i ttl
  have Hk : apply.dispatchKind rq = .leaseGrant := by
    simp [rq, irrLeaseGrant, apply.dispatchKind, apply.irrEmpty]
  have Hgk : apply.grantKindOk rq := by
    refine ⟨Hk, by simp [rq, irrLeaseGrant, apply.needAdminPermission, apply.irrEmpty],
      by simp [rq, irrLeaseGrant, apply.noSideEffect, apply.irrEmpty], ?_⟩
    intro g hg'
    simp only [rq, irrLeaseGrant, Option.some.injEq] at hg'
    subst hg'; exact hid
  have Hgp : grantPropOk ρ.kv.lm rq := ⟨KVNames.lm_of_lg_true hlg, Hgk⟩
  have Hshape : rqShape ρ.kv.lm rq := rqShape_grant _ _ Hgp
  -- (the lease-expiry plan's E3 (b)) in the revocable mode, the generated id's claim right
  ihave Hgo : grantIdOwn ρ.kv rq $$ [Hu]
  · by_cases hm : ρ.kv.lm = .revocable
    · have hr : rqRevGrantId ρ.kv.lm rq = some i := by
        unfold rqRevGrantId; rw [if_pos ⟨hm, Hk⟩]; rfl
      iunfold grantIdOwn
      rw [hr]
      icases Hu with (%Hu | Hu)
      · exfalso; rcases Hu with h | h
        · exact hid h
        · exact h hm
      iexact Hu
    · iapply grantIdOwn_nonRev ρ.kv rq hm
  ipersist unknownFields
  ihave #Hpu0 := apply.ufRoIs_of_eq_nil etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» rq $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [rq, irrLeaseGrant, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseGrantIs]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; first | exact hr | simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; first | exact hr | simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [rq, irrLeaseGrant, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.leaseGrantIs]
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
    -- (#90, the deposited-update design) the client's update at the id the loop fixed, fired at the
    -- commit, its result left at a token; in the revocable mode the lease's deposited revocation
    imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
    iunfold leaseGrantPermitM at Hperm
    ispecialize Hperm $$ %i
    icases Hperm with ⟨Hau, Hdep⟩
    ihave Hdo : grantDepOwn ρ.kv rq $$ [Hdep]
    · by_cases hm : ρ.kv.lm = .revocable
      · have hr : rqRevGrantId ρ.kv.lm rq = some i := by
          unfold rqRevGrantId; rw [if_pos ⟨hm, Hk⟩]; rfl
        iapply (grantDepOwn_some ρ.kv rq i hr).2
        iapply Hdep; ipureintro; exact hm
      · iclear Hdep; iapply grantDepOwn_nonRev ρ.kv rq hm
    have hop : reqKVOp rq = some (.leaseGrant i ttl) := by
      unfold reqKVOp; rw [Hk]; rfl
    imod Hcred with Hc
    imod realTimeLbK_zero (GF := GF) ρ.kv with #Hrt0
    wp_apply hRR ctx1 _ tok «$a1_ptr» rq
        (fun _ L => iprop(kvRes γc (Q i) (kvModelSt ρ.kv L) ∗ grantOutK ρ.kv rq 0 γc L)) [] rfl
        (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hlt Hrd Hc Header Hgo Hdo Hau] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe # Hlt Hrd Hc
      isplitl [Hgo Hdo Hau]
      · iunfold reqPropOkM
        try dsimp only
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hgk.1]; intro hk; cases hk)
        iexists (fun L => iprop(kvRes γc (Q i) (kvModelSt ρ.kv L) ∗ grantOutK ρ.kv rq 0 γc L))
        isplitl
        · iunfold reqPropOk
          iright; iright; ileft
          iunfold reqPropOkL
          ileft
          iexists .leaseGrant i ttl, Q i, γc, γc, 0
          iframe Hgo Hdo Hau
          isplitr
          rotate_left
          · iintro %_; iexact Hrt0
          ipureintro; exact ⟨Or.inl Hgp, Hshape, hop, rfl⟩
        ipureintro; rfl
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, -, Hok, -, #HQq, -⟩ | ⟨%Hre, #HaE, -⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader rq hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, -, -, -, Hans, -⟩
      have Hk' : apply.dispatchKind (apply.withHeader rq hm) = .leaseGrant := by
        rw [← Hk]; rw [Hwire]; rfl
      iunfold grantAnsM at Hans
      rw [if_pos Hk']
      have hlg' : (apply.withHeader rq hm).leaseGrant = some ⟨i, ttl⟩ := rfl
      iunfold apply.grantAnswer at Hans
      rw [hlg']
      icases Hans with ⟨%r', %Hresp, Hans⟩
      icases Hans with (⟨-, Hri, %gi, #Hgr⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      subst Hresp
      iunfold apply.grantRespIs at Hri
      icases Hri with ⟨%Hrn, #Hid', ⟨%t, #Ht⟩, ⟨%e, #He⟩, ⟨%log, Hhdr⟩, #Hrpb⟩
      iunfold apply.grantHdr at Hhdr
      icases Hhdr with ⟨Hown, %hh, %rv, #Hh, #Hrv, #Hic, #Hcok, %Hrvl, #Hhpb⟩
      wp_auto_lc 1
      -- (#90) the client's result, with its token
      icases HQq with ⟨#HQq, -⟩
      imod kvRes_take γc (Q i) _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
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
      · iunfold leaseGrantedResp
        icases Hgr with ⟨%gl, #Hgl, #Hgreq⟩
        iexists i, t, e, gi, hh, rv
        iframe Hh Hrv Hown Hid' Ht He Hhpb Hrpb
        isplitr
        · ipureintro; intro h; subst h; simp at Hrvl; omega
        isplitr
        · iunfold srvRevLb
          iexists log
          iframe Hic Hcok
          ipureintro; omega
        isplitr
        · ipureintro; exact hid
        iexists gl
        iframe Hgl Hgreq
      isplitr
      · iexact Hae
      isplitr
      · iexact Hfr
      iunfold leaseGrantResM
      iexists i, Lq
      iframe Hid' HQ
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
    -- (auth-lease S3b) the client's update at the id the loop fixed, fired at the commit
    imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
    iunfold leaseGrantPermitM at Hperm
    ispecialize Hperm $$ %i
    imod Hcred with Hc
    imod realTimeLbK_zero (GF := GF) ρ.kv with #Hrt0
    wp_apply hRR ctx1 _ tok «$a1_ptr» rq (grantQhOn ρ.kv i ttl γc γc 0 Q) [] rfl
        (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hlt Hrd Hc Header Hgo Hperm] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe # Hlt Hrd Hc
      isplitl [Hgo Hperm]
      · iapply leaseGrantPermit_reqPropOk ρ.raft ρ.kv _ _ i ttl Q γc γc 0
          (fun _ => BIBase.Entails.rfl) Hgp
        iframe Hperm Hgo
        iintro %_; iexact Hrt0
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, -, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, -⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader rq hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, -, -, -, -, -, -, -, -, -, Hans, -⟩
      have Hk' : apply.dispatchKind (apply.withHeader rq hm) = .leaseGrant := by
        rw [← Hk]; rw [Hwire]; rfl
      iunfold grantAnsM at Hans
      rw [if_pos Hk']
      have hlg' : (apply.withHeader rq hm).leaseGrant = some ⟨i, ttl⟩ := rfl
      iunfold apply.grantAnswer at Hans
      rw [hlg']
      icases Hans with ⟨%r', %Hresp, Hans⟩
      icases Hans with (⟨-, Hri, %gi, #Hgr⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      subst Hresp
      iunfold apply.grantRespIs at Hri
      icases Hri with ⟨%Hrn, #Hid', ⟨%t, #Ht⟩, ⟨%e, #He⟩, ⟨%log, Hhdr⟩, #Hrpb⟩
      iunfold apply.grantHdr at Hhdr
      icases Hhdr with ⟨Hown, %hh, %rv, #Hh, #Hrv, #Hic, #Hcok, %Hrvl, #Hhpb⟩
      wp_auto_lc 1
      -- the client's result: a grant is always granted
      iunfold grantQhOn at HQq
      iunfold grantedRes at HQq
      icases HQq with ⟨(⟨-, #HQr⟩ | %Hng), -⟩
      rotate_left
      · exact absurd (grantedAt_grant _ _ _ Hk') Hng
      imod kvRes_take γc (Q i) _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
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
      · iunfold leaseGrantedResp
        icases Hgr with ⟨%gl, #Hgl, #Hgreq⟩
        iexists i, t, e, gi, hh, rv
        iframe Hh Hrv Hown Hid' Ht He Hhpb Hrpb
        isplitr
        · ipureintro; intro h; subst h; simp at Hrvl; omega
        isplitr
        · iunfold srvRevLb
          iexists log
          iframe Hic Hcok
          ipureintro; omega
        isplitr
        · ipureintro; exact hid
        iexists gl
        iframe Hgl Hgreq
      isplitr
      · iexact Hae
      isplitr
      · iexact Hfr
      iunfold leaseGrantResM
      iexists i, hm, Lq
      iframe Hid' HpAf HQ
      iexact Hhb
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
