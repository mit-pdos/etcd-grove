/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__DeleteRange.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DeleteRange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__GetKey
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__GetRangeEnd
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.«attribute».String
public import Spec.context.WithValue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyErrOff
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WrapLemmas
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
theorem EtcdServer.DeleteRange.wp_proof
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hGK : DeleteRangeRequest.GetKey.spec (GF := GF) (hG := hG))
    (hGE : DeleteRangeRequest.GetRangeEnd.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hAS : «attribute».String.spec (GF := GF) (hG := hG))
  :
    EtcdServer.DeleteRange.spec (GF := GF) (hG := hG) := by
  intro s E ρ wl ctx cd tok r op Q F
  wp_start as ⟨#Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #HtokC, #Hspc, #Hst, #HdelU, #Hpin, %Hwl, Hnp, #HF⟩
  ihave #Hdel := txn.deleteRangeRequestIsU_base _ _ $$ HdelU
  ihave #HdU := HdelU
  iunfold txn.deleteRangeRequestIsU at HdU
  icases HdU with ⟨-, %udu, #HdU⟩
  ihave #HdUf := apply.ufRoIs_intro _ _ _ $$ HdU
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  ihave #Hdel' := Hdel
  iunfold txn.deleteRangeRequestIs at Hdel'
  icases Hdel' with ⟨%Hrn, %ksl, %esl, %k, %e, %pk, #HK, #Hk, #HE, #He, -⟩
  (try wp_auto)
  wp_apply hGK r ksl $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hk] as -
  · iexact Hk
  (try wp_auto)
  wp_apply hAS as %kv -
  (try wp_auto)
  wp_apply hGE r esl $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [He] as -
  · iexact He
  (try wp_auto)
  wp_apply hAS as %kv2 -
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
  ihave #Hpu0 := apply.ufRoIs_of_eq_nil etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrDeleteRange op) $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [irrDeleteRange, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [irrDeleteRange, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
    isplitr
    · iexact Hpu0
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
    iexists _; iframe #; try (ipureintro; simp)
  (try wp_auto)
  -- (2026-10-20, linkv-txn stage A) the token of the delete's result
  imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
  -- the two modes differ from the proposal on (the permission, the result, the grant)
  cases hon : ρ.kv.au
  · -- auth off
    iunfold deletePermitM at Hnp
    ihave #Htok1 : □ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> %h; cases h
    have hRR := hRR s E ρ
    rw [hon] at hRR
    wp_apply hRR ctx1 _ tok «$a1_ptr» (irrDeleteRange op)
        (fun _ L => kvRes γc Q (kvModelSt ρ.kv L)) iprop(True) F rfl (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hrd Hard Hcred Header Hnp] as %resp %err ⟨Hrd, Hard, Hres⟩
    · iframe # Hrd Hard Hcred
      isplitl [Hnp]
      · isplit
        · itrivial
        iapply reqPropOkMC_intro
        iapply reqPropOkM_of_false ρ.raft ρ.kv _ (irrDeleteRange op) _
          (attrIdOk_of_kind _ _ (by simp [apply.dispatchKind, irrDeleteRange, apply.irrEmpty]))
          (by simp [apply.dispatchKind, irrDeleteRange, apply.irrEmpty])
        iapply deletePermit_reqPropOk ρ.kv op Q γc wl
        iunfold kvWlIsM at Hpin
        iframe Hpin Hnp
        ipureintro; exact Hwl
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, -, #HQq, -⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, -, Hrcpt, %Hwf, -⟩
      obtain ⟨Hstep, Hfl, -, HLmo, -⟩ := Hstep0
      have HLlb : kvModel ρ.kv Lq = x.log := modelOutM_kvModel false _ _ _ _ _ HLmo
      have Hk : apply.dispatchKind rq' = .deleteRange := by
        rw [Hwire]; simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty]
      have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
      iunfold apply.dispatchAnswer at Hans
      rw [Hk] at *
      icases Hans with ⟨%op', %pr, %Hop, Hpo⟩
      obtain ⟨Hop', Hresp⟩ := Hop
      subst Hresp
      ihave %Hap := apply.deleteAnswerIs_nil _ _ _ _ $$ Hpo
      obtain ⟨log', rfl⟩ := Hap
      simp only [apply.deleteAnswerIs]
      icases Hpo with ⟨Hpo, Hhdr, #Hrt⟩
      wp_auto_lc 1
      -- the delete's result, with its token
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
      -- (#90) the result's table is empty at the lease mode `none`
      imod isServerReqM_leases_none _ s E ρ Lq $$ Hsrv HLq with %Hlt
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, rq', op', x, x', .applied log' false, skip
      iframe Hpo Hhdr Hrt Hcert HMint Hwit Hcok Hrcpt
      isplitr
      rotate_left
      · isplitr
        · ipureintro; exact Hwf
        rw [← HLlb]
        isplitl [HQ]
        · iexists kvLeases ρ.kv Lq
          rw [show kvStateOf (kvModel ρ.kv Lq) (kvLeases ρ.kv Lq) = kvModelSt ρ.kv Lq from rfl]
          iframe HQ; ipureintro; exact Hlt
        isplitr
        · iunfold hdrBoundM; ipureintro; trivial
        iintro !> %h; cases h
      ipureintro
      refine ⟨Hwire, Hop', ?_, Hstep, ⟨log', rfl⟩,
        Hfl' log' false rfl⟩
      have Hrq : rq' = apply.withHeader (irrDeleteRange op) hm := Hwire
      subst Hrq
      simp [apply.withHeader, irrDeleteRange] at Hop'
      exact Hop'.symm
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | Hfail)
        · subst Hwire
          imod appliedErrM_kvApplyErrAt _ s E ρ (irrDeleteRange op) hm F _ _ (Or.inr (Or.inl ⟨op, rfl⟩))
              (fun h => by cases h) $$ Hsrv Herr with ⟨Herr, #HkA⟩
          wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hrd Hard
          iright
          isplitr
          · ipureintro; exact ⟨rfl, Hne⟩
          iframe HaE
          ihave Herr := appliedErr_of_M _ _ _ _ _ _ (by rfl) $$ Herr
          ileft; iexists hm, _; iframe Herr Hhb HkA
          try (ipureintro; rfl)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        iframe HaE
        icases Hfail with ⟨-, HpF0, Hdep, -⟩
        iright; iframe HpF0 Hdep
      · exact absurd rfl Hne
  · -- auth on
    ihave #Htok1 : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> -
      iapply auth.ctxToken_transfer ctx ctx1 tok
      iframe Hmd1
      iapply HtokC; ipureintro; first | rfl | exact hon
    have hRR := hRR s E ρ
    rw [hon] at hRR
    ihave ⟨%L₀, Hnp⟩ := deletePermitM_reqPropOk_on _ rfl ρ.raft ρ.kv _ op Q γc $$ Hnp
    wp_apply hRR ctx1 _ tok «$a1_ptr» (irrDeleteRange op)
        (deleteQhOn ρ.raft.raft.log ρ.kv op γc Q L₀) iprop(True) F rfl (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hrd Hard Hcred Header Hnp] as %resp %err ⟨Hrd, Hard, Hres⟩
    · iframe # Hrd Hard Hcred
      isplitl [Hnp]
      · isplit
        · itrivial
        iexact Hnp
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, -, Hrcpt, %Hwf, -⟩
      obtain ⟨Hstep, Hfl, -, Hmo, -⟩ := Hstep0
      have Hrq : rq' = apply.withHeader (irrDeleteRange op) hm := Hwire
      have Hk : apply.dispatchKind rq' = .deleteRange := by
        rw [Hwire]; simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty]
      have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
      iunfold apply.dispatchAnswer at Hans
      rw [Hk] at *
      icases Hans with ⟨%op', %pr, %Hop, Hpo⟩
      obtain ⟨Hop', Hresp⟩ := Hop
      subst Hresp
      ihave %Hap := apply.deleteAnswerIs_nil _ _ _ _ $$ Hpo
      obtain ⟨log', rfl⟩ := Hap
      simp only [apply.deleteAnswerIs]
      icases Hpo with ⟨Hpo, Hhdr, #Hrt⟩
      wp_auto_lc 1
      -- the delete's result, with its token
      rw [Hrq] at Hmo
      iunfold deleteQhOn at HQq
      icases HQq with ⟨#HQq, -⟩
      icases grantedRes_applied ρ.raft.raft.log ρ.kv _ γc Q L₀ Lq x.log log' skip
        (by rw [dispatchKind_withHeader, irrDeleteRange_kind]; rfl) (by rfl) Hmo $$ HQq with ⟨%Hlt, #HQr⟩
      have Hga := grantedAt_of_applied ρ.kv _ Lq x.log log' skip
        (by rw [dispatchKind_withHeader, irrDeleteRange_kind]; rfl) (by rfl) Hmo
      rw [← Hrq] at Hga
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, rq', op', x, x', .applied log' false, skip
      iframe Hpo Hhdr Hrt Hcert HMint Hwit Hcok Hrcpt
      isplitr
      rotate_left
      · isplitr
        · ipureintro; exact Hwf
        isplitl [HQ]
        · iexists kvLeases ρ.kv Lq; iframe HQ; ipureintro
          exact Hlt
        isplitr
        · iexact Hhb
        iintro !> -
        iexists Lq; iframe HpAf; ipureintro; exact Hga
      ipureintro
      refine ⟨Hwire, Hop', ?_, Hstep, ⟨log', rfl⟩,
        Hfl' log' false rfl⟩
      have Hrq : rq' = apply.withHeader (irrDeleteRange op) hm := Hwire
      subst Hrq
      simp [apply.withHeader, irrDeleteRange] at Hop'
      exact Hop'.symm
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | Hfail)
        · subst Hwire
          imod appliedErrM_kvApplyErrAt _ s E ρ (irrDeleteRange op) hm F _ _ (Or.inr (Or.inl ⟨op, rfl⟩))
              (fun h => by cases h) $$ Hsrv Herr with ⟨Herr, #HkA⟩
          wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hrd Hard
          iright
          isplitr
          · ipureintro; exact ⟨rfl, Hne⟩
          iframe HaE
          ihave Herr := appliedErr_of_M _ _ _ _ _ _ (by rfl) $$ Herr
          ileft; iexists hm, _; iframe Herr Hhb HkA
          try (ipureintro; rfl)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        iframe HaE
        icases Hfail with ⟨-, HpF0, Hdep, -⟩
        iright; iframe HpF0 Hdep
      · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
