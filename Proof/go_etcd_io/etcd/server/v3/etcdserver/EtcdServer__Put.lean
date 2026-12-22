/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Put.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Put
public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__GetKey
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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem EtcdServer.Put.wp_proof
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hGK : PutRequest.GetKey.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hAS : «attribute».String.spec (GF := GF) (hG := hG))
    (hWV : context.WithValue.spec (GF := GF) (hG := hG)) :
    EtcdServer.Put.spec (GF := GF) (hG := hG) := by
  intro s E ρ wl ctx cd tok r op Q F L₁
  wp_start as ⟨#Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #HtokC, #Hspc, #HputU, #Hpin, %Hwl, Hperm, #HF, #HL₁⟩
  ihave #Hput := txn.putRequestIsU_base _ _ $$ HputU
  ihave #HpU := HputU
  iunfold txn.putRequestIsU at HpU
  icases HpU with ⟨-, %upu, #HpU⟩
  ihave #HpUf := apply.ufRoIs_intro _ _ _ $$ HpU
  ihave #PkgAuth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave #PkgErrors : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #PkgLease : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #PkgRaft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  imod machineClockLb_min with #Hmclk
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  ihave #Hput' := Hput
  iunfold txn.putRequestIs at Hput'
  icases Hput' with ⟨%Hrn, %ksl, %vsl, %k, %vv, %lease, %pk, %iv, %il, #HK, #Hk, -⟩
  (try wp_auto)
  wp_apply hGK r ksl $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hk] as -
  · iexact Hk
  (try wp_auto)
  wp_apply hAS as %kv -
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
  wp_apply (traceutil.Tracer.Start.spec_txn hTS) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, #Hmd1, #Hsp, #Hspw, -, #Hlibw, -⟩
  · iframe #; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
  iunfold trace.isSpanRaw at HspR
  icases HspR with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  (try wp_auto)
  wp_apply hWV ctx1 ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _ $$ [] as %c2 ⟨%Hc2, -, #Hc2w, %c2', %vs2', %Hc2e', -, #Hmd2, -, -, -, -, #Hdel2, -⟩
  · iframe #; ipureintro; right; right; left; rfl
  ihave ⟨%ctx2, %vs2, %Hc2e, -, #Hctx2⟩ := Hc2w $$ %_ Hctx1
  subst Hc2e
  -- (the span fact, `trace.spanCtxOk`) the context `raftRequest` sees has it, through `WithValue`'s
  -- delegation at a key other than otel's
  ihave #Hspc2 : trace.spanCtxOk ctx2 $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    have hk : go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ≠ go_opentelemetry_io.otel.trace.traceContextKeyType.ty := by
      simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
        go_opentelemetry_io.otel.trace.traceContextKeyType.ty]
    have hlem := fun (k : val) (v : GoInterface) => trace.spanCtxOk_valueCtx (GF := GF) ctx1
      ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, k⟩ c2' v hk
    iapply hlem
    iframe Hdel2 Hspc1
  -- (sweep repairs 1, B2) the start time `WithValue` stored: a `time.Time`
  ihave #Hst2 : context.startTimeOk ctx2 $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    iunfold context.startTimeOk
    imodintro
    iintro %Φ' HΦ'
    iapply Hdel2 $$ %startTimeKeyAny %startTimeRes
    · ipureintro; left; rfl
    · ipureintro; intro _; right; exact ⟨now, rfl⟩
    · iintro %hne; exact absurd rfl hne
    · itrivial
    · iexact HΦ'
  -- (premise-fixes-8) its library values, through `WithValue` at a key of none of their types
  ihave #Hlib2 : context.libCtxOk ctx2 $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    iapply (context.libCtxOk_of_valueWand (GF := GF) ctx1 c2'
      ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _
      (by context_libKeys_ne [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty])) $$ Hdel2 Hmd2 Hlib1
  -- (E3zb) the context `raftRequest` sees carries the request's metadata
  ihave #Htok2 : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    ihave #Htok1 := auth.ctxToken_transfer_gate ρ.kv.au ctx ctx1 tok $$ [$Hmd1 $HtokC]
    iapply auth.ctxToken_transfer_gate ρ.kv.au ctx1 c2' tok $$ [$Hmd2 $Htok1]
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
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrPut op) $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [irrPut, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [irrPut, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
    isplitr
    · iexact Hpu0
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
    iexists _; iframe #; try (ipureintro; simp)
  (try wp_auto)
  -- (2026-10-19, D21 M6) the token of the put's result
  imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
  -- the two modes differ from the proposal on (the permission, the result, the grant)
  cases hon : ρ.kv.au
  · -- auth off
    iunfold putPermitM at Hperm
    unfold putPermit
    icases Hperm with ⟨%Hl0, Hperm⟩
    have hRR := hRR s E ρ
    rw [hon] at hRR
    wp_apply hRR ctx2 _ tok «$a1_ptr» (irrPut op)
        (fun _ L => kvRes γc Q (kvModelSt ρ.kv L)) iprop(True) F rfl (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hrd Hard Hcred Header Hperm] as %resp %err ⟨Hrd, Hard, Hres⟩
    · iframe # Hrd Hard Hcred
      isplitl [Hperm]
      · isplit
        · itrivial
        iapply reqPropOkMC_intro
        iapply reqPropOkM_of_false ρ.raft ρ.kv _ (irrPut op) _
          (attrIdOk_of_kind _ _ (by simp [apply.dispatchKind, irrPut, apply.irrEmpty]))
          (by simp [apply.dispatchKind, irrPut, apply.irrEmpty])
        iapply putPermit_reqPropOk ρ.kv op Q γc wl
        iunfold kvWlIsM at Hpin
        iframe Hpin
        isplitr
        · ipureintro; exact Hwl
        unfold putPermit
        iframe Hperm
        ipureintro; exact Hl0
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, -, #HQq, -⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader (irrPut op) hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, -, Hrcpt, %Hwf, -⟩
      obtain ⟨Hstep, Hfl, -, HLmo, -⟩ := Hstep0
      have HLlb : kvModel ρ.kv Lq = x.log := modelOutM_kvModel false _ _ _ _ _ HLmo
      have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
        simp [apply.dispatchKind, apply.withHeader, irrPut, apply.irrEmpty]
      have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
      iunfold apply.dispatchAnswer at Hans
      rw [Hk] at *
      icases Hans with ⟨%op', %pr, %Hop, Hpo⟩
      obtain ⟨Hop', Hresp⟩ := Hop
      simp [apply.withHeader, irrPut] at Hop'
      subst Hop' Hresp
      ihave %Hap := apply.putAnswerIs_nil _ _ _ _ $$ Hpo
      obtain ⟨log', rfl⟩ := Hap
      simp only [apply.putAnswerIs]
      icases Hpo with ⟨Hpo, Hhdr, #Hrt⟩
      wp_auto_lc 1
      -- the put's result, with its token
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
      iexists hm, x, x', .applied log' false, skip
      iframe Hpo Hhdr Hrt Hcert HMint Hwit Hcok Hrcpt
      isplitr
      · ipureintro; exact ⟨Hstep, ⟨log', rfl⟩, Hfl' log' false rfl⟩
      isplitr
      · ipureintro; exact Hwf
      rw [← HLlb]
      isplitl [HQ]
      · iexists kvLeases ρ.kv Lq
        rw [show kvStateOf (kvModel ρ.kv Lq) (kvLeases ρ.kv Lq) = kvModelSt ρ.kv Lq from rfl]
        iframe HQ; ipureintro
        exact ⟨Hlt, fun h => KVState.leaseMissing_zero _ (Hl0 ▸ h)⟩
      isplitr
      · iunfold hdrBoundM; ipureintro; trivial
      iintro !> %h; cases h
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · wp_auto_lc 1
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | ⟨#HpE, HpF0, Hdep, -⟩)
        · have Hrq : rq' = apply.withHeader (irrPut op) hm := Hwire
          subst Hrq
          imod appliedErrM_kvApplyErrAt _ s E ρ (irrPut op) hm F _ _ (Or.inl ⟨op, rfl⟩)
              (fun h => by cases h) $$ Hsrv Herr with ⟨Herr, #HkA⟩
          imod putRefusedRes_intro false E ρ op hm F _ _ γc Q
              (fun L lb skip hmo => ⟨kvLeases ρ.kv L, by rw [← modelOutM_kvModel false _ _ _ _ _ hmo]; exact .rfl⟩)
              $$ PkgAuth PkgErrors Herr Htok Hlc1 with ⟨Herr, HrR⟩
          wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hrd Hard
          iright
          isplitr
          · ipureintro; exact ⟨rfl, Hne⟩
          isplitr
          · iexact HaE
          isplitr
          · iapply putWhy_off _ _ _ _ _ _ _ hon
          ileft
          iexists hm
          iframe Herr HrR Hhb HkA
        · wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hrd Hard
          iright
          isplitr
          · ipureintro; exact ⟨rfl, Hne⟩
          isplitr
          · iexact HaE
          isplitr
          · iapply putWhy_off _ _ _ _ _ _ _ hon
          iright; iframe HpE HpF0 Hdep
      · exact absurd rfl Hne
  · -- auth on
    ihave #Htok2' : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
    · iintro !> -; iapply Htok2; ipureintro; first | rfl | exact hon
    have hRR := hRR s E ρ
    rw [hon] at hRR
    ihave ⟨%L₀, %HL₀, Hperm⟩ := putPermitM_reqPropOk_on _ rfl ρ.raft ρ.kv _ op Q γc L₁ $$ [$HL₁ $Hperm]
    wp_apply hRR ctx2 _ tok «$a1_ptr» (irrPut op)
        (putQhOn ρ.raft.raft.log ρ.kv op γc Q L₀) iprop(True) F rfl (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hrd Hard Hcred Header Hperm] as %resp %err ⟨Hrd, Hard, Hres⟩
    · iframe # Hrd Hard Hcred
      isplitl [Hperm]
      · isplit
        · itrivial
        iexact Hperm
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader (irrPut op) hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, -, Hrcpt, %Hwf, -⟩
      obtain ⟨Hstep, Hfl, -, Hmo, -⟩ := Hstep0
      have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
        simp [apply.dispatchKind, apply.withHeader, irrPut, apply.irrEmpty]
      have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
      iunfold apply.dispatchAnswer at Hans
      rw [Hk] at *
      icases Hans with ⟨%op', %pr, %Hop, Hpo⟩
      obtain ⟨Hop', Hresp⟩ := Hop
      simp [apply.withHeader, irrPut] at Hop'
      subst Hop' Hresp
      ihave %Hap := apply.putAnswerIs_nil _ _ _ _ $$ Hpo
      obtain ⟨log', rfl⟩ := Hap
      simp only [apply.putAnswerIs]
      icases Hpo with ⟨Hpo, Hhdr, #Hrt⟩
      wp_auto_lc 1
      -- the put's result, with its token
      icases putQhOn_res ρ.raft.raft.log ρ.kv op γc Q L₀ hm Lq x.log log' skip Hmo $$ HQq with ⟨%Hlt, #HQr⟩
      -- (auth-lease S3b D3) the put applied: its lease live at the model's table (`authTie`)
      have Hlive := leaseLive_of_tie _ x.log _ op hm x.chain log' skip
        (modelOutM_true_table ρ.kv _ Lq x.log _ Hmo) Hstep.2.1
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, x, x', .applied log' false, skip
      iframe Hpo Hhdr Hrt Hcert HMint Hwit Hcok Hrcpt
      isplitr
      · ipureintro; exact ⟨Hstep, ⟨log', rfl⟩, Hfl' log' false rfl⟩
      isplitr
      · ipureintro; exact Hwf
      isplitl [HQ]
      · iexists kvLeases ρ.kv Lq; iframe HQ; ipureintro
        refine ⟨?_, Hlive⟩
        exact Hlt
      isplitr
      · iexact Hhb
      iintro !> -
      iexists Lq; iframe HpAf
      ipureintro
      exact grantedAt_of_applied ρ.kv _ Lq x.log log' skip
        (by rw [dispatchKind_withHeader, irrPut_kind]; rfl) (by rfl) Hmo
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · wp_auto_lc 1
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | ⟨#HpE, #HpF0, Hdep, -⟩)
        · have Hrq : rq' = apply.withHeader (irrPut op) hm := Hwire
          subst Hrq
          imod appliedErrM_kvApplyErrAt _ s E ρ (irrPut op) hm F _ _ (Or.inl ⟨op, rfl⟩)
              (fun h => by cases h) $$ Hsrv Herr with ⟨Herr, #HkA⟩
          -- (error reasons, 2026-12-22) why, if refused at apply
          ihave Hp := persistent_entails_left
            (P := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
              isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
              isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
              hdrBoundM true s E tok hm ∗
              appliedErrM true E ρ (apply.withHeader (irrPut op) hm) F (GoInterface.ok ei)
                (putQhOn ρ.raft.raft.log ρ.kv op γc Q L₀ hm)))
            (Q := putWhy s E ρ tok op L₁ (GoInterface.ok ei))
            (by
              iintro ⟨#Pa, #Pe, #Pl, #Hh, H⟩
              iapply putWhy_of_appliedErrM s E ρ tok op hm F _ γc Q L₀ L₁ HL₀ Hne $$ Pa Pe Pl Hh H) $$ [Herr]
          · iframe PkgAuth PkgErrors PkgLease Hhb Herr
          icases Hp with ⟨⟨-, -, -, -, Herr⟩, #HpW⟩
          imod putRefusedRes_intro true E ρ op hm F _ _ γc Q
              (fun L lb skip hmo => ⟨_, putQhOn_disp ρ.raft.raft.log ρ.kv op γc Q L₀ hm L lb (.rejected .backend) skip (fun h => by cases h) hmo⟩)
              $$ PkgAuth PkgErrors Herr Htok Hlc1 with ⟨Herr, HrR⟩
          wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hrd Hard
          iright
          isplitr
          · ipureintro; exact ⟨rfl, Hne⟩
          isplitr
          · iexact HaE
          isplitr
          · iexact HpW
          ileft
          iexists hm
          iframe Herr HrR Hhb HkA
        · wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hrd Hard
          iright
          isplitr
          · ipureintro; exact ⟨rfl, Hne⟩
          isplitr
          · iexact HaE
          isplitr
          · iapply putWhy_of_propFailIs _ _ _ _ _ _ _ _ Hne $$ PkgRaft PkgAuth PkgErrors HpF0
          iright; iframe HpE HpF0 Hdep
      · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
