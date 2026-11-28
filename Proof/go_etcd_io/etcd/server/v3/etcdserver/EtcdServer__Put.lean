/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Put.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Put
public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__End
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__GetKey
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.«attribute».String
public import Spec.context.WithValue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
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
set_option hygiene false in
/-- (etcd-io/etcd#22774) The deferred `trace.End()`, from the trace's ownership `H`. -/
local macro "put_end" h:ident : tactic => `(tactic| (
  ihave ⟨%vE, HtE, %HsE, -⟩ := traceutil.ownTraceOpt_split_end trc false $$ $h:ident
  wp_apply hEnd trc vE _ $$ [HtE] as -
  · iframe HtE; ipureintro; exact HsE))

theorem EtcdServer.Put.wp_proof
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hGK : PutRequest.GetKey.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hET : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hEnd : traceutil.Trace.End.spec (GF := GF) (hG := hG))
    (hWV : context.WithValue.spec (GF := GF) (hG := hG)) :
    EtcdServer.Put.spec (GF := GF) (hG := hG) := by
  intro s E ρ ctx cd tok r op Q F
  wp_start as ⟨#Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #HtokC, #Hspc, #Hct, #HlgOk, Hlgr, #Hput, Hperm, #HF⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  ihave #Hput' := Hput
  iunfold txn.putRequestIs at Hput'
  icases Hput' with ⟨%Hrn, %ksl, %vsl, %k, %vv, %lease, %pk, %iv, %il, #HK, #Hk, -⟩
  -- (etcd-io/etcd#22774) `ctx, trace := traceutil.EnsureTrace(ctx, s.Logger(), "put", key)`, then
  -- `defer trace.End()` (no `Tracer.Start` here any more)
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%lg, #Hlgf, #Hlgn⟩
  (try wp_auto)
  wp_apply hLg s lg $$ [Hlgr] as ⟨-, Hlgr⟩
  · iframe #; iframe Hlgr
  (try wp_auto)
  wp_apply hGK r ksl $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [Hk] as -
  · iexact Hk
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨Hfl, Hflc⟩
  (try wp_auto)
  wp_apply hET ctx cd none false lg _ _ $$ [Hfl Hflc]
    as %ctx1 %trc ⟨⟨%Htrcnn, -⟩, Hown0, #Hct1, #Hmd1, %vs1, #Hctx1t, Hctx1w, #Hspw, #Hlibw, -⟩
  · isplitr
    · iunfold mvcc.txnCtx; iright; iexact Hctx
    isplitr
    · iexact Hct
    isplitr
    · unfold traceutil.ownTraceOpt; itrivial
    isplitl [Hfl Hflc]
    · iunfold traceutil.ownFields
      iexists _
      iframe Hfl Hflc
      ipureintro
      exact traceutil.fieldsWf_cons_string _ _ _ traceutil.fieldsWf_nil
    isplitl []
    · iapply zapLoggerOk_orNil; iexact Hlgn
    iright
    iapply trace.spanValOk_of_libCtxOk $$ Hlib
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  (try wp_auto)
  wp_apply time.wp_Now as %now -
  (try wp_auto)
  wp_apply hWV ctx1 ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _ $$ [] as %c2 ⟨%Hc2, -, #Hc2w, %c2', %vs2', %Hc2e', #Hmd2, -, -, -, #Htr2, #Hdel2⟩
  · iframe #; ipureintro; right; right; left; rfl
  ihave ⟨%ctx2, %vs2, %Hc2e, #Hctx2⟩ := Hc2w $$ %_ Hctx1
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
  -- (etcd-io/etcd#22774) the trace, which `raftRequest` steps, carried by `WithValue`
  ihave #Hct2 : traceutil.ctxTraceIs ctx2 (some trc) $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    iapply Htr2
    · ipureintro
      simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
        go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
    iexact Hct1
  -- (premise-fixes-8) its library values, through `WithValue` at a key of none of their types
  ihave #Hlib2 : context.libCtxOk ctx2 $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    iapply (context.libCtxOk_of_valueWand (GF := GF) ctx1 c2'
      ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, _⟩ _
      (by context_libKeys_ne [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty])) $$ Hdel2 Hmd2 Hlib1
  -- (E3zb) the context `raftRequest` sees carries the request's metadata
  ihave #Htok2 : □ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
  · rw [show ctx2 = c2' from GoInterface.ok.inj Hc2e']
    ihave #Htok1 := auth.ctxToken_transfer_gate E.authOn ctx ctx1 tok $$ [$Hmd1 $HtokC]
    iapply auth.ctxToken_transfer_gate E.authOn ctx1 c2' tok $$ [$Hmd2 $Htok1]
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
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrPut op) $$ []
  · iunfold irrNoHdrIs
    simp only [irrPut, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.irrField]
    isplitr
    · ipureintro; exact Hirrn
    isplitr
    · have h0 : (W64 0 : w64) = 0 := by decide
      rw [h0]; iexact ID
    repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
    iexists _; iframe #; try (ipureintro; simp)
  (try wp_auto)
  -- (2026-10-19, D21 M6) the token of the put's result
  imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
  -- the two modes differ from the proposal on (the permission, the result, the grant)
  iunfold putPermitM at Hperm
  cases hon : E.authOn
  · -- auth off
    unfold putPermit
    icases Hperm with ⟨%Hl0, Hperm⟩
    have hRR := EtcdServer.raftRequest.spec_off hRR
    ihave Hown0' : traceutil.ownTraceOpt (some trc) false $$ [Hown0]
    · simp only [traceutil.ownTraceOpt]; iexact Hown0
    wp_apply hRR s E ρ ctx2 _ «$a1_ptr» (irrPut op)
        (fun L => kvRes γc Q (kvStateOf (kvModel ρ.kv L))) F (some trc) false rfl (apply.irrDepthOk_of_txnW_none rfl)
        (by simp [apply.dispatchKind, irrPut, apply.irrEmpty])
        $$ [Hrd Hard Hcred Header Hperm Hown0'] as %resp %err ⟨Hrd, Hard, Hown, Hres⟩
    · iframe # Hrd Hard Hcred Hown0'
      isplitr
      · rw [← isServerReqM_false]; iexact Hsrv
      isplitl [Hperm]
      · iapply putPermit_reqPropOk ρ.kv op Q γc
        unfold putPermit
        iframe Hperm
        ipureintro; exact Hl0
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %lb, %Hwire, Hok, %Lq, #HLq, %HLlb, #HQq⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader (irrPut op) hm := by
        refine (Hwire.2.2.2 ?_)
        simp [irrNoZeroEnd, apply.withHeader, irrPut, apply.irrEmpty]
      subst Hrq
      iunfold appliedOk at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, Hrcpt, %Hwf⟩
      obtain ⟨Hstep, Hfl, Hxlb, -⟩ := Hstep0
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
      icases Hpo with ⟨Hpo, Hhdr⟩
      wp_auto_lc 1
      -- the put's result, with its token
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
      (try wp_auto)
      put_end Hown
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hlgr Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, x, x', .applied log' false, skip
      iframe Hpo Hhdr Hcert HMint Hwit Hcok Hrcpt
      isplitr
      · ipureintro; exact ⟨Hstep, ⟨log', rfl⟩, Hfl' log' false rfl⟩
      isplitr
      · ipureintro; exact Hwf
      rw [Hxlb, ← HLlb]
      isplitl [HQ]
      · iexists []; iframe HQ; ipureintro
        exact ⟨fun _ => rfl, fun h => KVState.leaseMissing_zero _ (Hl0 ▸ h)⟩
      isplitr
      · iunfold hdrBoundM; ipureintro; trivial
      iintro !> %h; cases h
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        put_end Hown
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hlgr Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        isplitr
        · iexact HaE
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr⟩ | Hdep)
        · ileft
          iexists hm
          have Hrq : rq' = apply.withHeader (irrPut op) hm := by
            refine (Hwire.2.2.2 ?_)
            simp [irrNoZeroEnd, apply.withHeader, irrPut, apply.irrEmpty]
          subst Hrq
          iframe Herr
          iunfold hdrBoundM; ipureintro; trivial
        · iright; iexact Hdep
      · exact absurd rfl Hne
  · -- auth on
    ihave #Htok2' : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx2) tok) $$ []
    · iintro !> -; iapply Htok2; ipureintro; first | rfl | exact hon
    have hRR := hRR s E ρ
    rw [hon] at hRR
    ihave Hown0' : traceutil.ownTraceOpt (some trc) false $$ [Hown0]
    · simp only [traceutil.ownTraceOpt]; iexact Hown0
    wp_apply hRR ctx2 _ tok «$a1_ptr» (irrPut op)
        (putQhOn ρ.kv op γc Q) F (some trc) false rfl (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hrd Hard Hcred Header Hperm Hown0'] as %resp %err ⟨Hrd, Hard, Hown, Hres⟩
    · iframe # Hrd Hard Hcred Hown0'
      isplitl [Hperm]
      · iapply putPermitOn_reqPropOk ρ.raft ρ.kv _ _ op Q γc
          (fun _ => BIBase.Entails.rfl) $$ Hperm
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader (irrPut op) hm := by
        refine (Hwire.2.2.2 ?_)
        simp [irrNoZeroEnd, apply.withHeader, irrPut, apply.irrEmpty]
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
      icases Hpo with ⟨Hpo, Hhdr⟩
      wp_auto_lc 1
      -- the put's result, with its token
      icases putQhOn_res ρ.kv op γc Q hm Lq x.log log' skip Hmo $$ HQq with ⟨%Hlt, #HQr⟩
      -- (auth-lease S3b D3) the put applied: its lease live at the model's table (`authTie`)
      have Hlive := leaseLive_of_tie _ x.log _ op hm x.chain log' skip
        (modelOutM_true_table ρ.kv _ Lq x.log _ Hmo) Hstep.2.1
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
      (try wp_auto)
      put_end Hown
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hlgr Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, x, x', .applied log' false, skip
      iframe Hpo Hhdr Hcert HMint Hwit Hcok Hrcpt
      isplitr
      · ipureintro; exact ⟨Hstep, ⟨log', rfl⟩, Hfl' log' false rfl⟩
      isplitr
      · ipureintro; exact Hwf
      isplitl [HQ]
      · iexists kvLeasesOn ρ.kv srvAuthSt0 Lq; iframe HQ; ipureintro
        refine ⟨?_, Hlive⟩
        rintro (h | h)
        · cases h
        · exact Hlt h
      isplitr
      · iexact Hhb
      iintro !> -
      iexists Lq; iframe HpAf
      ipureintro
      exact grantedAt_of_applied ρ.kv _ Lq x.log log' skip
        (by rw [dispatchKind_withHeader, irrPut_kind]; rfl) Hmo
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        put_end Hown
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hlgr Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        isplitr
        · iexact HaE
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | Hdep)
        · ileft
          iexists hm
          have Hrq : rq' = apply.withHeader (irrPut op) hm := by
            refine (Hwire.2.2.2 ?_)
            simp [irrNoZeroEnd, apply.withHeader, irrPut, apply.irrEmpty]
          subst Hrq
          ihave Herr := appliedErr_of_M _ _ _ _ _ _ $$ Herr
          iframe Herr
          iexact Hhb
        · iright; iexact Hdep
      · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
