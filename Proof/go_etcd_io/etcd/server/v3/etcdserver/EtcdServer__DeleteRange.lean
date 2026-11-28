/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__DeleteRange.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__End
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

set_option hygiene false in
/-- (etcd-io/etcd#22774) The deferred `trace.End()`, from the trace's ownership `H`. -/
local macro "del_end" h:ident : tactic => `(tactic| (
  ihave ⟨%vE, HtE, %HsE, -⟩ := traceutil.ownTraceOpt_split_end trc false $$ $h:ident
  wp_apply hEnd trc vE _ $$ [HtE] as -
  · iframe HtE; ipureintro; exact HsE))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem EtcdServer.DeleteRange.wp_proof
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hGK : DeleteRangeRequest.GetKey.spec (GF := GF) (hG := hG))
    (hGE : DeleteRangeRequest.GetRangeEnd.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hET : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hEnd : traceutil.Trace.End.spec (GF := GF) (hG := hG)) :
    EtcdServer.DeleteRange.spec (GF := GF) (hG := hG) := by
  intro s E ρ ctx cd tok r op Q F
  wp_start as ⟨#Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #HtokC, #Hspc, #Hst, #Hct, #HlgOk, Hlgr, #Hdel, Hnp, #HF⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  ihave #Hdel' := Hdel
  iunfold txn.deleteRangeRequestIs at Hdel'
  icases Hdel' with ⟨%Hrn, %ksl, %esl, %k, %e, %pk, #HK, #Hk, #HE, #He, -⟩
  -- (etcd-io/etcd#22774) `ctx, trace := traceutil.EnsureTrace(ctx, s.Logger(), "delete_range",
  -- key, range end)`, then `defer trace.End()` (no `Tracer.Start` here any more)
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
  wp_apply hGE r esl $$ []
  · iframe #; ipureintro; exact Hrn
  (try wp_auto)
  wp_apply wp_bytes_to_string $$ [He] as -
  · iexact He
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨Hfl, Hflc⟩
  (try wp_auto)
  wp_apply hET ctx cd none false lg _ _ $$ [Hfl Hflc]
    as %ctx1 %trc ⟨⟨%Htrcnn, -⟩, Hown0, #Hct1, #Hmd1, %vs1, #Hctx1t, Hctx1w, #Hspw, #Hlibw, #Hst1⟩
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
      exact traceutil.fieldsWf_cons_string _ _ _
        (traceutil.fieldsWf_cons_string _ _ _ traceutil.fieldsWf_nil)
    isplitl []
    · iapply zapLoggerOk_orNil; iexact Hlgn
    iright
    iapply trace.spanValOk_of_libCtxOk $$ Hlib
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  ihave #Hstc1 := Hst1 $$ Hst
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
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrDeleteRange op) $$ []
  · iunfold irrNoHdrIs
    simp only [irrDeleteRange, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.irrField]
    isplitr
    · ipureintro; exact Hirrn
    isplitr
    · have h0 : (W64 0 : w64) = 0 := by decide
      rw [h0]; iexact ID
    repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
    iexists _; iframe #; try (ipureintro; simp)
  (try wp_auto)
  -- (2026-10-20, linkv-txn stage A) the token of the delete's result
  imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
  -- the two modes differ from the proposal on (the permission, the result, the grant)
  iunfold deletePermitM at Hnp
  cases hon : E.authOn
  · -- auth off
    have hRR := EtcdServer.raftRequest.spec_off hRR
    ihave Hown0' : traceutil.ownTraceOpt (some trc) false $$ [Hown0]
    · simp only [traceutil.ownTraceOpt]; iexact Hown0
    wp_apply hRR s E ρ ctx1 _ «$a1_ptr» (irrDeleteRange op)
        (fun L => kvRes γc Q (kvStateOf (kvModel ρ.kv L))) F (some trc) false rfl (apply.irrDepthOk_of_txnW_none rfl)
        (by simp [apply.dispatchKind, irrDeleteRange, apply.irrEmpty])
        $$ [Hrd Hard Hcred Header Hnp Hown0'] as %resp %err ⟨Hrd, Hard, Hown, Hres⟩
    · iframe # Hrd Hard Hcred Hown0'
      isplitr
      · rw [← isServerReqM_false]; iexact Hsrv
      isplitl [Hnp]
      · iapply deletePermit_reqPropOk ρ.kv op Q γc $$ Hnp
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %lb, %Hwire, Hok, %Lq, #HLq, %HLlb, #HQq⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      iunfold appliedOk at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, Hrcpt, %Hwf⟩
      obtain ⟨Hstep, Hfl, Hxlb, -⟩ := Hstep0
      have Hk : apply.dispatchKind rq' = .deleteRange := by
        rw [Hwire.2.2.1]; simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty]
      have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
      iunfold apply.dispatchAnswer at Hans
      rw [Hk] at *
      icases Hans with ⟨%op', %pr, %Hop, Hpo⟩
      obtain ⟨Hop', Hresp⟩ := Hop
      subst Hresp
      ihave %Hap := apply.deleteAnswerIs_nil _ _ _ _ $$ Hpo
      obtain ⟨log', rfl⟩ := Hap
      simp only [apply.deleteAnswerIs]
      icases Hpo with ⟨Hpo, Hhdr⟩
      wp_auto_lc 1
      -- the delete's result, with its token
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
      (try wp_auto)
      del_end Hown
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hlgr Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, rq', op', x, x', .applied log' false, skip
      iframe Hpo Hhdr Hcert HMint Hwit Hcok Hrcpt
      isplitr
      rotate_left
      · isplitr
        · ipureintro; exact Hwf
        rw [Hxlb, ← HLlb]
        isplitl [HQ]
        · iexists []; iframe HQ; ipureintro; intro _; rfl
        isplitr
        · iunfold hdrBoundM; ipureintro; trivial
        iintro !> %h; cases h
      ipureintro
      refine ⟨Hwire, Hop', ?_, Hstep, ⟨log', rfl⟩,
        Hfl' log' false rfl⟩
      intro Hnz
      have Hrq : rq' = apply.withHeader (irrDeleteRange op) hm := by
        refine (Hwire.2.2.2 ?_)
        simpa [irrNoZeroEnd, apply.withHeader, irrDeleteRange, apply.irrEmpty] using Hnz
      subst Hrq
      simp [apply.withHeader, irrDeleteRange] at Hop'
      exact Hop'.symm
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        del_end Hown
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hlgr Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        iframe HaE
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr⟩ | Hdep)
        · ileft; iexists hm, rq'; iframe Herr
          isplitr
          · ipureintro; exact Hwire
          iunfold hdrBoundM; ipureintro; trivial
        · iright; iexact Hdep
      · exact absurd rfl Hne
  · -- auth on
    ihave #Htok1 : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> -
      iapply auth.ctxToken_transfer ctx ctx1 tok
      iframe Hmd1
      iapply HtokC; ipureintro; first | rfl | exact hon
    have hRR := hRR s E ρ
    rw [hon] at hRR
    ihave ⟨%Hnz0, Hnp⟩ := deletePermitOn_nz ρ.raft ρ.kv _ op Q $$ Hnp
    have HnzW : irrNoZeroEnd (irrDeleteRange op) := by
      refine ⟨?_, ?_, ?_⟩
      · intro _ h; simp [irrDeleteRange, apply.irrEmpty] at h
      · intro o h; simp only [irrDeleteRange, Option.some.injEq] at h; subst h; exact Hnz0
      · intro _ h; simp [irrDeleteRange, apply.irrEmpty] at h
    ihave Hown0' : traceutil.ownTraceOpt (some trc) false $$ [Hown0]
    · simp only [traceutil.ownTraceOpt]; iexact Hown0
    wp_apply hRR ctx1 _ tok «$a1_ptr» (irrDeleteRange op)
        (deleteQhOn ρ.kv op γc Q) F (some trc) false rfl (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hrd Hard Hcred Header Hnp Hown0'] as %resp %err ⟨Hrd, Hard, Hown, Hres⟩
    · iframe # Hrd Hard Hcred Hown0'
      isplitl [Hnp]
      · iapply deletePermitOn_reqPropOk ρ.raft ρ.kv _ _ op Q γc
          (fun _ => BIBase.Entails.rfl) $$ Hnp
      iexists _; iexact Header
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, #HLq, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, Hfail⟩)
    · subst Herr
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hstep0, Hans, #Hcert, HMint, #Hwit, Hcok, -, Hrcpt, %Hwf, -⟩
      obtain ⟨Hstep, Hfl, -, Hmo, -⟩ := Hstep0
      have Hrq : rq' = apply.withHeader (irrDeleteRange op) hm := Hwire.2.2.2 HnzW
      have Hk : apply.dispatchKind rq' = .deleteRange := by
        rw [Hwire.2.2.1]; simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty]
      have Hfl' := Hfl rfl (by unfold apply.isFloorKind; rw [Hk])
      iunfold apply.dispatchAnswer at Hans
      rw [Hk] at *
      icases Hans with ⟨%op', %pr, %Hop, Hpo⟩
      obtain ⟨Hop', Hresp⟩ := Hop
      subst Hresp
      ihave %Hap := apply.deleteAnswerIs_nil _ _ _ _ $$ Hpo
      obtain ⟨log', rfl⟩ := Hap
      simp only [apply.deleteAnswerIs]
      icases Hpo with ⟨Hpo, Hhdr⟩
      wp_auto_lc 1
      -- the delete's result, with its token
      rw [Hrq] at Hmo
      iunfold deleteQhOn at HQq
      icases grantedRes_applied ρ.kv _ γc Q Lq x.log log' skip
        (by rw [dispatchKind_withHeader, irrDeleteRange_kind]; rfl) Hmo $$ HQq with ⟨%Hlt, #HQr⟩
      have Hga := grantedAt_of_applied ρ.kv _ Lq x.log log' skip
        (by rw [dispatchKind_withHeader, irrDeleteRange_kind]; rfl) Hmo
      rw [← Hrq] at Hga
      imod kvRes_take γc Q _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
      (try wp_auto)
      del_end Hown
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hlgr Hard
      ileft
      isplitr
      · ipureintro; rfl
      iexists hm, rq', op', x, x', .applied log' false, skip
      iframe Hpo Hhdr Hcert HMint Hwit Hcok Hrcpt
      isplitr
      rotate_left
      · isplitr
        · ipureintro; exact Hwf
        isplitl [HQ]
        · iexists kvLeasesOn ρ.kv srvAuthSt0 Lq; iframe HQ; ipureintro
          rintro (h | h)
          · cases h
          · exact Hlt h
        isplitr
        · iexact Hhb
        iintro !> -
        iexists Lq; iframe HpAf; ipureintro; exact Hga
      ipureintro
      refine ⟨Hwire, Hop', ?_, Hstep, ⟨log', rfl⟩,
        Hfl' log' false rfl⟩
      intro Hnz
      have Hrq : rq' = apply.withHeader (irrDeleteRange op) hm := by
        refine (Hwire.2.2.2 ?_)
        simpa [irrNoZeroEnd, apply.withHeader, irrDeleteRange, apply.irrEmpty] using Hnz
      subst Hrq
      simp [apply.withHeader, irrDeleteRange] at Hop'
      exact Hop'.symm
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        del_end Hown
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hlgr Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        iframe HaE
        icases Hfail with (⟨%hm, %rq', %Hwire, Herr, #Hhb⟩ | Hdep)
        · ihave Herr := appliedErr_of_M _ _ _ _ _ _ $$ Herr
          ileft; iexists hm, rq'; iframe Herr
          isplitr
          · ipureintro; exact Hwire
          iexact Hhb
        · iright; iexact Hdep
      · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
