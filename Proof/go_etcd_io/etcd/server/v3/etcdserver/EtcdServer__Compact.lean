/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Compact.lean`. Lean-first (no Rocq
counterpart). The spec-first pilot's phase 1 (`notes/compactor-pilot-plan.md`) and M2's S3
(`notes/m2-plan.md`): the glue over `processInternalRaftRequestOnce`'s compaction variant
(M2's apply side, stage 4c, 2026-10-31: the one spec, `specOff`, at `reqPropOk`'s compaction form;
until then `specCompact`, a `sorry`), the span and the trace (`EnsureTrace`,
from a context carrying no trace), and the response's header at the store's revision.
-/
module

public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Compact
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.attribute.Bool
public import Spec.go_opentelemetry_io.otel.attribute.Int64
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnce
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__GetStartTime
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__SetStartTime
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__InsertStep
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__LogIfLong
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__AddField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__GetPhysical
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__GetRevision
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The request path's view ties the KV names' mode to the server's (`srvReqFieldsAt`, item 19). -/
theorem isServerReq_cmp (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReq (GF := GF) s E ρ ⊢ ⌜ρ.kv.cmp = E.cmp⌝ ∗ kvCertInv ρ.raft ρ.kv := by
  unfold isServerReq srvReqFieldsAt
  iintro ⟨⟨%v, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %h, #Hc, -⟩⟩, -⟩
  iframe Hc
  ipureintro; exact h

/-- The readers' view holds a certificate of the store's first two revisions (`srvReadFieldsAt`). -/
theorem isServerRead_log0 (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerRead (GF := GF) s E γr ⊢
      ∃ log₀ : mvcc.Log, srvApi.kvLogLb E.γs log₀ ∗ ⌜2 ≤ log₀.length⌝ := by
  unfold isServerRead srvReadFieldsAt
  iintro ⟨%v, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%l, #H, %Hl⟩, -⟩⟩
  iexists l
  iframe H
  ipureintro; exact Hl.1

/-- The readers' view holds the KV invariants at its names (`srvReadFieldsAt`). -/
theorem isServerRead_kvInvs (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerRead (GF := GF) s E γr ⊢ srvKVInvs E γr := by
  unfold isServerRead srvReadFieldsAt
  iintro ⟨%v, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -⟩⟩
  iexact H

/-- **`Compact`'s request is a compaction of a good shape** with no range end `[0]`. -/
theorem irrCompaction_shape (rev : w64) :
    rqShape .none (irrCompaction rev) ∧ irrNoZeroEnd (irrCompaction rev) := by
  have hk : apply.dispatchKind (irrCompaction rev) = .compaction := by
    simp [apply.dispatchKind, irrCompaction, apply.irrEmpty]
  refine ⟨⟨fun on => ⟨by rw [hk]; decide, fun h => by rw [hk] at h; cases h⟩, fun log _ => ?_⟩,
    by refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> simp_all [irrCompaction, apply.irrEmpty]⟩
  unfold apply.rqOk; rw [hk]; trivial

/-- **The result of a compaction the request path reports** (`compactResultIs`, item 2's answer): a
compaction in M2's scope is neither skipped nor rejected, so `Apply` dispatched it; the answer is
the response, owned, or an error with no trace; the trace, on success, the result's. -/
theorem compactResultIs_of (E : apply.AEnv GF) (γr : ReadNames) (rq rq' : apply.IRRModel)
    (hm : apply.HeaderModel) (F : mvcc.Log) (res : Loc) (lb : mvcc.Log) (hc : compactPropOk rq)
    (hz : irrNoZeroEnd rq) (hw : irrWireOf (apply.withHeader rq hm) rq') :
    apply.resTrace (GF := GF) res ∗ resultIsW E γr rq' F res lb ⊢ compactResultIs res := by
  have he := irrWireOf_eq rq rq' hm hw hz
  subst he
  have hk : apply.dispatchKind (apply.withHeader rq hm) = .compaction := hc.1.1
  have hna : apply.needAdminPermission (apply.withHeader rq hm) = false := hc.2.2
  iintro ⟨Htr, Hres⟩
  iunfold resultIsW at Hres
  icases Hres with ⟨%Hnn, %y, %y', %out, %Hst, Hres, -⟩
  obtain ⟨hstep, -, -, hwv⟩ := Hst
  cases out with
  | skipped => simp [apply.ApplyOut.waived] at hwv
  | rejected =>
    have h1 : apply.needAdminPermission (apply.withHeader rq hm) = true := hstep.1
    rw [hna] at h1; cases h1
  | dispatched o sk =>
    isimp only [apply.applyResultIs, apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true,
      ↓reduceIte] at Hres
    icases Hres with ⟨-, %v, #Hv, Hans, #HeI⟩
    isimp only [apply.dispatchAnswer, hk] at Hans
    icases Hans with ⟨%rp, %Hrp, Hc⟩
    iunfold compactResultIs
    isplitr
    · ipureintro; exact Hnn
    iexists v
    iframe Hv
    icases Hc with (⟨%He, Hok⟩ | ⟨%Hrr, -⟩)
    · iunfold apply.resTrace at Htr
      icases Htr with (%h | ⟨%v', #Hv', Ht⟩)
      · exact absurd h Hnn
      icombine Hv Hv' gives %Hvv
      subst Hvv
      icases Ht with (%h | Ht)
      · exact absurd He h
      iframe Ht
      ileft
      isplitr
      · ipureintro; exact He
      iexists rp
      isplitr
      · ipureintro; exact Hrp
      iright
      iunfold apply.cmpRespOk at Hok
      icases Hok with ⟨-, %cv, Hcv, %hv, Hh⟩
      iexists cv
      iframe Hcv
      iright
      iexists hv
      iexact Hh
    · obtain ⟨-, hne, ht⟩ := Hrr
      rw [ht]
      isplitr
      · iapply apply.traceRes_null
      iright
      iframe HeI
      ipureintro; exact hne

set_option hygiene false in
/-- A compaction's response `Hrsp` with its header `Hhdr` (both owned): the store's revision
(`s.kv.Rev()`) into the header, the trace's field (`Hown0`), up to the deferred calls. -/
local macro "compact_ok_tail" : tactic => `(tactic| (
  -- `s.kv.Rev()`: `KV.Rev.contract` at the handle's dynamic type, at the store invariant's read
  -- update from the readers' first floor (two revisions: the client's `kv.Compact`, 2026-11-01)
  ihave %Hsh := hshL.1 v.kv E.γ $$ Hkv
  obtain ⟨kty, kvv, Hkveq, -, -, hRevC, -⟩ := Hsh
  rw [Hkveq]
  ihave HAU := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) Hp Hr E.kv E.γ E.γs logS $$ HkS Hc0
  ihave #Hkv' : mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
  · rw [← Hkveq, Hkveq0]; iexact Hkv
  wp_apply (hRevC E.γ (srvApi.kvReadAtG E.Nx E.Cp E.γs logS)) $$ [Hmr HAU]
    as %rev ⟨Hmr, %σ, Hrdq, %Hrev⟩
  · iframe #; iframe Hmr
    iunfold srvApi.auRead at HAU
    iexact HAU
  iunfold srvApi.kvReadAtG at Hrdq
  icases Hrdq with ⟨%Hpre, #Hlc, -, -, -⟩
  have Hlen2 : 2 ≤ σ.log.length := by have := Hpre.length_le; omega
  have Hrevv : rev = W64 ((σ.log.length : Int) - 1) := by
    rw [Hrev, mvcc.api.MvccState.rev]
    show W64 ((σ.log.length - 1 : Nat) : Int) = W64 ((σ.log.length : Int) - 1)
    congr 1
    omega
  (try wp_auto)
  -- `trace.AddField(response_revision)`
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fs ⟨Hfs, -⟩
  (try wp_auto)
  wp_apply hAddField _ _ _ _ _ $$ [Hown0 Hfs] as ⟨Hown0, -⟩
  · iframe Hown0 Hfs
    ipureintro
    exact traceutil.fieldsWf_cons_int _ _ _ (.int64 _) _ traceutil.fieldsWf_nil
  (try wp_auto)))

set_option hygiene false in
/-- The return of a compaction's response (after `compact_ok_tail` and the deferred trace log, if
any): the span's `End`, then the postcondition. -/
local macro "compact_ok_post" : tactic => `(tactic| (
  wp_apply HEnd
  (try wp_auto)
  ihave ⟨Hrsp, %Hrplnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hrsp
  iStructNamed Hrsp
  iapply HΦ
  iframe Hlt Hlr Hrd Hmr
  iunfold compactOutIs
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, Hrplnn⟩
  iexists _, _, σ.log
  iframe Hhdr Hlc
  isplitl
  · iexact Header
  ipureintro
  exact ⟨by intro h; rw [h] at Hlen2; simp at Hlen2, Hlen2, by simp [Hrevv]⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem EtcdServer.Compact.wp_proof
    (hStart : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWithAttr : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hBool : «attribute».Bool.spec (GF := GF) (hG := hG))
    (hInt64 : «attribute».Int64.spec (GF := GF) (hG := hG))
    (hPhys : CompactionRequest.GetPhysical.spec (GF := GF) (hG := hG))
    (hRev : CompactionRequest.GetRevision.spec (GF := GF) (hG := hG))
    (hLogger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hEnsure : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hPIRRO0 : EtcdServer.processInternalRaftRequestOnce.spec (GF := GF) (hG := hG))
    (hGetStart : traceutil.Trace.GetStartTime.spec (GF := GF) (hG := hG))
    (hSetStart : traceutil.Trace.SetStartTime.spec (GF := GF) (hG := hG))
    (hInsert : traceutil.Trace.InsertStep.spec (GF := GF) (hG := hG))
    (hLogIfLong : traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hshL : mvcc.api.shapes.law (GF := GF))
    (hAddField : traceutil.Trace.AddField.spec (GF := GF) (hG := hG)) :
    EtcdServer.Compact.spec (GF := GF) (hG := hG) := by
  have hPIRRO := EtcdServer.processInternalRaftRequestOnce.spec_off hPIRRO0
  intro s E ρ ctx cd p r Hr1
  haveI := Hp.1
  wp_start as ⟨#Hsrv, %Hcmp, #Hsrd, Hlt, Hlr, Hrd, Hmr, #Hcred, #Hctx, #Hlib, #Hrid0, #Hspc, #Htrc, #Hlb, Hreq⟩
  ihave ⟨%logS, #Hc0, %HlogS⟩ := isServerRead_log0 s E ρ.rd $$ Hsrd
  -- the store invariant (the readers' view's KV invariants), for `s.kv.Rev()`
  ihave #Hkvi := isServerRead_kvInvs s E ρ.rd $$ Hsrd
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨-, -, -, #HkS, %Hwit, -⟩
  haveI := Hwit.2.2.1.1
  haveI := Hwit.2.2.1.2.1
  haveI := Hwit.2.2.1.2.2.1
  haveI := Hwit.2.2.1.2.2.2
  -- (Perennial 25bd32450) the named results are allocated before the defer frame
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  iunfold compactReqIs at Hreq
  icases Hreq with ⟨%rv, Hreq, %Hrv⟩
  ihave ⟨Hreq, %Hpnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
  iStructNamed Hreq
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pattr : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.«attribute» $$ []
  · iPkgInit
  ihave #Potr : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hPhys p rv.Physical' _ $$ [Physical] as Physical
  · iframe #; iframe; ipureintro; exact Hpnn
  (try wp_auto)
  wp_apply hBool as %kv1 -
  (try wp_auto)
  wp_apply hRev p rv.Revision' _ $$ [Revision] as Revision
  · iframe #; iframe; ipureintro; exact Hpnn
  (try wp_auto)
  wp_apply hInt64 as %kv2 -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨-, -⟩
  (try wp_auto)
  wp_apply hWithAttr as %opt -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨-, -⟩
  (try wp_auto)
  -- the span, over the caller's context (which carries no trace: `Htrc`, kept by `Start`)
  wp_apply (traceutil.Tracer.Start.spec_txn hStart) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, -, #Hsp, #Hspw, -, #Hlibw, -, -, #Hridw1⟩
  · iframe #; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  ihave #Htrc1 := Hctr1 $$ %none Htrc
  iunfold trace.isSpan at Hsp
  icases Hsp with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
  wp_apply time.wp_Now as %now -
  (try wp_auto)
  -- the server's read fields: the logger's and the store's (for `Logger()` and `s.kv.Rev()`)
  ihave #Hsrd' := Hsrd
  iunfold isServerRead at Hsrd'
  icases Hsrd' with ⟨%v, #Hf⟩
  iunfold srvReadFieldsAt at Hf
  icases Hf with ⟨-, -, #HkvA, #Hkv, %Hkveq0, -, -, -, -, #Hlgf, #Hlgn, -⟩
  wp_apply hLogger s v.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  -- the trace: a new one (the context carries none)
  wp_apply hEnsure ctx1 _ none false v.lg _ slice.nil $$ []
    as %ctx2 %trc ⟨⟨%Htrcnn, -⟩, Hown0, #Hct2, -, %vs2, #Hctx2t, Hctx2w, #Hspw2, #Hlibw2, #Hridw2⟩
  · iframe Hctx1t
    isplitr
    · iexact Htrc1
    isplitr
    · unfold traceutil.ownTraceOpt; itrivial
    isplitr
    · iapply traceutil.ownFields_nil
    iapply zapLoggerOk_orNil; iexact Hlgn
  ihave #Hctx2 := Hctx2w $$ Hctx1
  ihave #Hspc2 := Hspw2 $$ Hspc1
  ihave #Hlib2 := Hlibw2 $$ Hlib1
  (try wp_auto)
  -- `&pb.InternalRaftRequest{Compaction: r}`, read-only but for its header; the request's revision,
  -- read-only from here on (the caller gave it)
  ipersist Revision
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
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrCompaction rv.Revision') $$ []
  · iunfold irrNoHdrIs
    simp only [irrCompaction, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.irrField,
      apply.compactionIs]
    isplitr
    · ipureintro; exact Hirrn
    isplitr
    · have h0 : (W64 0 : w64) = 0 := by decide
      rw [h0]; iexact ID
    repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
    -- the compaction: the caller's request, at its revision
    isplitr
    · iexists p; iframe #; ipureintro; exact Hpnn
    repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
    iexists _; iframe #; try (ipureintro; simp)
  (try wp_auto)
  -- the proposal, in compaction mode's form (`compactPropOk`)
  -- (review round 1, S2-3) the revision reached, at the request's value
  ihave #Hreach : kvRevLbZ ρ.kv (sint.Z rv.Revision' + ρ.kv.cret) $$ []
  · have h : sint.Z rv.Revision' = r := by rw [← Hrv.1]; try word
    rw [h]; iexact Hlb
  -- (M2's apply side, item 6) `reqPropOk`'s compaction form: the cluster's mode on (the request
  -- view's tie), the revision reached (the caller's `kvRevLb`)
  ihave ⟨%Hkcmp, -⟩ := isServerReq_cmp s E ρ $$ Hsrv
  have hcp := compactPropOk_irrCompaction rv.Revision' (by rw [Hrv.1]; exact Hr1)
  have hsh := irrCompaction_shape rv.Revision'
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HcF00
  ihave #HcF0 : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HcF00
  -- (etcd#21401) the context carries no request id, through otel's `Start` and `EnsureTrace`
  ihave #Hrid1 := context.reqIdIs_from ctx ctx1 (W64 0) $$ Hridw1 Hrid0
  ihave #Hrid2 := context.reqIdIs_from ctx1 ctx2 (W64 0) $$ Hridw2 Hrid1
  ihave #HlgO := (show isServerRead (GF := GF) s E ρ.rd ⊢ srvLoggerOk s from by
    rw [← isServerReadM_false]; exact srvLoggerOk_of_readM false s E ρ.rd) $$ Hsrd
  ihave Htk := reqIdTok_zero ρ ctx2 $$ [$Hrid2 $Hcred]
  wp_apply hPIRRO s E ρ ctx2 _ «$a1_ptr» (irrCompaction rv.Revision') (fun _ => iprop(True)) []
      rfl (irrDepthOk_of_compactPropOk hcp)
      (by simp [apply.dispatchKind, irrCompaction, apply.irrEmpty]) $$ [Hlt Hlr Hrd Htk Header] as %res %err ⟨Hlt, Hlr, Hrd, Hres⟩
  · iframe # Hlt Hlr Hrd Htk
    isplitr
    · iunfold reqPropOk
      iright; ileft
      isplitr
      · ipureintro; exact ⟨Hkcmp.trans Hcmp, hcp, rqShape_mono _ _ hsh.1, hsh.2, rfl⟩
      iexists rv.Revision'
      isplitr
      · ipureintro; rfl
      iexact Hreach
    iexists _; iexact Header
  (try wp_auto)
  icases Hres with (⟨%Herr, %hm, %rq', %Hw, Htrr0, %lb, Hres0, -⟩ | ⟨⟨%Hrn, %Hne⟩, #HaE, -⟩)
  · -- proposed: the apply thread's result, with its trace
    subst Herr
    ihave Hcr := compactResultIs_of E ρ.rd (irrCompaction rv.Revision') rq' hm [] res lb hcp hsh.2 Hw
      $$ [$Htrr0 $Hres0]
    iunfold compactResultIs at Hcr
    icases Hcr with ⟨%Hresnn, %av, #Hav, Htrr, Hbr⟩
    simp only [show decide (res = null) = false from decide_eq_false Hresnn]
    ihave Hav2 := Hav
    iStructNamed Hav2
    (try wp_auto)
    wp_if_destruct
    · -- no trace from the apply thread: the request's own (`EnsureTrace`'s)
      rw [Hrv.2]
      (try wp_auto)
      icases Hbr with (⟨%Haerr, Hresp⟩ | ⟨%Haerr, #HaE⟩)
      · -- the compaction's response
        icases Hresp with ⟨%rp, %Hrp, Hresp⟩
        rw [Haerr, Hrp]
        (try wp_auto)
        icases Hresp with (%Hrpn | ⟨%cv, Hcv, Hhd⟩)
        · subst Hrpn
          (try wp_auto)
          rename_i rpl
          irename : (rpl ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse) : IProp GF) => Hrsp
          irename : («$r0_ptr» ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) => Hhdr
          compact_ok_tail
          compact_ok_post
        · ihave ⟨Hcv, %Hrpnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hcv
          simp only [show decide (rp = null) = false from decide_eq_false Hrpnn]
          (try wp_auto)
          icases Hhd with (%Hhn | ⟨%hv, Hhv⟩)
          · -- no header: a new one
            rw [Hhn]
            (try wp_auto)
            irename : (rp ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse) : IProp GF) => Hrsp
            irename : («$r0_ptr» ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) => Hhdr
            compact_ok_tail
            compact_ok_post
          · -- its header
            ihave ⟨Hhv, %Hhnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hhv
            simp only [show decide (cv.Header' = null) = false from decide_eq_false Hhnn]
            (try wp_auto)
            irename : (rp ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse) : IProp GF) => Hrsp
            irename : (cv.Header' ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) => Hhdr
            compact_ok_tail
            compact_ok_post
      · -- the compaction's error (the store's `ErrCompacted` or `ErrFutureRev`)
        rcases hae : av.Err' with ei | _
        · ihave #HaEi : applyErrIs (GoInterface.ok ei) $$ []
          · rw [← hae]; iexact HaE
          (try wp_auto)
          wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hlt Hlr Hrd Hmr
          iunfold compactOutIs
          iright
          isplitr
          · ipureintro; exact ⟨rfl, by simp⟩
          iexact HaEi
        · exact absurd hae Haerr
    · -- the apply thread's trace: the request's from here on (`EnsureTrace`'s dropped), its log
      -- deferred
      iunfold apply.traceRes at Htrr
      icases Htrr with (%Htn | ⟨%te, Htrc⟩)
      · exact absurd Htn Hif
      wp_apply hGetStart av.Trace' te $$ [$Htrc] as %ast Htrc
      (try wp_auto)
      wp_apply hSetStart av.Trace' te _ $$ [$Htrc] as Htrc
      (try wp_auto)
      wp_apply hInsert av.Trace' te _ _ _ slice.nil $$ [$Htrc] as Htrc
      · isplitl []
        · iapply traceutil.ownFields_nil
        ipureintro; decide
      iclear Hown0
      irename : (traceutil.ownTrace av.Trace' te : IProp GF) => Hown0
      rw [Hrv.2]
      (try wp_auto)
      icases Hbr with (⟨%Haerr, Hresp⟩ | ⟨%Haerr, #HaE⟩)
      · -- the compaction's response
        icases Hresp with ⟨%rp, %Hrp, Hresp⟩
        rw [Haerr, Hrp]
        (try wp_auto)
        icases Hresp with (%Hrpn | ⟨%cv, Hcv, Hhd⟩)
        · subst Hrpn
          (try wp_auto)
          rename_i rpl
          irename : (rpl ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse) : IProp GF) => Hrsp
          irename : («$r0_ptr» ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) => Hhdr
          compact_ok_tail
          wp_apply hLogIfLong _ _ _ $$ [$Hown0]
          (try wp_auto)
          compact_ok_post
        · ihave ⟨Hcv, %Hrpnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hcv
          simp only [show decide (rp = null) = false from decide_eq_false Hrpnn]
          (try wp_auto)
          icases Hhd with (%Hhn | ⟨%hv, Hhv⟩)
          · -- no header: a new one
            rw [Hhn]
            (try wp_auto)
            irename : (rp ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse) : IProp GF) => Hrsp
            irename : («$r0_ptr» ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) => Hhdr
            compact_ok_tail
            wp_apply hLogIfLong _ _ _ $$ [$Hown0]
            (try wp_auto)
            compact_ok_post
          · -- its header
            ihave ⟨Hhv, %Hhnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hhv
            simp only [show decide (cv.Header' = null) = false from decide_eq_false Hhnn]
            (try wp_auto)
            irename : (rp ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse) : IProp GF) => Hrsp
            irename : (cv.Header' ↦ (_ : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader) : IProp GF) => Hhdr
            compact_ok_tail
            wp_apply hLogIfLong _ _ _ $$ [$Hown0]
            (try wp_auto)
            compact_ok_post
      · -- the compaction's error (the store's `ErrCompacted` or `ErrFutureRev`)
        rcases hae : av.Err' with ei | _
        · ihave #HaEi : applyErrIs (GoInterface.ok ei) $$ []
          · rw [← hae]; iexact HaE
          (try wp_auto)
          wp_apply hLogIfLong _ _ _ $$ [$Hown0]
          (try wp_auto)
          wp_apply HEnd
          (try wp_auto)
          iapply HΦ
          iframe Hlt Hlr Hrd Hmr
          iunfold compactOutIs
          iright
          isplitr
          · ipureintro; exact ⟨rfl, by simp⟩
          iexact HaEi
        · exact absurd hae Haerr
  · -- not proposed, or no result: the error
    subst Hrn
    rw [Hrv.2]
    (try wp_auto)
    rcases err with ei | _
    · (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hlr Hrd Hmr
      iunfold compactOutIs
      iright
      isplitr
      · ipureintro; exact ⟨rfl, by simp⟩
      iexact HaE
    · exact absurd rfl Hne
end proof

end EtcdGrove
end Perennial

