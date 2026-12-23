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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactEnv
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The readers' view, in either auth mode, holds a certificate of the store's first two revisions
(`srvReadFieldsAtM`). -/
theorem isServerReadM_log0 (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢
      ∃ log₀ : mvcc.Log, srvApi.kvLogLb E.γs log₀ ∗ ⌜2 ≤ log₀.length⌝ := by
  unfold isServerReadM srvReadFieldsAtM
  iintro ⟨%v, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%l, #H, %Hl⟩, -⟩⟩
  iexists l
  iframe H
  ipureintro; exact Hl.1

/-- A compaction's permission facts ignore the header the server stamps. -/
theorem compactPropOk_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel)
    (h : compactPropOk rq) : compactPropOk (apply.withHeader rq hm) := by
  unfold compactPropOk at h ⊢; exact h

/-- `Compact`'s request, with the header the server stamps, is of a good shape. -/
theorem irrCompaction_shapeH (rev : w64) (hm : apply.HeaderModel) :
    rqShape .none (apply.withHeader (irrCompaction rev) hm) := by
  have hk : apply.dispatchKind (apply.withHeader (irrCompaction rev) hm) = .compaction := by
    simp [apply.dispatchKind, apply.withHeader, irrCompaction, apply.irrEmpty]
  refine ⟨fun on => ⟨by rw [hk]; decide, fun h => by rw [hk] at h; cases h⟩, fun log _ => ?_⟩
  unfold apply.rqOk; rw [hk]; trivial

/-- **`Compact`'s request is a compaction of a good shape**. -/
theorem irrCompaction_shape (rev : w64) : rqShape .none (irrCompaction rev) := by
  have hk : apply.dispatchKind (irrCompaction rev) = .compaction := by
    simp [apply.dispatchKind, irrCompaction, apply.irrEmpty]
  refine ⟨fun on => ⟨by rw [hk]; decide, fun h => by rw [hk] at h; cases h⟩, fun log _ => ?_⟩
  unfold apply.rqOk; rw [hk]; trivial

/-- **The result of a compaction the request path reports** (`compactResultIs`, item 2's answer): a
compaction in M2's scope is neither skipped nor rejected, so `Apply` dispatched it; the answer is
the response, owned, or an error with no trace; the trace, on success, the result's. -/
theorem compactResultIs_of (E : apply.AEnv GF) (γr : ReadNames) (rq rq' : apply.IRRModel)
    (hm : apply.HeaderModel) (F : mvcc.Log) (res : Loc) (lb : mvcc.Log) (cl : w64) (hc : compactPropOk rq)
    (hw : rq' = apply.withHeader rq hm) :
    apply.resTrace (GF := GF) res ∗ resultIsW E γr rq' F res lb cl ⊢ compactResultIs res := by
  subst hw
  have hk : apply.dispatchKind (apply.withHeader rq hm) = .compaction := hc.1.1
  have hna : apply.needAdminPermission (apply.withHeader rq hm) = false := hc.2.2
  iintro ⟨Htr, Hres⟩
  iunfold resultIsW at Hres
  icases Hres with ⟨%Hnn, %y, %y', %out, %Hst, -, Hres, -⟩
  obtain ⟨hstep, -, -, hwv⟩ := Hst
  -- (ledger 2026-12-07) a compaction is no revocation: its step is `applyStep`
  replace hstep := apply.applyStep_of_Cl (apply.not_claimSkips_kind (by rw [hk]; decide)) hstep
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
    icases Hc with (⟨%He, Hok⟩ | ⟨%Hrr, #HcId⟩)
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
      iexact Hok
    · obtain ⟨-, hne, ht⟩ := Hrr
      rw [ht]
      isplitr
      · iapply apply.traceRes_null
      iright
      iframe HeI
      isplitr
      · ipureintro; exact hne
      icases HcId with (#H | ⟨-, #H⟩)
      · ileft; iexact H
      · iright; iexact H

/-- **The result of a compaction the request path reports, in either auth mode** (`compactResultIs_of`
over the proposer's post `resPostM`). -/
theorem compactResultIs_ofM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq rq' : apply.IRRModel)
    (hm : apply.HeaderModel) (F : mvcc.Log) (res : Loc) (L : List EntryModel) (hc : compactPropOk rq)
    (hw : rq' = apply.withHeader rq hm) :
    apply.resTrace (GF := GF) res ∗ resPostM on E ρ rq' F res L ⊢ compactResultIs res := by
  iintro ⟨Htr, Hp⟩
  iunfold resPostM at Hp
  icases Hp with ⟨%Hnn, %y, %y', %out, %Hst, %Hch, Hr1, Hr2, Hr3, Hr4, Hr5, -, -, -, -, Hr8, %Hr9, Hr6, Hr7⟩
  iapply compactResultIs_of E ρ.rd rq rq' hm F res y.log _ hc hw
  iframe Htr
  iunfold resultIsW
  isplitr
  · ipureintro; exact Hnn
  iexists y, y', out
  iframe Hr1 Hr2 Hr3 Hr4 Hr5 Hr8 Hr6 Hr7
  isplitr
  · ipureintro; exact ⟨Hst.1, Hst.2.1, rfl, Hst.2.2.1⟩
  isplitr
  · ipureintro; exact Hch
  ipureintro; exact Hr9

set_option hygiene false in
/-- A compaction's response (`apply.cmpRespOk`: the header's `Revision` owned, `HRev`): the store's revision
(`s.kv.Rev()`) into the header, the trace's field (`Hown0`), up to the deferred calls. -/
local macro "compact_ok_tail" : tactic => `(tactic| (
  -- `s.kv.Rev()`: `KV.Rev.contract` at the handle's dynamic type, at the store invariant's read
  -- update from the readers' first floor (two revisions: the client's `kv.Compact`, 2026-11-01)
  ihave %Hsh := hshL.1 v.kv E.γ $$ Hkv
  obtain ⟨kty, kvv, Hkveq, -, -, hRevC, -⟩ := Hsh
  -- (M6b-1) `KV.Rev` at the caller's `Rev` resource (`revRd E.γ rtk`), passed through
  replace hRevC := fun γ' Q => hRevC γ' rtk Q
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
  iapply HΦ
  iframe Hlt Hlr Hrd Hmr
  iunfold compactOutIs
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, Hrpnn⟩
  iexists hh, σ.log
  iframe HH Hids Hpb1 Hpb2 Hlc
  isplitr
  · ipureintro; exact Hhnn
  isplitl [HRev]
  · rw [← Hrevv]; iexact HRev
  ipureintro
  exact ⟨by intro h; rw [h] at Hlen2; simp at Hlen2, Hlen2⟩))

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
  intro s E ρ ctx cd p r rtk Hr1
  haveI := Hp.1
  wp_start as ⟨#Hsrv, #Hsrd, Hlt, Hlr, Hrd, Hmr, #Hcred, #Hctx, #Hlib, #Hspc, #Htrc, #Hlb, Hreq⟩
  imod machineClockLb_min with #Hmclk
  ihave ⟨%logS, #Hc0, %HlogS⟩ := isServerReadM_log0 ρ.kv.au s E ρ.rd $$ Hsrd
  -- the store invariant (the readers' view's KV invariants, either mode), for `s.kv.Rev()`
  ihave #Hkvi := isServerReadM_kvInvs ρ.kv.au s E ρ.rd $$ Hsrd
  ihave ⟨#HkS, %Hew⟩ := srvKVInvsM_kvStoreInv s E ρ.rd $$ Hkvi
  haveI := Hew.1
  haveI := Hew.2.1
  haveI := Hew.2.2.1
  haveI := Hew.2.2.2
  -- (Perennial 25bd32450) the named results are allocated before the defer frame
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  iunfold compactReqIs at Hreq
  icases Hreq with ⟨%rv, Hreq, %Hrv, %cdu, %cuu, Hcu⟩
  ihave ⟨Hreq, %Hpnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
  iStructNamed Hreq
  -- its unknown fields, read-only from here on (`proto.MarshalIRR` reads them; F1's fix)
  ipersist unknownFields
  imod ownSlice_persist _ _ _ $$ Hcu with #Hcu
  ihave #Hcuf := apply.ufRoIs_of_cells go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest _ _ _ $$ [unknownFields Hcu]
  · iframe unknownFields Hcu
  iclear unknownFields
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
  wp_apply (traceutil.Tracer.Start.spec_txn hStart) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, -, #Hsp, #Hspw, -, #Hlibw, -⟩
  · iframe #; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  ihave #Htrc1 := Hctr1 $$ %none Htrc
  ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
  iunfold trace.isSpanRaw at HspR
  icases HspR with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  (try wp_auto)
  -- the server's read fields: the logger's and the store's (for `Logger()` and `s.kv.Rev()`)
  ihave #Hsrd' := Hsrd
  iunfold isServerReadM at Hsrd'
  icases Hsrd' with ⟨%v, #Hf⟩
  iunfold srvReadFieldsAtM at Hf
  icases Hf with ⟨-, -, #HkvA, #Hkv, %Hkveq0, -, -, -, -, #Hlgf, #Hlgn, -⟩
  wp_apply hLogger s v.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  -- the trace: a new one (the context carries none)
  wp_apply hEnsure ctx1 _ none false v.lg _ slice.nil $$ []
    as %ctx2 %trc ⟨⟨%Htrcnn, -⟩, Hown0, #Hct2, -, %vs2, #Hctx2tW, -, Hctx2w, #Hspw2, #Hlibw2⟩
  · isplitr
    · iexact Htrc1
    isplitr
    · unfold traceutil.ownTraceOpt; itrivial
    isplitr
    · iapply traceutil.ownFields_nil
    iapply zapLoggerOk_orNil; iexact Hlgn
  ihave #Hctx2t := Hctx2tW $$ Hctx1t
  ihave #Hctx2 := Hctx2w $$ Hctx1
  ihave #Hspc2 := Hspw2 $$ Hspc1
  ihave #Hlib2 := Hlibw2 $$ Hlib1
  (try wp_auto)
  -- `&pb.InternalRaftRequest{Compaction: r}`, read-only but for its header; the request's revision,
  -- read-only from here on (the caller gave it), and its `Physical` too (kvscw-r1: `proto.Marshal` reads it)
  ipersist Revision
  ipersist Physical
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
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrCompaction rv.Revision') $$ []
  · iunfold irrNoHdrIs
    isplitr
    · simp only [irrCompaction, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField,
        apply.compactionIs, apply.compactionPhysIs]
      isplitr
      · ipureintro; exact Hirrn
      isplitr
      · have h0 : (W64 0 : w64) = 0 := by decide
        rw [h0]; iexact ID
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      -- the compaction: the caller's request, at its revision
      isplitr
      · iexists p
        isplitr
        · iexact Compaction
        isplitr
        · isplitr
          · ipureintro; exact Hpnn
          · iexact Revision
        iexists rv.Physical'
        iexact Physical
      repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
      iexists _; iframe #; try (ipureintro; simp)
    -- every `unknownFields` (F1's fix): the request's own, then each field's
    iunfold apply.irrUfNoHdrIs
    simp only [irrCompaction, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField, apply.compactionIs, apply.compactionPhysIs]
    isplitr
    · iexact Hpu0
    repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
    iexists _; iframe #; try (ipureintro; simp)
  (try wp_auto)
  -- the proposal, in compaction mode's form (`compactPropOk`)
  -- (review round 1, S2-3) the revision reached, at the request's value
  ihave #Hreach : kvRevLbZ ρ.kv (sint.Z rv.Revision' + ρ.kv.cret) $$ []
  · have h : sint.Z rv.Revision' = r := by rw [← Hrv.1]; try word
    rw [h]; iexact Hlb
  -- (M2's apply side, item 6) the proposal's compaction form, in the environment's auth mode (the
  -- `cmp` removal's Stage B: `reqPropOk`'s off, `reqPropOkOn`'s on, at any stamped header), the
  -- revision reached (the caller's `kvRevLb`)
  have hcp := compactPropOk_irrCompaction rv.Revision' (by rw [Hrv.1]; exact Hr1)
  have hsh := irrCompaction_shape rv.Revision'
  have hka : attrIdOk ρ.raft.raft.cfg (irrCompaction rv.Revision') :=
    attrIdOk_of_kind _ _ (by simp [apply.dispatchKind, irrCompaction, apply.irrEmpty])
  -- the context's token, whatever it is (`libCtxOk`'s incoming metadata)
  ihave #Hlib2' := Hlib2
  iunfold context.libCtxOk at Hlib2'
  icases Hlib2' with ⟨#Hin, -⟩
  iunfold metadata.incomingCtxOk at Hin
  icases Hin with ⟨%md, #Hmd⟩
  ihave #Htok := auth.ctxToken_of_ctxInMD ctx2 md $$ Hmd
  ihave #HtokM : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx2) (auth.mdTokenOf md)) $$ []
  · iintro !> %_; iexact Htok
  ihave Hprop : reqPropOkM ρ.kv.au ρ.raft ρ.kv (hdrBoundM true s E (auth.mdTokenOf md))
      (irrCompaction rv.Revision') (fun _ _ => iprop(True)) $$ []
  · cases ρ.kv.au
    · iunfold reqPropOkM
      isplitr
      · iapply primaryStamp_other _ _ (by simp [apply.dispatchKind, irrCompaction, apply.irrEmpty])
      isplitl
      · iexists (fun _ => iprop(True))
        isplitl
        · iunfold reqPropOk
          iright; ileft
          isplitr
          · ipureintro; exact ⟨hcp, rqShape_mono _ _ hsh, rfl⟩
          iexists rv.Revision'
          isplitr
          · ipureintro; rfl
          iexact Hreach
        ipureintro; rfl
      ipureintro; exact hka
    · iunfold reqPropOkM
      isplitr
      · iapply primaryStamp_other _ _ (by simp [apply.dispatchKind, irrCompaction, apply.irrEmpty])
      isplitl
      · iintro %hm
        iunfold reqPropOkOn
        iright; iright; iright; iright; ileft
        isplitr
        · ipureintro
          exact ⟨compactPropOk_withHeader _ hm hcp, rqShape_mono _ _ (irrCompaction_shapeH _ hm), rfl⟩
        iexists rv.Revision'
        isplitr
        · ipureintro; rfl
        iexact Hreach
      ipureintro; exact hka
  ihave Hprop := reqPropOkMC_intro _ _ _ _ _ _ $$ Hprop
  ihave Hprop := and_intro (PROP := IProp GF) true_intro .rfl $$ Hprop
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HcF00
  ihave #HcF0 : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HcF00
  wp_apply hPIRRO0 s E ρ ctx2 _ (auth.mdTokenOf md) «$a1_ptr» (irrCompaction rv.Revision') (fun _ _ => iprop(True)) iprop(True) []
      rfl (irrDepthOk_of_compactPropOk hcp) $$ [Hlt Hrd Header Hprop] as %res %err ⟨Hlt, Hrd, Hres⟩
  · iframe # Hlt Hrd Hprop
    iexists _; iexact Header
  (try wp_auto)
  icases Hres with (⟨%Herr, %hm, %rq', %Hw, Htrr0, %L, -, Hres0, -⟩ | ⟨⟨%Hrn, %Hne⟩, #HaE, -, #HpF, -⟩)
  · -- proposed: the apply thread's result, with its trace
    subst Herr
    ihave Hcr := compactResultIs_ofM ρ.kv.au E ρ (irrCompaction rv.Revision') rq' hm [] res L hcp Hw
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
      icases Hbr with (⟨%Haerr, Hresp⟩ | ⟨%Haerr, #HaE, #HcId⟩)
      · -- the compaction's response
        icases Hresp with ⟨%rp, %Hrp, Hresp⟩
        rw [Haerr, Hrp]
        (try wp_auto)
        iunfold apply.cmpRespOk at Hresp
        icases Hresp with ⟨%Hrpnn, %hh, #HH, %Hhnn, Hids, ⟨%rv0, HRev⟩, #Hpb1, #Hpb2⟩
        simp only [show decide (rp = null) = false from decide_eq_false Hrpnn]
        (try wp_auto)
        simp only [show decide (hh = null) = false from decide_eq_false Hhnn]
        (try wp_auto)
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
          iframe HaEi
          -- (hServe G4) the apply's error, identified
          iunfold cmpErrIs
          rw [← hae]
          icases HcId with (#H | #H)
          · iright; ileft; iexact H
          · iright; iright; iright; iexact H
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
      icases Hbr with (⟨%Haerr, Hresp⟩ | ⟨%Haerr, #HaE, #HcId⟩)
      · -- the compaction's response
        icases Hresp with ⟨%rp, %Hrp, Hresp⟩
        rw [Haerr, Hrp]
        (try wp_auto)
        iunfold apply.cmpRespOk at Hresp
        icases Hresp with ⟨%Hrpnn, %hh, #HH, %Hhnn, Hids, ⟨%rv0, HRev⟩, #Hpb1, #Hpb2⟩
        simp only [show decide (rp = null) = false from decide_eq_false Hrpnn]
        (try wp_auto)
        simp only [show decide (hh = null) = false from decide_eq_false Hhnn]
        (try wp_auto)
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
          iframe HaEi
          -- (hServe G4) the apply's error, identified
          iunfold cmpErrIs
          rw [← hae]
          icases HcId with (#H | #H)
          · iright; ileft; iexact H
          · iright; iright; iright; iexact H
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
      iframe HaE
      -- (hServe G4) the proposal's failure
      iunfold cmpErrIs; ileft; iexact HpF
    · exact absurd rfl Hne
end proof

end EtcdGrove
end Perennial

