/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__raftRequestFam.lean` (etcd#21401,
pr-nocrash follow-up 4: a round of `Authenticate`'s family; `EtcdServer__raftRequest.lean`'s proof,
for a family's round, over `processInternalRaftRequestOnce.specFam`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthnOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequestFam
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnceFam
public import Spec.go_opentelemetry_io.otel.trace.SpanFromContext
public import Spec.context.ValueStartTime
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__GetStartTime
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__SetStartTime
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__InsertStep
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__LogIfLong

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
/-- The success return: the round's answer, an `Authenticate`'s, and the next round's token. -/
local macro "rr_ok" : tactic => `(tactic| (
  iapply HΦ
  iframe Hrd HLg Hard
  isplitr
  · iapply applyErrIs_nil
  ileft
  isplitr
  · ipureintro; rfl
  isplitl [Hft]
  · iexists d0, γf, pre0
    iframe Hft
    ipureintro; exact Hfo'
  iexists rp, va
  rw [← Hname]
  iframe Hrp Htk
  ipureintro; exact ⟨Hresp, Hvu⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem EtcdServer.raftRequest.wp_proofFam
    (hP : EtcdServer.processInternalRaftRequestOnce.specFam (GF := GF) (hG := hG))
    (hSp : trace.SpanFromContext.spec (GF := GF) (hG := hG))
    (hV : context.ValueStartTime.spec (GF := GF) (hG := hG))
    (hGS : traceutil.Trace.GetStartTime.spec (GF := GF) (hG := hG))
    (hSS : traceutil.Trace.SetStartTime.spec (GF := GF) (hG := hG))
    (hIS : traceutil.Trace.InsertStep.spec (GF := GF) (hG := hG))
    (hLL : traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG)) :
    EtcdServer.raftRequest.specFam (GF := GF) (hG := hG) := by
  intro s E ρ γa ctx cd p name pre x o F hγa hx0 hpre hfo
  wp_start as ⟨#Hsrv, Hrd, #HlgO, HLg, Hard, #Hrid, Hft, #Hctx, #Hlib, #Hspc, #Hst, #Hirr, Hhdr, #HF⟩
  ihave #Ptrace : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace $$ []
  · iPkgInit
  ihave #Ptu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk ctx $$ Hlib
  have hon : E.authOn = true := by rw [apply.AEnv.authOn_eq, hγa]; rfl
  wp_auto
  wp_apply hP s E ρ ctx cd tok p name pre x o F hon hx0 hpre hfo $$ [Hrd HLg Hard Hft Hhdr]
    as %res %err ⟨Hrd, HLg, Hard, Hres⟩
  · iframe # Hrd HLg Hard Hft Hhdr
  (try wp_auto)
  icases Hres with (⟨%Herr, %d0, %γf, %pre0, Hft, %Hfo', HTr, %d, %rq, %F', %lb, %st, %ltw, %Hsd, Hri⟩ |
    ⟨%Hres, #HaE⟩)
  · subst Herr
    (try wp_auto)
    obtain ⟨Hsib, Hdec⟩ := Hsd
    obtain ⟨st', Hrq⟩ := famSib_rq name pre0 x d0 d rq Hfo' Hsib Hdec
    have hk : apply.dispatchKind rq = .authenticate := by
      rw [Hrq]; exact dispatchKind_irrAuthenticate name st' _
    iunfold resultIsWOn at Hri
    icases Hri with ⟨%Hnn, %y, %y', %out, %Hstep, Hres, -, -, -, -, -, Hau, -, -, -, -⟩
    rcases out with _ | _ | ⟨o', skip⟩
    · simp only [apply.applyResultIs]
      icases Hres with %Hn
      exact absurd Hn Hnn
    · simp only [apply.applyResultIs]
      ihave #Hrej := Hres
      iunfold apply.rejectedResultIs at Hrej
      icases Hrej with ⟨-, %v, #Hv, %Hv', #HerrIs⟩
      obtain ⟨HvE, -⟩ := Hv'
      ihave Hv2 := Hv
      iStructNamed Hv2
      (try wp_auto)
      rcases hve : v.Err' with ei | _
      · rw [hve] at HvE
        (try wp_auto)
        iapply HΦ
        iframe Hrd HLg Hard
        isplitr
        · rw [← hve]; iexact HerrIs
        iright
        ipureintro; exact ⟨rfl, by simp⟩
      · rw [hve] at HvE; exact absurd rfl HvE
    · simp only [apply.applyResultIs, apply.dispatchResult, or_true, ↓reduceIte]
      icases Hres with ⟨-, %v, #Hv, Hans, #HerrIs⟩
      ihave Hv2 := Hv
      iStructNamed Hv2
      (try wp_auto)
      rcases hve : v.Err' with ei | _
      · (try wp_auto)
        iapply HΦ
        iframe Hrd HLg Hard
        isplitr
        · rw [← hve]; iexact HerrIs
        iright
        ipureintro; exact ⟨rfl, by simp⟩
      · -- an `Authenticate`'s response
        ihave Hau' := authnAnsM_of_ar true E res rq o' skip v hve $$ Hau Hv
        simp only [authnAnsM, hγa]
        icases Hau' with (%Hn | ⟨%am, %rp, %va, %Hp, Hrp, %Hvu, #Htk⟩)
        · exact absurd hk Hn
        obtain ⟨Ham, Hresp⟩ := Hp
        have Hname : am.name = name := by
          rw [Hrq] at Ham
          simp only [apply.withHeader, irrAuthenticate, apply.irrEmpty, Option.some.injEq] at Ham
          rw [← Ham]
        (try wp_auto)
        wp_apply hV ctx $$ [] as %val %Hval
        · iframe #
        rcases Hval with rfl | ⟨tm, rfl⟩
        · (try wp_auto)
          rr_ok
        · simp only [interface.mkOk, ↓reduceIte]
          (try wp_auto)
          wp_if_destruct
          · (try wp_auto)
            rr_ok
          · iunfold apply.resTrace at HTr
            icases HTr with (%Hrn | ⟨%v', #Hv', HTr⟩)
            · exact absurd Hrn Hnn
            icombine Hv Hv' gives %Hvv
            subst Hvv
            icases HTr with (%He | HTr)
            · exact absurd hve He
            iunfold apply.traceRes at HTr
            icases HTr with (%Htn | ⟨%te, Htrc⟩)
            · exact absurd Htn (by simpa using Hif)
            wp_apply hGS v.Trace' te $$ [$Htrc] as %ast Htrc
            (try wp_auto)
            wp_apply hSS v.Trace' te _ $$ [$Htrc] as Htrc
            (try wp_auto)
            wp_apply hIS v.Trace' te _ _ _ slice.nil $$ [$Htrc] as Htrc
            · isplitl []
              · iapply traceutil.ownFields_nil
              ipureintro; decide
            (try wp_auto)
            wp_apply hLL v.Trace' te _ $$ [$Htrc]
            (try wp_auto)
            rr_ok
  · obtain ⟨rfl, Hne⟩ := Hres
    rcases err with ei | _
    · (try wp_auto)
      wp_apply hSp ctx cd $$ [] as %sp #Hsp
      · iframe #
      iunfold trace.isSpan at Hsp
      icases Hsp with ⟨%si, %Hsi, -, -, #HRec⟩
      subst Hsi
      (try wp_auto)
      wp_apply HRec
      (try wp_auto)
      iapply HΦ
      iframe Hrd HLg Hard
      isplitr
      · iexact HaE
      iright
      ipureintro; exact ⟨rfl, Hne⟩
    · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
