/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__raftRequest.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PublishFloor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnce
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
/-- The success return: the apply's answer, dispatched, no error. -/
local macro "rr_ok" : tactic => `(tactic| (
  iapply HΦ
  iframe Hrd Hard
  ileft
  isplitr
  · ipureintro; rfl
  iexists hm, rq', L
  isplitr
  · ipureintro; exact Hwire
  iframe HL HpAf Hhb
  isplitr [HQL]
  · iunfold appliedOkM
    iexists y, y', o, skip
    iframe Hcert HMint Hwit Hok
    isplitr
    · ipureintro; exact ⟨Hstep.1, Hstep.2.1, Hstep.2.2.1, Hstep.2.2.2, Hadm⟩
    isplitl [Hans]
    · iapply (apply.dispatchAnswer_nil_tr _ _ _ _ v.Trace' _ _)
      rw [← hve]
      iexact Hans
    iframe Hau' Hrcp
    isplitr
    · ipureintro; exact Hlwf
    isplitl [Hga']
    · iexact Hga'
    isplitl [Hva']
    · iexact Hva'
    isplitl [Hla']
    · iexact Hla'
    iexact Hqa'
  iexact HQL))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Retain the requested-log bound when the caller supplies the publishing permission. -/
theorem EtcdServer.raftRequest.wp_proofFloor (floor : Bool)
    (hP : EtcdServer.processInternalRaftRequestOnce.specFloor (GF := GF) (hG := hG) floor)
    (hSp : trace.SpanFromContext.spec (GF := GF) (hG := hG))
    (hV : context.ValueStartTime.spec (GF := GF) (hG := hG))
    (hGS : traceutil.Trace.GetStartTime.spec (GF := GF) (hG := hG))
    (hSS : traceutil.Trace.SetStartTime.spec (GF := GF) (hG := hG))
    (hIS : traceutil.Trace.InsertStep.spec (GF := GF) (hG := hG))
    (hLL : traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG)) :
    EtcdServer.raftRequest.specFloor (GF := GF) (hG := hG) floor := by
  intro s E ρ ctx cd tok p rq Qh P F Hid0 Hdpt
  wp_start as ⟨#Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #Htok, #Hspc, #Hst, Hirr, Hok, #HF⟩
  ihave #Ptrace : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace $$ []
  · iPkgInit
  ihave #Ptu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  wp_auto
  wp_apply hP s E ρ ctx cd tok p rq Qh P F Hid0 Hdpt $$ [Hrd Hard Hcred Hirr Hok] as %res %err ⟨Hrd, Hard, Hres⟩
  · iframe # Hrd Hard Hcred Hirr Hok
  (try wp_auto)
  icases Hres with (⟨%Herr, %hm, %rq', %Hwire, HTr, %L, #HL, Hri, #HpAf, HQL, #Hhb⟩ | ⟨%Hres, #HaE, #HpE, #HpF, Hdep, #HnA, Hback⟩)
  · subst Herr
    (try wp_auto)
    iunfold resPostM at Hri
    icases Hri with ⟨%Hnn, %y, %y', %out, %Hstep, %Hao, Hres, #Hcert, HMint, #Hwit, Hok, #HtM, #HrP, #Hqa, Hau, #Hrcp, %Hlwf, Hga, Hva⟩
    rcases out with _ | _ | ⟨o, skip⟩
    · simp only [apply.applyResultIs]
      icases Hres with %Hn
      exact absurd Hn Hnn
    · simp only [apply.applyResultIs]
      ihave #Hrej := Hres
      ihave #Hres' := Hrej
      iunfold apply.rejectedResultIs at Hres'
      icases Hres' with ⟨-, %v, #Hv, %Hv', #HerrIs⟩
      obtain ⟨HvE, -⟩ := Hv'
      ihave Hv2 := Hv
      iStructNamed Hv2
      (try wp_auto)
      rcases hve : v.Err' with ei | _
      · rw [hve] at HvE
        (try wp_auto)
        iapply HΦ
        iframe Hrd Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, by simp⟩
        isplitr
        · rw [← hve]; iexact HerrIs
        ileft
        iexists hm, rq'
        iframe Hhb
        isplitr
        · ipureintro; exact Hwire
        ihave #HaT := authnErrM_of_admin (GF := GF) ρ.kv.au E rq' (GoInterface.ok ei) (apply.applyStepCl_out (fun _ h => by cases h) Hstep.1).1
        iapply (appliedErrM_intro ρ.kv.au E ρ rq' F _ (Qh hm) res v L y y' .rejected hve Hnn Hstep Hao) $$
          HL Hv [] Hcert HMint HtM HrP HQL HaT
        simp only [apply.applyResultIs]
        iexact Hrej
      · rw [hve] at HvE; exact absurd rfl HvE
    · simp only [apply.applyResultIs, apply.dispatchResult, _root_.or_true, ↓reduceIte]
      icases Hres with ⟨-, %v, #Hv, Hans, #HerrIs⟩
      ihave Hv2 := Hv
      iStructNamed Hv2
      (try wp_auto)
      rcases hve : v.Err' with ei | _
      · (try wp_auto)
        iapply HΦ
        iframe Hrd Hard
        iright
        isplitr
        · ipureintro; exact ⟨rfl, by simp⟩
        isplitr
        · rw [← hve]; iexact HerrIs
        ileft
        iexists hm, rq'
        iframe Hhb
        isplitr
        · ipureintro; exact Hwire
        ihave #HaT := authnErrM_of_ar (GF := GF) ρ.kv.au E res rq' o skip v (GoInterface.ok ei) hve (by simp) $$ Hau Hv
        iapply (appliedErrM_intro ρ.kv.au E ρ rq' F _ (Qh hm) res v L y y' (.dispatched o skip) hve Hnn
          Hstep Hao) $$ HL Hv [Hans] Hcert HMint HtM HrP HQL HaT
        simp only [apply.applyResultIs, apply.dispatchResult, _root_.or_true, ↓reduceIte]
        isplitr
        · ipureintro; exact Hnn
        iexists v
        rw [hve]
        iframe Hv Hans
        rw [← hve]
        iexact HerrIs
      · -- (ledger 2026-12-07) no error: no skipped revocation (a skipped one is answered `ErrNotPrimary`), so
        -- the step the waiter learns (`applyStepCl`) is `applyStep`
        rcases apply.applyStepCl_cases Hstep.1 with Hst1 | ⟨hc, ⟨sk, hsk⟩, -⟩
        rotate_left
        · cases hsk
          iapply (apply.dispatchAnswer_nil_notSkip _ _ _ _ _ hc.2.1)
          rw [← hve]; iexact Hans
        replace Hstep := And.intro Hst1 Hstep.2
        -- (E3x) no error: an admin request's step succeeded
        ihave %Hadm := adminDoneM_of_tie ρ.kv.au ρ.kv rq' L res o skip v hve $$ HtM Hv
        -- (C1's A3) an `Authenticate`'s response
        ihave Hau' := authnAnsM_of_ar ρ.kv.au E res rq' o skip v hve $$ Hau Hv
        -- (#102 item 5) an auth query's reply
        ihave #Hqa' := apply.authQueryAnsIs_of_ar res rq' _ o skip v hve $$ Hqa Hv
        ihave Hga' := grantAnsM_of_ar E res rq' o skip v hve $$ Hga Hv
        ihave ⟨Hva', Hla'⟩ := opAnsM_of_ar E (kvLeases ρ.kv L).ids _ res rq' o skip v hve $$ Hva Hv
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
          · -- the result's trace, handed over by the apply thread (`apply.resTrace`)
            iunfold apply.resTrace at HTr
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
      ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
      iunfold trace.isSpanRaw at HspR
      icases HspR with ⟨%si, %Hsi, -, -, #HRec, -⟩
      subst Hsi
      (try wp_auto)
      wp_apply HRec
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hard
      iright
      isplitr
      · ipureintro; exact ⟨rfl, Hne⟩
      isplitr
      · iexact HaE
      iright; iframe HpE HpF Hdep HnA Hback
    · exact absurd rfl Hne

theorem EtcdServer.raftRequest.wp_proof
    (hP : EtcdServer.processInternalRaftRequestOnce.spec (GF := GF) (hG := hG))
    (hSp : trace.SpanFromContext.spec (GF := GF) (hG := hG))
    (hV : context.ValueStartTime.spec (GF := GF) (hG := hG))
    (hGS : traceutil.Trace.GetStartTime.spec (GF := GF) (hG := hG))
    (hSS : traceutil.Trace.SetStartTime.spec (GF := GF) (hG := hG))
    (hIS : traceutil.Trace.InsertStep.spec (GF := GF) (hG := hG))
    (hLL : traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG)) :
    EtcdServer.raftRequest.spec (GF := GF) (hG := hG) := by
  exact EtcdServer.raftRequest.wp_proofFloor false hP hSp hV hGS hSS hIS hLL

end proof

end EtcdGrove
end Perennial
