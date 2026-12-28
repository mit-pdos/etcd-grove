/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__dispatch
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Alarm
public import Spec.errors.Is
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.ApplySecObserve
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

set_option hygiene false in
/-- Persist the result struct `ar` (all stores done) and split it into its fields (read-only
from now on: the deferred metrics read `Resp` and `Err`). -/
local macro "persist_ar" : tactic => `(tactic| (
  ihave ⟨H0, %hn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  ipersist H0
  ihave #H0' := H0
  iStructNamed H0'))

set_option hygiene false in
/-- A warning's precondition (#81 F1, F5): the logger, a fresh stringer `s` of the decoded request
`ip` (`Hirr`) with its unknown fields (`Hufw`, F7), the reply's lent resources `HPw` and what the warning takes of the reply (`Hdw`). -/
local macro "warn_pre" s:ident Hs:ident : tactic => `(tactic| (
  isplitr
  · iexact HlgN
  isplitl [$Hs:ident]
  · iexists $s:ident, ip
    iframe $Hs:ident
    isplitr
    · ipureintro; exact ⟨rfl, Hipn⟩
    iexists rq
    iframe Hirr Hufw
  isplitl [HPw]
  · iexact HPw
  iexact Hdw))

set_option hygiene false in
/-- The deferred metrics with `success` (`ar.Err == nil`), lending `Pw` to the warning. -/
local macro "ok_path" Pw:term : tactic => `(tactic| (
  wp_apply (time.wp_Since _) $$ [Hmclk] as %d -
  all_goals try iexact Hmclk
  wp_apply hASO $$ []
  · ipureintro; exact ⟨by decide, by first | exact Hop | decide⟩
  wp_alloc s1 as Hs1
  wp_auto
  wp_apply (hWER _ _ _ _ _ _ $Pw) $$ [Hs1 HPw] as HPw
  · warn_pre s1 Hs1))

set_option hygiene false in
/-- The deferred metrics of a result whose reply is the nil interface (`ar` as allocated). -/
local macro "ok_path_nil" : tactic => `(tactic| (
  ihave HPw : iprop(True) $$ []
  · itrivial
  ihave #Hdw := apply.warnRespOk_nil (GF := GF) iprop(True)
  wp_apply (time.wp_Since _) $$ [Hmclk] as %d -
  all_goals try iexact Hmclk
  wp_apply hASO $$ []
  · ipureintro; exact ⟨by decide, by first | exact Hop | decide⟩
  wp_alloc s1 as Hs1
  wp_auto
  wp_apply (hWER _ _ _ _ _ _ iprop(True)) $$ [Hs1 HPw]
  · warn_pre s1 Hs1))

set_option hygiene false in
/-- The failure's warning (`WarnOfFailedRequest`), with a fresh stringer of the request. -/
local macro "wfr_step" Pw:term : tactic => `(tactic| (
  wp_alloc s2 as Hs2
  wp_auto
  wp_apply (hWFR _ _ _ _ _ $Pw) $$ [Hs2 HPw] as HPw
  · warn_pre s2 Hs2))

set_option hygiene false in
/-- The deferred metrics with `ar.Err` not nil: `errors.Is(ar.Err, ErrCompacted)`, then the
warnings (the failure's if not `success`). -/
local macro "err_path" Pw:term : tactic => `(tactic| (
  ihave #HeIu := applyErrIs_tree _ $$ HeI
  ihave ⟨%S, %M, #Htree, %HS⟩ := HeIu $$ %(GoInterface.ok ec)
  wp_apply (hIs S M _ (GoInterface.ok ec) (fun tii h => by cases h; exact Hecl.1)
    (HS.2 (fun tii h => by cases h; exact Hecl.1)))
    $$ [] as %b -
  · iframe Htree; ipureintro; exact HS.1
  wp_apply (time.wp_Since _) $$ [Hmclk] as %d -
  all_goals try iexact Hmclk
  wp_apply hASO $$ []
  · ipureintro; exact ⟨by decide, by first | exact Hop | decide⟩
  wp_alloc s1 as Hs1
  wp_auto
  wp_apply (hWER _ _ _ _ _ _ $Pw) $$ [Hs1 HPw] as HPw
  · warn_pre s1 Hs1
  cases b <;> (try wp_auto) <;> (try wfr_step $Pw)))

set_option hygiene false in
/-- The deferred metrics, whatever `ar.Err`, lending `Pw` (`HPw`, `Hdw`) to the warnings. -/
local macro "dtail" : tactic => `(tactic| (
  cases err <;> (try wp_auto) <;> first | ok_path Pw | err_path Pw))

set_option hygiene false in
/-- The half of the live set and the rest buckets of a request that is not a grant dispatched with
`v3` (the lease-grant stage): as they were. -/
local macro "grant_same" : tactic => `(tactic| (
  isplitl [HLt]
  · first
      | rw [apply.grantIds_noV3, apply.revokeIds_noV3]
      | rw [apply.grantIds_nonGrant _ _ _ _ (by simp [hk]),
          apply.revokeIds_nonRevoke _ _ _ _ (by simp [hk])]
    iexact HLt
  isplitl [HEv]
  · first
      | rw [apply.grantIds_noV3]
      | rw [apply.grantIds_nonGrant _ _ _ _ (by simp [hk])]
    iexact HEv
  isplitl [Hrv]
  · iexact Hrv
  isplitl [HRO]
  · iexists (apply.grantTTLW rq)
    isplitr
    · ipureintro
      first
        | exact ⟨apply.grantTTLOk_w rq, apply.grantTTLMt_v2 _ _ _ _⟩
        | exact ⟨apply.grantTTLOk_w rq, apply.grantTTLMt_kind _ _ _ _ _ (by simp [hk])⟩
    first
      | rw [apply.grantRest_noV3, apply.revokeRest_noV3]
      | rw [apply.grantRest_nonGrant _ _ _ _ _ (by simp [hk]),
          apply.revokeRest_nonRevoke _ _ _ _ _ (by simp [hk])]
    first
      | iexact HRO
      | (rw [apply.restAfter_noAlarm_noV3 _ _ zClusterVersionSet zClusterMemberAttrSet]; iexact HRO)
      | (rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk])]; iexact HRO)
      | (rw [apply.restAfter_alarm _ _ _ hk hs]; iexact HRO)
  isplitr
  · ipureintro
    first
      | exact apply.grantOutOk_noV3 _ _ _ _
      | exact apply.grantOutOk_nonGrant _ _ _ _ _ (by simp [hk])))

/-- `dispatchNoEff` at an unchanged log and rest state, for a kind that is no compaction, grant or
revoke (the cluster setters, given that their effect is the identity). -/
theorem apply.dispatchNoEff_rest (c : apply.Chain) (rq : IRRModel) (v3 : Bool) (log : mvcc.Log)
    (crev : Int) (T : List w64) (rs : apply.RestM) (o : apply.Outcome)
    (hl : o.logAfter log = log) (hrest : apply.restAfter rq v3 rs = rs)
    (hc : dispatchKind rq ≠ .compaction) (hg : dispatchKind rq ≠ .leaseGrant)
    (hr : dispatchKind rq ≠ .leaseRevoke) :
    apply.dispatchNoEff c rq v3 log crev T rs o :=
  ⟨hl, apply.dispatchCrev_nonCmp c rq v3 crev hc,
    by rw [apply.grantIds_nonGrant _ _ _ _ hg, apply.revokeIds_nonRevoke _ _ _ _ hr],
    fun t => by
      rw [hrest, apply.grantRest_nonGrant _ _ _ _ _ hg, apply.revokeRest_nonRevoke _ _ _ _ _ hr]⟩

/-- A request that is neither a cluster setter nor a compaction, grant or revoke leaves the rest state. -/
theorem apply.restAfter_kind (rq : IRRModel) (v3 : Bool) (r : apply.RestM)
    (h1 : dispatchKind rq ≠ .clusterVersionSet) (h2 : dispatchKind rq ≠ .clusterMemberAttrSet)
    (h3 : dispatchKind rq ≠ .alarm) :
    apply.restAfter rq v3 r = r := by
  have e1 : rq.clusterVersionSet = none := by
    cases h : rq.clusterVersionSet with
    | none => rfl
    | some _ => exact absurd (by simp [dispatchKind, h]) h1
  have e2 : rq.clusterMemberAttrSet = none := by
    cases h : rq.clusterMemberAttrSet with
    | none => rfl
    | some _ => exact absurd (by simp [dispatchKind, e1, h]) h2
  exact apply.restAfter_other rq v3 r e1 e2 h3

/-- (T10 step 2) `dispatchNoEff` of a request of a kind with no model effect but its log's, from
the outcome's log fact. -/
theorem apply.dispatchNoEff_plain (c : apply.Chain) (rq : IRRModel) (v3 : Bool) (log : mvcc.Log)
    (crev : Int) (T : List w64) (rs : apply.RestM) (o : apply.Outcome)
    (hl : o.logAfter log = log)
    (h1 : dispatchKind rq ≠ .clusterVersionSet) (h2 : dispatchKind rq ≠ .clusterMemberAttrSet)
    (hc : dispatchKind rq ≠ .compaction) (hg : dispatchKind rq ≠ .leaseGrant)
    (hr : dispatchKind rq ≠ .leaseRevoke) (ha : dispatchKind rq ≠ .alarm) :
    apply.dispatchNoEff c rq v3 log crev T rs o :=
  ⟨hl, apply.dispatchCrev_nonCmp c rq v3 crev hc,
    by rw [apply.grantIds_nonGrant _ _ _ _ hg, apply.revokeIds_nonRevoke _ _ _ _ hr],
    fun t => by
      rw [apply.restAfter_kind rq v3 rs h1 h2 ha, apply.grantRest_nonGrant _ _ _ _ _ hg,
        apply.revokeRest_nonRevoke _ _ _ _ _ hr]⟩

set_option hygiene false in
/-- An arm of a request that is no rest-bucket write: the write resources are the ordinary ones (`ccOk`). -/
local macro "ord_kv" : tactic => `(tactic| (
  obtain rfl : cc = false := hccO (by rw [hk]; decide)
  ihave Hkv := apply.kvOwnPreO_false _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv))

set_option hygiene false in
/-- (T10 step 2) The no-lock outcome changed none of the server's models (`dispatchNoEff`): for a
plain kind, from the outcome's log fact (`hN.1`, or `rfl` for the unchanged log). -/
local macro "noeff" : tactic => `(tactic| (
  first
  | exact apply.dispatchNoEff_plain _ _ _ _ _ _ _ _ hN.1 (by simp [hk]) (by simp [hk])
      (by simp [hk]) (by simp [hk]) (by simp [hk]) (by simp [hk])
  | exact apply.dispatchNoEff_plain _ _ _ _ _ _ _ _ rfl (by simp [hk]) (by simp [hk])
      (by simp [hk]) (by simp [hk]) (by simp [hk]) (by simp [hk])
  | (obtain ⟨e, rfl⟩ := hN
     exact ⟨rfl, apply.dispatchCrev_nonCmp _ _ _ _ (by simp [hk]),
       by rw [apply.grantIds_rejected, apply.revokeIds_rejected],
       fun t => by
         rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk]), apply.grantRest_rejected,
           apply.revokeRest_rejected]⟩)
  | exact ⟨apply.cmpOutcome_logAfter c log, by rw [hcr]; exact hN,
      by rw [apply.grantIds_nonGrant _ _ _ _ (by simp [hk]), apply.revokeIds_nonRevoke _ _ _ _ (by simp [hk])],
      fun t => by
        rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk]),
          apply.grantRest_nonGrant _ _ _ _ _ (by simp [hk]), apply.revokeRest_nonRevoke _ _ _ _ _ (by simp [hk])]⟩))

set_option hygiene false in
/-- `cPost true` at `dispatchNoEff` from `HPP : Post ∨ (Pre ∗ ⌜φ⌝)`, or `HPP` already at it. -/
local macro "cpost_fin" : tactic => `(tactic| (
  first
  | iexact HPP
  | (simp only [apply.cPost, ↓reduceIte]
     icases HPP with (HP | ⟨HP, %hN⟩)
     · ileft; iexact HP
     · iright; iframe HP; ipureintro; exact ⟨by simp [hk], by noeff⟩)))

set_option hygiene false in
/-- `HPP : cPost v3 Pre Post φ` restated at `dispatchNoEff` (a request that leaves the KV as it is). -/
local macro "cpost_gen " φ:term : tactic => `(tactic| (
  ihave HPP : iprop(apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq v3 log crev T rs (Outcome.applied log false))) $$ [HPP]
  · iapply (apply.cPost_mono v3 Pre Post $φ
      (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq v3 log crev T rs (Outcome.applied log false))
      (fun h => And.intro (by simp [hk]) (apply.dispatchNoEff_rest _ _ _ _ _ _ _ _ rfl
        (by first | (simp only [apply.restAfter, hs]; exact h)
                  | (simp only [apply.restAfter, zClusterVersionSet, hs]; exact h))
        (by simp [hk]) (by simp [hk]) (by simp [hk]))))
    iexact HPP))

set_option hygiene false in
/-- The postcondition for a request that leaves the KV and the chain as they are. -/
local macro "fin_same" : tactic => `(tactic| (
  (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
  iframe Htt Hrt Hres
  rw [apply.dispatchCrev_nonCmp c rq _ crev (by simp [hk])]
  iframe Hco
  iexists (GoInterface.ok ai), c, (Outcome.applied log false)
  simp only [apply.Outcome.logAfter]
  iframe Ha Hs Hkv
  try (isplitr; (ileft; ipureintro; simp))
  grant_same
  isplitl [HPP]
  · cpost_fin
  isplitr
  · ipureintro; simp [apply.kvFloorOk, apply.isFloorKind, apply.dispatchStepCl, apply.claimSkips, apply.dispatchStep, apply.chainAfterAt, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
  isplitl []
  · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
  isplitl []
  · iapply (apply.grantRes_not_grant _ _ _ _ (by simp [hk]))
  isplitl []
  · iapply (apply.opAnsR_other _ _ _ _ _ (by simp [hk]) (by simp [hk]))
  first | isplitl [Htrc] | isplitl []
  · iapply apply.resTrace_of $$ H0
    first | iexact Htrc | iapply apply.traceRes_null
  simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.true_or, _root_.or_true, ↓reduceIte]
  iframe %hn
  iexists _
  iframe H0
  isplitl; rotate_left
  · first | iexact HeI | iapply applyErrIs_nil
  simp only [apply.dispatchAnswer, hk]))

set_option hygiene false in
/-- The postcondition for a request whose outcome `oc` is the chain's (`Hst`). -/
local macro "fin_kv" : tactic => `(tactic| (
  (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
  iframe Htt Hrt Hres
  rw [apply.dispatchCrev_nonCmp c rq _ crev (by simp [hk])]
  iframe Hco
  iexists (GoInterface.ok ai), c, oc
  iframe Ha Hs Hkv
  try (isplitr; (ileft; ipureintro; simp))
  grant_same
  isplitl [HPP]
  · cpost_fin
  isplitr
  · ipureintro
    refine ⟨?_, apply.chainAfterAt_other (by simp [hk]), ?_⟩
    · refine apply.dispatchStepCl_of (apply.not_claimSkips_kind (by simp [hk])) ?_; simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind,
        Bool.false_eq_true, _root_.or_self, ↓reduceIte]
      first | exact Hst.1 | exact Hst
    · first | exact fun _ _ => Hst.2 | simp [apply.kvFloorOk, apply.isFloorKind, hk]
  isplitl []
  · iintro %_; iexact Hcls
  isplitl []
  · iapply (apply.grantRes_not_grant _ _ _ _ (by simp [hk]))
  isplitl []
  · iapply (apply.opAnsR_other _ _ _ _ _ (by simp [hk]) (by simp [hk]))
  first | isplitl [Htrc] | isplitl []
  · iapply apply.resTrace_of $$ H0
    first | iexact Htrc | iapply apply.traceRes_null
  simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
  iframe %hn
  iexists _
  iframe H0
  isplitl; rotate_left
  · first | iexact HeI | iapply applyErrIs_nil
  simp only [apply.dispatchAnswer, hk]))

set_option hygiene false in
/-- (Lease timing S5 stage B, the claim tie's ghost) The apply thread's claim, unchanged by a request other than
`LeasePrimary` (`claimNext_other`, from `hk`) or without `v3` (`claimNext_false`), and its lease-primary resource, given
back. -/
local macro "claim_fin" : tactic => `(tactic| (
  (try (have hkLP : dispatchKind rq ≠ .leasePrimary := by simp [hk]
        rw [apply.claimNext_other hkLP]))
  (try rw [apply.claimNext_false])
  iframe Hcl Hlr))

set_option hygiene false in
/-- A case of the second `switch` at the join point (`R` of the `wp_join` below): `ar` (made
read-only) and `op` as computed, then the postcondition of `dispatch` at `ar`. -/
local macro "join_ar" : tactic => `(tactic| (
  wp_join_done
  persist_ar
  imodintro
  iexists _, _, _, _, _
  iframe a r ar op H0 HeI
  -- (prove-etcdserver, 2026-11-20) `op` is a literal operation name: valid UTF-8, for the metrics
  isplitr
  · ipureintro; decide
  claim_fin))

-- (the unused-variables linter walks the whole info tree of this long proof: 10-15s of
-- the build of this module, which is on the build's critical path)
set_option linter.unusedVariables false in
set_option maxHeartbeats 10000000 in
theorem apply.uberApplier.dispatch.wp_proof
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hAlarm : apply.uberApplier.Alarm.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG)) :
    apply.uberApplier.dispatch.spec (GF := GF) (hG := hG) := by
  intro E Ch p opts c a r rq skip v3 cc log F Pre Q Post rs info crev T U cl
  wp_start as ⟨#Hu, #Hw, Hres, Ha, #Hs, Hkv, #Hcp, %Hok, %Hwin, #Hcpr, #Hgp, HLt, HEv, #HGf, Hrv, %HcE, #HF,
    Htt, HFS, HSp, %Hrr, %Hcc, HRO, Hco, Hcl, Hlr, Hlw, Hle, Hge⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hu' := Hu
  iunfold apply.uberIs at Hu'
  icases Hu' with ⟨%Hpn, #Hopts, #Hlg, #Has, #Hwad, %base, #Hbase, #Hbs, -, -, #Hlpf, #Hlp⟩
  ihave #Hopts' := Hopts
  iunfold apply.backendOptsOk at Hopts'
  icases Hopts' with ⟨#HlgN, -⟩
  ihave #Hw' := Hw
  iunfold apply.irrWrapperFullIs at Hw'
  icases Hw' with ⟨%Hrn, %ip, #Hip, #Hirr, #Hufw, #Hskip, %Hutf8⟩
  -- `Hirr` the full predicate (the warnings'), `Hirr'` the applier's view of it
  ihave #Hirr' := apply.internalRaftRequestFullIs_weak _ _ $$ Hirr
  iunfold apply.internalRaftRequestIs at Hirr'
  icases Hirr' with ⟨%Hipn, #FID, ⟨%lHd, #FHd, #HHd⟩, ⟨%lRa, #FRa, #HRa⟩, ⟨%lPu, #FPu, #HPu⟩,
    ⟨%lDe, #FDe, #HDe⟩, ⟨%lTx, #FTx, #HTx⟩, ⟨%lCo, #FCo, #HCo⟩, ⟨%lLG, #FLG, #HLG⟩,
    ⟨%lLR, #FLR, #HLR⟩, ⟨%lAl, #FAl, #HAl⟩, ⟨%lLC, #FLC, #HLC⟩, #FLRC, ⟨%lLP, #FLP, #HLP⟩, ⟨%lAE, #FAE, #HAE⟩,
    ⟨%lAD, #FAD, #HAD⟩, ⟨%lAS, #FAS, #HAS⟩, ⟨%lAu, #FAu, #HAu⟩, ⟨%lUA, #FUA, #HUA⟩,
    ⟨%lUD, #FUD, #HUD⟩, ⟨%lUG, #FUG, #HUG⟩, ⟨%lUC, #FUC, #HUC⟩, ⟨%lUGR, #FUGR, #HUGR⟩,
    ⟨%lURR, #FURR, #HURR⟩, ⟨%lUL, #FUL, #HUL⟩, ⟨%lRL, #FRL, #HRL⟩, ⟨%lRA, #FRA, #HRA⟩,
    ⟨%lRD, #FRD, #HRD⟩, ⟨%lRG, #FRG, #HRG⟩, ⟨%lRGP, #FRGP, #HRGP⟩, ⟨%lRRP, #FRRP, #HRRP⟩,
    ⟨%lCV, #FCV, #HCV⟩, ⟨%lCM, #FCM, #HCM⟩, ⟨%lDI, #FDI, #HDI⟩, ⟨%lDT, #FDT, #HDT⟩⟩
  ihave %nRa := apply.optReqIs_null _ _ _ (apply.rangeIs_nn lRa) $$ HRa
  ihave %nPu := apply.optReqIs_null _ _ _ (apply.putIs_nn lPu) $$ HPu
  ihave %nDe := apply.optReqIs_null _ _ _ (apply.deleteIs_nn lDe) $$ HDe
  ihave %nTx := apply.optReqIs_txnW_null lTx rq $$ HTx
  ihave %nCo := apply.optReqIs_null _ _ _ (apply.compactionIs_nn lCo) $$ HCo
  ihave %nLG := apply.optReqIs_null _ _ _ (apply.leaseGrantIs_nn lLG) $$ HLG
  ihave %nLR := apply.optReqIs_null _ _ _ (apply.leaseRevokeIs_nn lLR) $$ HLR
  ihave %nAl := apply.optReqIs_null _ _ _ (apply.alarmRequestIs_nn lAl) $$ HAl
  ihave %nLC := apply.optReqIs_null _ _ _ (apply.leaseCheckpointIs_nn lLC) $$ HLC
  ihave %nLP := apply.optReqIs_null _ _ _ (apply.leasePrimaryIs_nn lLP) $$ HLP
  ihave %nAu := apply.optReqIs_null _ _ _ (apply.authenticateIs_nn lAu) $$ HAu
  ihave %nUG := apply.optReqIs_null _ _ _ (apply.authUserGetIs_nn lUG) $$ HUG
  ihave %nRG := apply.optReqIs_null _ _ _ (apply.authRoleGetIs_nn lRG) $$ HRG
  ihave %nCV := apply.optReqIs_null _ _ _ (apply.clusterVersionSetIs_nn lCV) $$ HCV
  ihave %nCM := apply.optReqIs_null _ _ _ (apply.memberAttrSetIs_nn lCM) $$ HCM
  ihave %nDI := apply.optReqIs_null _ _ _ (apply.downgradeInfoSetIs_nn lDI) $$ HDI
  ihave %nAE := apply.presentIs_null _ _ $$ HAE
  ihave %nAD := apply.presentIs_null _ _ $$ HAD
  ihave %nAS := apply.presentIs_null _ _ $$ HAS
  ihave %nUA := apply.optReqIs_null _ _ _ (apply.authUserAddIs_nn lUA) $$ HUA
  ihave %nUD := apply.optReqIs_null _ _ _ (apply.authUserDeleteIs_nn lUD) $$ HUD
  ihave %nUC := apply.optReqIs_null _ _ _ (apply.authUserChangePasswordIs_nn lUC) $$ HUC
  ihave %nUGR := apply.optReqIs_null _ _ _ (apply.authUserGrantRoleIs_nn lUGR) $$ HUGR
  ihave %nURR := apply.optReqIs_null _ _ _ (apply.authUserRevokeRoleIs_nn lURR) $$ HURR
  ihave %nUL := apply.presentIs_null _ _ $$ HUL
  ihave %nRL := apply.presentIs_null _ _ $$ HRL
  ihave %nRA := apply.optReqIs_null _ _ _ (apply.authRoleAddIs_nn lRA) $$ HRA
  ihave %nRD := apply.optReqIs_null _ _ _ (apply.authRoleDeleteIs_nn lRD) $$ HRD
  ihave %nRGP := apply.optReqIs_null _ _ _ (apply.authRoleGrantPermissionIs_nn lRGP) $$ HRGP
  ihave %nRRP := apply.optReqIs_null _ _ _ (apply.authRoleRevokePermissionIs_nn lRRP) $$ HRRP
  ihave %nDT := apply.presentIs_null _ _ $$ HDT
  ihave #Hsp := Hs
  iunfold apply.applierSpec at Hsp
  icases Hsp with ⟨%ai, %Hai, #Ht⟩
  subst Hai
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨#HPut, #HDel, #HRange, #HTxn, #HRev, #HGrant, #HResp, #HResp0, #HStatus, #HCluster, -, #HCmp, -⟩
  iunfold apply.cmpTriple at HCmp
  ihave #Hmp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hmp
  iclear Hinit
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  ihave #Hev' := Hev
  icases Hev' with ⟨-, -, -, -, -, #HCpl, -⟩
  iunfold errVarLeaf at HCpl
  icases HCpl with ⟨%ec, #Hcomp, %Hecl, -⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Ptxn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
  wp_if_destruct
  · -- ClusterVersionSet
    have hl : lCV ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCV.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HCV
    have hk : dispatchKind rq = .clusterVersionSet := by simp [dispatchKind, hs]
    have hsv : semverValid x ∧ semverAtMostServer x ∧ (v3 = false → apply.clusterVerIn rs.bk) := by
      have := Hok.1; simp only [rqOk, hk] at this
      exact ⟨(this x hs).1, (this x hs).2, fun hv => Hrr.1.2 hv hk⟩
    wp_apply HCluster $$ %go!"ClusterVersionSet" %lCV %v3 %log %Pre %Q %Post
        %(apply.ClusterReq.ver x) %rs %info [] [Hkv Hres HFS HRO] as ⟨Hpost, HFS, HRO⟩
    · ipureintro; simp [apply.clusterMethods]
    · iunfold apply.clusterFacts
      isplitr
      · isplitr
        · ipureintro; rfl
        iframe HR
        ipureintro; exact hsv
      iframe HFS HRO
      -- (I-L; D67 lead 24) the installed writer's close (`cc`), or the ordinary one where `E.PrB` is trivial
      have hcl : ∀ B, apply.restWrCl E rq rs Q Post B = apply.clusterClV true E (apply.ClusterReq.ver x) rs Q Post B := fun B => by
        simp [apply.restWrCl, apply.clusterClV, apply.restWrBkts_cluster (show dispatchKind rq ≠ .alarm by rw [hk]; decide), apply.restAfter, apply.ClusterReq.eff, hs]
      cases cc
      · ihave Hkv := apply.kvOwnPreO_false _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv
        iapply apply.mPreV_CL _ _ _ _ _ _ _ _ _ (fun B => iprop(Q ={⊤}=∗ E.Pk B ∗ Post)) _ (fun hv B => by
          have hP := (Hcc.2 hv rfl (Or.inl (by unfold apply.restWrRq; rw [hk]; simp))).1
          simp only [apply.clusterClV]; rw [hP]; exact backend.rbCloseS_of_close _ _ _ _ _ _ _)
        iapply apply.kvOwnPre_mPreV (rq := rq) (T := T) (hnc := by rw [hk]; decide) (hnl := by rw [hk]; decide) (hkeep := fun _ => apply.closeOk_keep _ _ _ _ _ (by simp [apply.backendStep, hk]) (by rw [hk]; decide) (by rw [hk]; decide))
        iframe Hkv Hres
      · ihave Hkv := apply.kvOwnPreO_true _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv
        iapply apply.mPreV_CL _ _ _ _ _ _ _ _ _ (apply.restWrCl E rq rs Q Post) _ (fun hv B => by
          subst hv; rw [hcl B]; try exact .rfl)
        iapply apply.kvOwnPreC_mPreV
        iframe Hkv Hres
    persist_ar
    ok_path_nil
    ihave HRO : iprop(E.RO (apply.restAfter rq v3 rs)) $$ [HRO]
    · rw [show apply.restAfter rq v3 rs = (apply.ClusterReq.ver x).eff v3 rs by
        simp [apply.restAfter, apply.ClusterReq.eff, hs]]
      iexact HRO
    iapply HΦ
    claim_fin
    iframe HFS
    iunfold apply.mPostV at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP, Hrt⟩
    cpost_gen ((apply.ClusterReq.ver x).eff v3 rs = rs)
    fin_same
    ipureintro; exact ⟨rfl, rfl⟩
  have zClusterVersionSet : rq.clusterVersionSet = none := nCV.1 (by simpa using Hif)
  wp_if_destruct
  · -- ClusterMemberAttrSet
    have hl : lCM ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCM.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HCM
    have hk : dispatchKind rq = .clusterMemberAttrSet := by simp [dispatchKind, zClusterVersionSet, hs]
    wp_apply HCluster $$ %go!"ClusterMemberAttrSet" %lCM %v3 %log %Pre %Q %Post
        %(apply.ClusterReq.attr x) %rs %info [] [Hkv Hres HFS HRO] as ⟨Hpost, HFS, HRO⟩
    · ipureintro; simp [apply.clusterMethods]
    · iunfold apply.clusterFacts
      isplitr
      · isplitr
        · ipureintro; rfl
        iframe HR
        ipureintro; exact apply.restReqOk_attr rq rs x Hrr.1 hk hs
      iframe HFS HRO
      -- (I-L; D67 lead 24) the installed writer's close (`cc`), or the ordinary one where `E.PrB` is trivial
      have hcl : ∀ B, apply.restWrCl E rq rs Q Post B = apply.clusterClV true E (apply.ClusterReq.attr x) rs Q Post B := fun B => by
        simp [apply.restWrCl, apply.clusterClV, apply.restWrBkts_cluster (show dispatchKind rq ≠ .alarm by rw [hk]; decide), apply.restAfter, apply.ClusterReq.eff, zClusterVersionSet, hs]
      cases cc
      · ihave Hkv := apply.kvOwnPreO_false _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv
        iapply apply.mPreV_CL _ _ _ _ _ _ _ _ _ (fun B => iprop(Q ={⊤}=∗ E.Pk B ∗ Post)) _ (fun hv B => by
          have hP := (Hcc.2 hv rfl (Or.inl (by unfold apply.restWrRq; rw [hk]; simp))).1
          simp only [apply.clusterClV]; rw [hP]; exact backend.rbCloseS_of_close _ _ _ _ _ _ _)
        iapply apply.kvOwnPre_mPreV (rq := rq) (T := T) (hnc := by rw [hk]; decide) (hnl := by rw [hk]; decide) (hkeep := fun _ => apply.closeOk_keep _ _ _ _ _ (by simp [apply.backendStep, hk]) (by rw [hk]; decide) (by rw [hk]; decide))
        iframe Hkv Hres
      · ihave Hkv := apply.kvOwnPreO_true _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv
        iapply apply.mPreV_CL _ _ _ _ _ _ _ _ _ (apply.restWrCl E rq rs Q Post) _ (fun hv B => by
          subst hv; rw [hcl B]; try exact .rfl)
        iapply apply.kvOwnPreC_mPreV
        iframe Hkv Hres
    persist_ar
    ok_path_nil
    ihave HRO : iprop(E.RO (apply.restAfter rq v3 rs)) $$ [HRO]
    · rw [show apply.restAfter rq v3 rs = (apply.ClusterReq.attr x).eff v3 rs by
        simp [apply.restAfter, apply.ClusterReq.eff, zClusterVersionSet, hs]]
      iexact HRO
    iapply HΦ
    claim_fin
    iframe HFS
    iunfold apply.mPostV at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP, Hrt⟩
    cpost_gen ((apply.ClusterReq.attr x).eff v3 rs = rs)
    fin_same
    ipureintro; exact ⟨rfl, rfl⟩
  have zClusterMemberAttrSet : rq.clusterMemberAttrSet = none := nCM.1 (by simpa using Hif)
  -- (I-L; D67 lead 24) no cluster save: the ordinary write resources (`ccOk`)
  -- (#89 piece E) but for an alarm request, whose arm takes either form
  have hccO : dispatchKind rq ≠ .alarm → cc = false := fun hna => by
    cases cc
    · rfl
    · rcases Hcc.1 rfl with h | h | h
      · exact absurd h (apply.dispatchKind_ne_ver zClusterVersionSet)
      · exact absurd h (apply.dispatchKind_ne_attr zClusterMemberAttrSet)
      · exact absurd h hna
  -- (D22, 2026-10-23) no other request changes the rest buckets
  -- (#89 step 3 P2) only the alarm requests, with `v3`, change them besides: each arm turns `HRO`'s
  -- `rs` into `restAfter rq v3 rs` itself (`grant_same`; `restAfter_kind`, `restAfter_alarm`)
  wp_if_destruct
  · -- DowngradeInfoSet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lDI ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDI.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HDI
    have hk : dispatchKind rq = .downgradeInfoSet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zDowngradeInfoSet : rq.downgradeInfoSet = none := nDI.1 (by simpa using Hif)
  wp_if_destruct
  · -- DowngradeVersionTest: nothing
    have hl : lDT ≠ null := by simpa using Hif
    have hs : rq.downgradeVersionTest = true := by
      cases h : rq.downgradeVersionTest
      · exact absurd (nDT.2 h) hl
      · rfl
    have hk : dispatchKind rq = .downgradeVersionTest := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, hs]
    persist_ar
    ok_path_nil
    iapply HΦ
    claim_fin
    iframe HFS
    ihave ⟨Hkv, Hrt, HPP⟩ := apply.kvOwnPreO_kvOwn _ v3 E _ _ _ log _ rs Pre Q Post $$ Hkv
    ihave HPP : iprop(cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq v3 log crev T rs (Outcome.applied log false))) $$ [HPP]
    · iapply (apply.cPost_of_pre v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq v3 log crev T rs (Outcome.applied log false)) ⟨by simp [hk], by noeff⟩); iexact HPP
    fin_same
    ipureintro; exact ⟨rfl, rfl⟩
  have zDowngradeVersionTest : rq.downgradeVersionTest = false := nDT.1 (by simpa using Hif)
  have hpre : apply.preV3Kind (dispatchKind rq) = false :=
    apply.preV3Kind_dispatchKind rq zClusterVersionSet zClusterMemberAttrSet zDowngradeInfoSet zDowngradeVersionTest
  cases v3
  · -- not `shouldApplyV3`: nil
    (try wp_auto)
    ok_path_nil
    iapply HΦ
    rw [apply.claimNext_false]
    iframe Hcl Hlr
    iframe HFS
    ihave ⟨Hkv, Hrt, Hc⟩ := apply.kvOwnPreO_kvOwn _ false E _ _ _ log _ rs Pre Q Post $$ Hkv
    ihave Hres := apply.chainResAny_of _ _ _ $$ Hres
    iframe Htt Hrt Hres
    rw [apply.dispatchCrev_noV3]
    iframe Hco
    iexists (GoInterface.ok ai), c, (Outcome.applied log false)
    simp only [apply.Outcome.logAfter]
    iframe Ha Hs Hkv
    try (isplitr; (ileft; ipureintro; simp))
    grant_same
    isplitl [Hc]
    · simp only [apply.cPost, Bool.false_eq_true, ↓reduceIte]; iexact Hc
    isplitr
    · ipureintro; simp [apply.kvFloorOk, apply.dispatchStepCl, apply.claimSkips, apply.dispatchStep, apply.chainAfterAt, hpre]
    isplitl []
    · iintro %h; cases h
    isplitl []
    · iapply apply.grantRes_null
    isplitl []
    · iapply apply.opAnsR_null
    isplitl []
    · iapply apply.resTrace_null
    simp only [apply.dispatchResult, hpre, Bool.false_eq_true, _root_.or_self, ↓reduceIte]
    ipureintro; trivial
  (try wp_auto)
  -- (auth-lease S4 item 7b) the window's target, asked with `v3`
  replace Hwin : (E.lg = true → apply.winTgt E.win rq log T) ∧ (E.lg = false → E.win = none) :=
    ⟨fun h => Hwin.1 h rfl, Hwin.2⟩
  ihave #HSp : apply.ciSplit E Pre $$ [HSp]
  · simp only [↓reduceIte]; iexact HSp
  ihave #Hcp := apply.certPreV_true E c rq log $$ Hcp
  -- (R2d'a A3, 2026-11-06, DRAFT) the premises only the `v3` cases read, at `v3 = true`
  have Hmd := Hok.2.2.2 rfl
  have Hok : apply.rqOk E.lm log rq ∧ apply.dispatchOk E.authOn rq ∧ apply.cmpAdmit log rq :=
    ⟨Hok.1, Hok.2.1, Hok.2.2.1 rfl⟩
  ihave #Hcpr := Hcpr $$ %rfl
  ihave #Hgp := Hgp $$ %rfl
  ihave #HGf := HGf $$ %rfl
  -- the second `switch`: each case computes `ar` and `op` and establishes the postcondition
  -- at `ar`; the `return` and the deferred metrics, after the join, are verified once (not
  -- once per request kind)
  wp_join iprop(|==> ∃ (resp : google_golang_org.protobuf.reflect.protoreflect.ProtoMessage)
      (err : GoError) (physc : GoChan) (trace : Loc) (opS : GoString),
      a_ptr ↦ p ∗ r_ptr ↦ r ∗ ar_ptr ↦ «$r0_ptr» ∗ op_ptr ↦ opS ∗ ⌜utf8Valid opS⌝ ∗
      «$r0_ptr» ↦□ Result.mk resp err physc trace ∗ applyErrIs err ∗
      (apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.chainResAny c (GoInterface.ok ai) ∗ apply.cmpOwn E (apply.dispatchCrev c rq true crev) Ch.loan ∗
        ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
          structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.applierSpec E Ch c' a' ∗
          (⌜a' = GoInterface.ok ai ∧ c' = c⌝ ∨ (apply.applierSpecW E Ch c' a' ∗ apply.uberShape E p c' a')) ∗
          apply.kvOwn E (o.logAfter log) ∗
          apply.ltHalf E (apply.revokeIds rq true o (apply.grantIds rq true o T)) ∗
          apply.everOwn E (apply.grantIds rq true o U) ∗ apply.revokeOwn E rq ∗
          (∃ t : w64, ⌜apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRest T rq true o
            (apply.grantRest t rq true o (apply.restAfter rq true rs)))) ∗
          ⌜apply.grantOutOk c rq true T o⌝ ∗
          apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq true log crev T rs o) ∗
          ⌜apply.dispatchStepCl cl c rq true log o ∧ apply.chainAfterAt rq true rs c c' ∧
            apply.kvFloorOk rq true F log o⌝ ∗
          (∀ _ : true = true, apply.chainClass E.authMode info c rq o) ∗
          apply.grantRes E rq o «$r0_ptr» ∗ apply.opAnsR E rq T rs «$r0_ptr» ∗
          apply.resTrace «$r0_ptr» ∗ apply.dispatchResult rq true log skip «$r0_ptr» o))
    with [a r ar op «$r0» Hres Ha Hkv Htt Hco HLt HEv HRO Hrv Hcl Hlr Hlw Hle Hge]
  · -- Range
    have hl : lRa ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRa.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRa
    have hk : dispatchKind rq = .range := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreO_kvOwn _ true E _ _ _ log _ rs Pre Q Post $$ Hkv
    have Hno := Hmd (apply.not_claimSkips_kind (by rw [hk]; decide)) (Or.inl (by rw [hk]; rfl))
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).2 $$ Htt
    wp_apply HRange $$ %lRa %rq %x %log %info %(E.γlv, E.γlv, E.γlv) [Htt Hkv Hres] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
    · iframe Htt
      iunfold apply.rangePre
      isplitr
      · ipureintro; exact ⟨hs, hk, hok x hs⟩
      iframe HR
      iframe
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).1 $$ Htt
    iunfold apply.rangePost at Hpost
    icases Hpost with ⟨%oc, %Hst, Hans, Hkv, Hres, #Hcls⟩
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.rangeOutcomeIs_errIs _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ True⌝)) $$ [HPre]
    · iright; iframe HPre; ipureintro
      refine ⟨apply.chainStep_logAfter_of rq log (fun o h => ?_) c oc Hst, trivial⟩
      simp only [apply.backendStep, hk] at h; subst h; rfl
    fin_kv
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zRange : rq.range = none := nRa.1 (by simpa using Hif)
  wp_if_destruct
  · -- Put
    have hl : lPu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nPu.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HPu
    have hk : dispatchKind rq = .put := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, hs]
    ord_kv
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave ⟨Hmp, HLt⟩ := apply.putPre_of_mPre E _ c _ info lPu rq x log Pre Q Post T Hwin.1 Hwin.2 ⟨hs, hk, hok.1, hok.2 _ hs⟩
      $$ [$HR $Hcp $Hmp $HLt]
    have Hno := Hmd (apply.not_claimSkips_kind (by rw [hk]; decide)) (Or.inl (by rw [hk]; rfl))
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).2 $$ Htt
    wp_apply HPut $$ %lPu %rq %x %log %F %Pre %Q %Post %info %(E.γlv, E.γlv, E.γlv) [Htt Hmp] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
    · iframe Htt HF Hmp
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).1 $$ Htt
    iunfold apply.kvPostF at Hpost
    icases Hpost with ⟨%oc, %Hst, Hans, Hkv, Hres, HPP, #Hcls, -⟩
    ihave Hkv := apply.kvOwn_of_atP E _ _ $$ Hkv
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.putAnswerIs_errIs _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    fin_kv
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zPut : rq.put = none := nPu.1 (by simpa using Hif)
  wp_if_destruct
  · -- DeleteRange
    have hl : lDe ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDe.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HDe
    have hk : dispatchKind rq = .deleteRange := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, hs]
    ord_kv
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave Hmp := apply.mPreKL_mPreK _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide) $$ Hmp
    have Hno := Hmd (apply.not_claimSkips_kind (by rw [hk]; decide)) (Or.inl (by rw [hk]; rfl))
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).2 $$ Htt
    wp_apply HDel $$ %lDe %rq %x %log %F %Pre %Q %Post %info %(E.γlv, E.γlv, E.γlv) [Htt Hmp] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
    · iframe Htt HF
      iunfold apply.deletePre
      isplitr
      · ipureintro; exact ⟨hs, hk, hok x hs⟩
      iframe HR Hcp Hmp
      iexists T
      ipureintro
      cases hlg : E.lg
      · rw [Hwin.2 hlg]; exact apply.winTgt_none _ _ _
      · exact Hwin.1 hlg
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).1 $$ Htt
    iunfold apply.kvPostF at Hpost
    icases Hpost with ⟨%oc, %Hst, Hans, Hkv, Hres, HPP, #Hcls, -⟩
    ihave Hkv := apply.kvOwn_of_atP E _ _ $$ Hkv
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.deleteAnswerIs_errIs _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    fin_kv
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zDeleteRange : rq.deleteRange = none := nDe.1 (by simpa using Hif)
  wp_if_destruct
  · -- Txn
    have hl : lTx ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nTx.2 h))
    have hk : dispatchKind rq = .txn := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, hs]
    ord_kv
    have hok := Hok.1
    simp only [rqOk, hk] at hok
    obtain ⟨hok, hz⟩ := hok
    -- (#89 step 3) the wire transaction, for `txnPre`
    obtain ⟨tw, hsw⟩ : ∃ tw, rq.txnW = some tw := by
      cases h : rq.txnW with
      | none => rw [← apply.IRRModel.txnW_map, h] at hs; cases hs
      | some tw => exact ⟨tw, rfl⟩
    ihave #HRw := apply.optReqIs_some _ _ _ _ hsw $$ HTx
    ihave #HTx := apply.optReqIs_txnW lTx rq (fun tw h => (hz tw h).1) $$ HTx
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HTx
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave ⟨Hmp, HLt⟩ := apply.txnPre_of_mPre E _ c _ info lTx rq x log Pre Q Post T Hwin.1 Hwin.2
      (hok x hs).2.2.1 ⟨hs, hk, (hok x hs).1, (hok x hs).2.1, (hok x hs).2.2.2⟩ tw hsw $$ [$HR $Hcp $HRw $Hmp $HLt]
    have Hno := Hmd (apply.not_claimSkips_kind (by rw [hk]; decide)) (Or.inl (by rw [hk]; rfl))
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).2 $$ Htt
    wp_apply HTxn $$ %lTx %skip %rq %x %log %F %Pre %Q %Post %info %(E.γlv, E.γlv, E.γlv) [Htt Hmp] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
    · iframe Htt HF Hmp
    ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).1 $$ Htt
    iunfold apply.kvPostF at Hpost
    icases Hpost with ⟨%oc, %Hst, Hans, Hkv, Hres, HPP, #Hcls, -⟩
    ihave Hkv := apply.kvOwn_of_atP E _ _ $$ Hkv
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.txnAnswerIs_errIs _ _ _ _ _ _) $$ [$Hev $Hans]
    join_ar
    fin_kv
    iexists x, resp; iframe Hans; ipureintro; exact ⟨hs, rfl⟩
  have zTxn : rq.txn = none := nTx.1 (by simpa using Hif)
  wp_if_destruct
  · -- Compaction (M2's apply side, 2026-10-31: the chain's `Compaction`, `cmpTriple`)
    have hl : lCo ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCo.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HCo
    have hk : dispatchKind rq = .compaction := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, hs]
    ord_kv
    have hadm : apply.cmpAdmitRev log x := Hok.2.2 hk x hs
    ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreCmp E _ c _ info _ log _ Pre Q Post x hk hs
      (apply.closeOk_keep _ _ _ _ _ (by simp [apply.backendStep, hk]) (by rw [hk]; decide) (by rw [hk]; decide))
      $$ [$Hkv $Hres]
    have hown : apply.cmpOwnAt (Ch.loan) E = (fun c => apply.cmpOwn E c Ch.loan) := rfl
    wp_apply HCmp $$ %(Ch.loan) %lCo %x %log %crev %Pre %Q %Post %info [Htt Hmp Hco]
      as %resp %physc %trace %err ⟨Htt, Hkv, Hres, HPP, Hco, Hans, -⟩
    · rw [hown]
      iframe HR Htt Hmp Hco
      isplitr
      · ipureintro; exact hadm
      iunfold apply.cmpPermRq at Hcpr
      iapply Hcpr
      · ipureintro; exact hk
      · ipureintro; exact hs
    ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.cmpAnswerIs_errIs _ _ _ _ _ _ _) $$ [$Hev $Hans]
    ihave ⟨Htrc, Hans⟩ := apply.cmpAnswerIs_split _ _ _ _ _ _ _ log $$ Hans
    join_ar
    ihave Hres := apply.chainResAny_of _ _ _ $$ Hres
    iframe Htt Hrt Hres
    have hcr : apply.dispatchCrev c rq true crev =
        (if apply.chainCompacts c then apply.cmpRevAfter crev x else crev) := by
      unfold apply.dispatchCrev
      cases apply.chainCompacts c <;> simp [hk, hs]
    rw [hcr]
    isimp only [hown] at Hco
    iframe Hco
    -- (the outcome is the chain's: applied through the backend, the corrupt applier's rejection)
    iexists (GoInterface.ok ai), c, (apply.cmpOutcome c log)
    rw [apply.cmpOutcome_logAfter]
    iframe Ha Hs Hkv
    try (isplitr; (ileft; ipureintro; simp))
    grant_same
    isplitl [HPP]
    · cpost_fin
    isplitr
    · ipureintro
      refine ⟨?_, apply.chainAfterAt_other (by simp [hk]), ?_⟩
      · refine apply.dispatchStepCl_of (apply.not_claimSkips_kind (by simp [hk])) ?_; simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, Bool.false_eq_true,
          _root_.or_self, ↓reduceIte]
        exact apply.chainStep_cmpOutcome rq hk log c
      · simp [apply.kvFloorOk, apply.isFloorKind, hk]
    isplitl []
    · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
    isplitl []
    · iapply (apply.grantRes_not_grant _ _ _ _ (by simp [hk]))
    isplitl []
    · iapply (apply.opAnsR_other _ _ _ _ _ (by simp [hk]) (by simp [hk]))
    isplitl [Htrc]
    · iapply apply.resTrace_of $$ H0; iexact Htrc
    simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
    iframe %hn
    iexists _
    iframe H0
    isplitl; rotate_left
    · iexact HeI
    simp only [apply.dispatchAnswer, hk]
    iexists resp
    isplitr
    · ipureintro; rfl
    iexact Hans
  have zCompaction : rq.compaction = none := nCo.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseGrant
    have hl : lLG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLG
    have hk : dispatchKind rq = .leaseGrant := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, hs]
    ord_kv
    -- (the lease-grant stage, 2.10) admitted where the cluster grants; the chain's grant triple
    have hok := (apply.rqOk_leaseGrant _ _ _ hk).1 Hok.1
    iunfold apply.grantPermRq at Hgp
    ihave #Hgr := Hgp $$ %hk
    have hlgT : E.lg = true := by simpa [apply.AEnv.lg_eq] using hok.1
    ihave HEv := apply.everOwn_of_lg E U hlgT $$ HEv
    iunfold apply.grantFresh at HGf
    ihave #HGf' := HGf $$ %hk %x %hs
    -- the grant over `kvOwnPre` (`kvOwnPre_mPreW`; `mPostW` gives the reader token back)
    ihave Hmp := apply.kvOwnPre_mPreW E _ c _ info _ log _ Pre Q Post (apply.closeOk_keep _ _ _ _ _ (by simp [apply.backendStep, hk]) (by rw [hk]; decide) (by rw [hk]; decide)) (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    -- (lease stage B, ruling 1 (b)) the lessor-epoch resource `E.LE` lent out of `claimHalf` for the grant
    iunfold apply.claimHalf at Hcl
    icases Hcl with ⟨Hcl1, Hck, Hokn, HLE⟩
    -- (#90 S8c, 5e text 3) the grant's evidence, for the request's grant (`grantEv`)
    iunfold apply.grantEv at Hge
    rw [if_pos (show dispatchKind rq = .leaseGrant ∧ true = true from ⟨hk, rfl⟩)]
    icases Hge with ⟨#Hgb, Hge,Htransfer⟩
    ihave Htransfer := Htransfer $$ %x %hs
    iunfold apply.grantPayload at Hge
    ihave Hge := Hge $$ %x %hs
    ihave HRO : iprop(E.RO (apply.restAfter rq true rs)) $$ [HRO]
    · rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk])]; iexact HRO
    wp_apply HGrant $$ %lLG %rq %x %log %T %(apply.restAfter rq true rs) %U %cl %Pre %Q %Post %info
      [Htt HLt HRO Hmp HEv HLE Hge Htransfer] as %resp %err ⟨Htt, %o, Hpost⟩
    · iframe Htt
      iunfold apply.grantPre
      isplitr
      · ipureintro; exact ⟨by simpa [apply.AEnv.lg_eq] using hok.1, hs, hk⟩
      iframe HR HSp HGf' Hmp HLt HRO HEv HLE Hgb Hge Htransfer
      iapply Hgr $$ %x %hs
    iunfold apply.grantPost at Hpost
    icases Hpost with ⟨Hmp, #HeI, HlE, %Hst, HLt, HRO, HEv, Hans, HLE⟩
    ihave Hcl : apply.claimHalf E cl $$ [Hcl1 Hck Hokn HLE]
    · iunfold apply.claimHalf; iframe Hcl1 Hck Hokn HLE
    iunfold apply.mPostW at Hmp
    icases Hmp with ⟨Hmp, Hrt⟩
    iunfold apply.mPost at Hmp
    icases Hmp with ⟨Hkv, Hres, HPP⟩
    ihave HEv := apply.everOwn_to_lg E _ hlgT $$ HEv
    have hlog : o.logAfter log = log := apply.chainStep_grant_logAfter rq hk log c o Hst.1
    join_ar
    iframe Htt Hrt Hres
    rw [apply.dispatchCrev_nonCmp c rq _ crev (by simp [hk])]
    iframe Hco
    iexists (GoInterface.ok ai), c, o
    rw [hlog, apply.revokeIds_nonRevoke _ _ _ _ (by simp [hk])]
    iframe Ha Hs Hkv HLt HEv Hrv
    try (isplitr; (ileft; ipureintro; simp))
    icases HRO with ⟨%t, %Htt, HRO⟩
    isplitl [HRO]
    · iexists t
      isplitr
      · ipureintro; exact Htt
      rw [apply.revokeRest_nonRevoke _ _ _ _ _ (by simp [hk])]; iexact HRO
    isplitr
    · ipureintro
      intro _ _ g hg
      rw [hs] at hg; cases hg
      exact Hst.2.2
    isplitl [HPP]
    · cpost_fin
    isplitr
    · ipureintro
      refine ⟨?_, apply.chainAfterAt_other (by simp [hk]), ?_⟩
      · refine apply.dispatchStepCl_of (apply.not_claimSkips_kind (by simp [hk])) ?_; rw [apply.dispatchStep, if_neg (by simp [hk, apply.preV3Kind]), if_pos (Or.inr hk)]
        exact Hst.1
      · simp [apply.kvFloorOk, apply.isFloorKind, hk]
    isplitl []
    · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
    isplitl [Hans HlE]
    · iunfold apply.grantRes
      rw [if_pos ⟨hk, hn⟩]
      iexists _
      iframe H0
      isplitl [Hans]
      · iexact Hans
      iframe HlE
      ipureintro; exact Hst.2.1
    isplitl []
    · iapply (apply.opAnsR_other _ _ _ _ _ (by simp [hk]) (by simp [hk]))
    isplitl []
    · iapply apply.resTrace_of $$ H0; iapply apply.traceRes_null
    simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
    iframe %hn
    iexists _
    iframe H0
    isplitl; rotate_left
    · iexact HeI
    simp only [apply.dispatchAnswer, hk]
    itrivial
  have zLeaseGrant : rq.leaseGrant = none := nLG.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseRevoke
    have hl : lLR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLR.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLR
    have hk : dispatchKind rq = .leaseRevoke := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, hs]
    ord_kv
    -- (the lease-expiry plan's X7) admitted at the revocable mode: the chain's revocation triple,
    -- with the range deleter, the live set's half `T` and the rest buckets
    have hok : E.lm = .revocable ∧ putOk log ∧ (mvcc.stateAfter log).length ≤ 2 ^ 62 := by
      have h := (apply.rqOk_leaseRevoke _ _ _ hk).1 Hok.1
      exact ⟨h.1, h.2.2.1, h.2.2.2⟩
    iunfold apply.revokeOwn at Hrv
    rw [if_pos hk] at *
    icases Hrv with ⟨Hrdat, #Hrev⟩
    -- the state's size (the lessor's sort premise) from `rqOk`'s revocation arm
    -- (lease timing S5) the claim check: `LeaseClaimCurrent` asked only of a claimed revocation
    by_cases hcl : rq.leaseRevokeClaim ≠ W64 0
    case' pos =>
      -- (lease timing S5 stage B, the claim tie's ghost) a primary's claimed revocation: `dispatch` asks
      -- `a.leasePrimary.LeaseClaimCurrent(claim)` (`lpOk`, at the apply thread's claim `cl`) and skips it
      -- unless the claim is `cl` (`claimSkips`)
      iunfold apply.lpOk at Hlp
      icases Hlp with ⟨%li, %Hli, #HLCC, -⟩
      have hd : decide (rq.leaseRevokeClaim = W64 0) = false := decide_eq_false (fun h => hcl h)
      simp only [hd, Bool.not_false]
      wp_auto
      rw [Hli]
      wp_auto
      wp_apply HLCC $$ [$Hcl $Hlr] as %b ⟨%Hb, Hcl, Hlr⟩
      have hb := Hb hcl
      cases b
      · -- skipped: `ErrNotPrimary`, no response, nothing changed (`.rejected .notPrimary`)
        have hne : rq.leaseRevokeClaim ≠ cl := fun h => by simp [h] at hb
        have hsk : apply.claimSkips cl rq true := ⟨rfl, hk, hcl, hne⟩
        ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPre_kvOwn true E _ _ _ log _ Pre Q Post $$ Hkv
        icases apply.applyErrVars_notPrimary $$ Hev with ⟨%eP, #HeP, #HeI⟩
        wp_auto
        join_ar
        (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
        iframe Htt Hrt Hres
        rw [apply.dispatchCrev_nonCmp c rq _ crev (by simp [hk])]
        iframe Hco
        iexists (GoInterface.ok ai), c, (Outcome.rejected .notPrimary)
        simp only [apply.Outcome.logAfter]
        iframe Ha Hs Hkv
        try (isplitr; (ileft; ipureintro; simp))
        isplitl [HLt]
        · rw [apply.grantIds_rejected, apply.revokeIds_rejected]; iexact HLt
        isplitl [HEv]
        · rw [apply.grantIds_rejected]; iexact HEv
        isplitl [Hrdat]
        · iunfold apply.revokeOwn; rw [if_pos hk]; iframe Hrdat Hrev
        isplitl [HRO]
        · iexists (apply.grantTTLW rq)
          isplitr
          · ipureintro; exact ⟨apply.grantTTLOk_w rq, apply.grantTTLMt_rejected _ _ _ _ _⟩
          rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk]), apply.grantRest_rejected,
            apply.revokeRest_rejected]
          iexact HRO
        isplitr
        · ipureintro; exact apply.grantOutOk_nonGrant _ _ _ _ _ (by simp [hk])
        isplitl [HPre]
        · simp only [apply.cPost, ↓reduceIte]
          iright; iframe HPre; ipureintro
          refine ⟨by simp [hk], ?_⟩
          exact ⟨by first | rfl | trivial, apply.dispatchCrev_nonCmp _ _ _ _ (by simp [hk]),
            by rw [apply.grantIds_rejected, apply.revokeIds_rejected],
            fun t => by
              rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk]), apply.grantRest_rejected,
                apply.revokeRest_rejected]⟩
        isplitr
        · ipureintro
          refine ⟨?_, apply.chainAfterAt_other (by simp [hk]), by simp [apply.kvFloorOk, apply.isFloorKind, hk]⟩
          unfold apply.dispatchStepCl; rw [if_pos hsk]
        isplitl []
        · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
        isplitl []
        · iapply (apply.grantRes_not_grant _ _ _ _ (by simp [hk]))
        isplitl []
        · iunfold apply.opAnsR
          rw [if_pos ⟨hk, hn⟩]
          iexists _
          iframe H0
          iright
          isplitr
          · ipureintro; exact ⟨hcl, by first | rfl | trivial⟩
          iunfold txn.errVarIs
          iexists eP
          iframe HeP
          ipureintro; rfl
        isplitl []
        · iapply apply.resTrace_of $$ H0; iapply apply.traceRes_null
        simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
        iframe %hn
        iexists _
        iframe H0
        isplitl; rotate_left
        · iexact HeI
        simp only [apply.dispatchAnswer, hk]
        ileft
        isplitr
        · ipureintro; exact ⟨by first | rfl | trivial, by first | rfl | trivial⟩
        iunfold txn.errVarIs
        iexists eP
        iframe HeP
        ipureintro; rfl
      -- the latest claim: the revocation goes on, as an unclaimed one
      have hns : ¬ apply.claimSkips cl rq true := fun h => h.2.2.2 (by simpa using hb)
    case' neg =>
      have hc0 : rq.leaseRevokeClaim = W64 0 := Classical.byContradiction hcl
      have hns : ¬ apply.claimSkips cl rq true := apply.not_claimSkips_claim0 hc0
      have hd : decide (rq.leaseRevokeClaim = W64 0) = true := decide_eq_true hc0
      simp only [hd, Bool.not_true]
    all_goals
      ihave ⟨Hmp, Hrt⟩ := apply.kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
      ihave Hmp := apply.mPreKL_mPreK _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide) $$ Hmp
      wp_auto
      have Hno := Hmd hns (Or.inr hk)
      ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).2 $$ Htt
      ihave HRO : iprop(E.RO (apply.restAfter rq true rs)) $$ [HRO]
      · rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk])]; iexact HRO
      wp_apply HRev $$ %lLR %rq %x %log %T %(apply.restAfter rq true rs) %Pre %Q %Post %info %(E.γlv, E.γlv, E.γlv)
        [Htt Hmp Hrdat HLt HRO] as %resp %err ⟨Hpost, Htt⟩
      · iframe Htt
        iunfold apply.revokePre
        isplitr
        · ipureintro; exact ⟨hs, hk, hok.2.1, hok.2.2⟩
        iframe HR Hcp Hmp
        iunfold apply.revokeRes
        simp only [apply.domainTransfer, (Hcc.2 rfl rfl (Or.inr hk)).2 hk]
        iframe
        iframe #
        ipureintro
        refine ⟨⟨trivial, hok.1, (Hcc.2 rfl rfl (Or.inr hk)).1⟩, ?_⟩
        cases hlg : E.lg
        · rw [Hwin.2 hlg]; exact apply.winTgt_none _ _ _
        · exact Hwin.1 hlg
      ihave Htt := (apply.applyTokC_notOn E (E.γlv, E.γlv, E.γlv) Hno).1 $$ Htt
      iunfold apply.kvPost at Hpost
      icases Hpost with ⟨%oc, %Hst, ⟨Hans, HRa⟩, Hkv, Hres, HPP, #Hcls, -⟩
      iunfold apply.revokeResAfter at HRa
      icases HRa with ⟨Hrdat, -, HLt, HRO, Hra⟩
      ihave ⟨Hans, #HeI⟩ := apply.keep_errIs (apply.revokeOutcomeIs_errIs _ _ _) $$ [$Hev $Hans]
      join_ar
      (try ihave Hres := apply.chainResAny_of _ _ _ $$ Hres)
      iframe Htt Hrt Hres
      rw [apply.dispatchCrev_nonCmp c rq _ crev (by simp [hk])]
      iframe Hco
      iexists (GoInterface.ok ai), c, oc
      iframe Ha Hs Hkv
      try (isplitr; (ileft; ipureintro; simp))
      isplitl [HLt]
      · rw [apply.grantIds_nonGrant _ _ _ _ (by simp [hk])]; iexact HLt
      isplitl [HEv]
      · rw [apply.grantIds_nonGrant _ _ _ _ (by simp [hk])]; iexact HEv
      isplitl [Hrdat]
      · iunfold apply.revokeOwn; rw [if_pos hk]; iframe Hrdat Hrev
      isplitl [HRO]
      · iexists (apply.grantTTLW rq)
        isplitr
        · ipureintro; exact ⟨apply.grantTTLOk_w rq, apply.grantTTLMt_kind _ _ _ _ _ (by simp [hk])⟩
        rw [apply.grantRest_nonGrant _ _ _ _ _ (by simp [hk])]; iexact HRO
      isplitr
      · ipureintro; exact apply.grantOutOk_nonGrant _ _ _ _ _ (by simp [hk])
      isplitl [HPP]
      · simp only [apply.cPost, ↓reduceIte]
        icases HPP with (HP | ⟨HP, %hN⟩)
        · ileft; iexact HP
        · iright; iframe HP; ipureintro
          refine ⟨by simp [hk], ?_⟩
          refine ⟨hN.1, apply.dispatchCrev_nonCmp _ _ _ _ (by simp [hk]), ?_, fun t => ?_⟩
          · rw [apply.grantIds_nonGrant _ _ _ _ (by simp [hk])]; exact hN.2.1
          · have h2 := hN.2.2
            rw [apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk])] at h2
            rw [apply.grantRest_nonGrant _ _ _ _ _ (by simp [hk]),
              apply.restAfter_kind _ _ _ (by simp [hk]) (by simp [hk]) (by simp [hk])]
            exact h2
      isplitr
      · ipureintro
        refine ⟨?_, apply.chainAfterAt_other (by simp [hk]), by simp [apply.kvFloorOk, apply.isFloorKind, hk]⟩
        refine apply.dispatchStepCl_of hns ?_
        simp only [apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind,
          Bool.false_eq_true, _root_.or_self, ↓reduceIte]
        exact Hst
      isplitl []
      · iintro %_; iexact Hcls
      isplitl []
      · iapply (apply.grantRes_not_grant _ _ _ _ (by simp [hk]))
      isplitl [Hra]
      · iunfold apply.opAnsR
        rw [if_pos ⟨hk, hn⟩]
        iexists _
        iframe H0
        ileft; iexact Hra
      isplitl []
      · iapply apply.resTrace_of $$ H0; iapply apply.traceRes_null
      simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.or_true, ↓reduceIte]
      iframe %hn
      iexists _
      iframe H0
      isplitl; rotate_left
      · iexact HeI
      simp only [apply.dispatchAnswer, hk]
      iright; iexists resp; iframe Hans; ipureintro; rfl
  have zLeaseRevoke : rq.leaseRevoke = none := nLR.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeasePrimary (lease timing S5 stage B, ledger 2026-12-07: admitted, `leasePrimaryKindOk`; the claim tie's
    -- ghost): `a.leasePrimary.ApplyLeasePrimary(member)` by the options' contract (`lpOk`) under the batch lock's
    -- contract (`cPre true`), no KV step, a nil answer; the apply thread's claim moves to `cl + 1` (`claimNext`)
    have hl : lLP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLP.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLP
    have hk : dispatchKind rq = .leasePrimary := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, hs]
    ord_kv
    iunfold apply.leasePrimaryIs at HR
    icases HR with ⟨-, #HRm⟩
    iunfold apply.lpOk at Hlp
    icases Hlp with ⟨%li, %Hli, -, #HALP⟩
    iunfold apply.kvOwnPre at Hkv
    icases Hkv with ⟨Hst, HLl, HRD, %B, Hmb, Htok, #Hhk, Htie, Hwt, Hrt, Hcs⟩
    -- (2026-12-14, #84 7703922381) the lease-primary write's contract (`cPreKL` at `LeasePrimary`)
    isimp only [apply.cmpLoanRev_other true Ch rq (by rw [hk]; decide)] at Hcs
    ihave Hcs := apply.cPreKL_lp_le hk $$ Hcs
    wp_auto
    rw [Hli]
    wp_auto
    -- (fix8) the second write-back token, for `ApplyLeasePrimary`'s `ForceCommit` (`lpWT`, at the tie's `B`)
    iunfold apply.lpWT at Hlw
    rw [if_pos hk] at *
    -- (#90 r47) and the claim's successor does not wrap (`lpWT`'s, dispatched with `v3`)
    icases Hlw with ⟨Hlw, %Hnw⟩
    ihave ⟨Htie, Hwt2⟩ := apply.bkWTFor_at E B $$ [$Htie $Hlw]
    -- (S5 step 5b, ledger 2026-12-10 pg16) the owner's half of the live set, lent for the lessor's `Promote`
    -- (S5c, ledger 2026-12-10 pg19) at the apply thread's live set `T` (`ltHalf_agree`)
    ihave ⟨%LL, %HLT, HLL, HLb, HLt⟩ := apply.leasesLive_liveList_lt E _ T $$ [$HLl $HLt]
    -- (S5c) the claim's evidence, for the request's member
    iunfold apply.lpEv at Hle
    rw [if_pos (show dispatchKind rq = .leasePrimary ∧ true = true from ⟨hk, rfl⟩)]
    ihave ⟨Hle, Hforce⟩ := Hle $$ %x %hs
    ihave ⟨Htie, Hforce⟩ := Hforce $$ %B Htie
    wp_apply HALP $$ [Hcl Hlr Htie Hhk Hwt Hwt2 Hrt Hcs HLL Hle Hforce] as ⟨HP, Hcl, Hlr, Htie, Hrt, HLL⟩
    · iframe Hcl Hlr Htie Hhk Hwt Hwt2 Hrt Hcs HLL Hle Hforce; ipureintro; exact ⟨Hnw rfl, HLT⟩
    ihave HLl := HLb $$ HLL
    ihave ⟨Htie, Hrt⟩ := apply.bkRTOf_intro E B $$ [$Htie $Hrt]
    ihave Hkv : apply.kvOwn E log $$ [Hst Hmb Htok Htie HLl HRD]
    · iunfold apply.kvOwn
      iframe Hst HLl HRD
      iunfold apply.kvBk
      iexists B
      iframe Hmb Htok Hhk Htie
    ihave Hcl : apply.claimHalf E (apply.claimNext cl rq true) $$ [Hcl]
    · rw [apply.claimNext_primary hk]; iexact Hcl
    ihave #HeI : (applyErrIs GoInterface.nil : IProp GF) $$ []
    · iapply applyErrIs_nil
    join_ar
    ihave HPP : apply.cPost true Pre Post
        (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq true log crev T rs (Outcome.applied log false)) $$ [HP]
    · simp only [apply.cPost, ↓reduceIte]; ileft; iexact HP
    fin_same
    ipureintro; exact ⟨rfl, rfl⟩
  have zLeasePrimary : rq.leasePrimary = none := nLP.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseCheckpoint
    have hl : lLC ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nLC.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLC
    have hk : dispatchKind rq = .leaseCheckpoint := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zLeaseCheckpoint : rq.leaseCheckpoint = none := nLC.1 (by simpa using Hif)
  wp_if_destruct
  · -- Alarm (#98 Alarm GET, 2026-12-19; #89 step 3 P2, coordinator-E #89 7601834417, and piece E): the uber-applier's
    -- (`uberApplier.Alarm`), at the alarm bucket's set `S` (`restAlarmOk`); the chain it leaves (`chainAfterAt`), the
    -- rest state `restAlarm` (`restAfter_alarm`), the reply `S`'s (`opAnsR`)
    have hl : lAl ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nAl.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HAl
    have hk : dispatchKind rq = .alarm := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, hs]
    obtain ⟨S, hN, hS⟩ := Hrr.2 rfl hk
    have hact : apply.alarmActOk x := by
      have hok := Hok.1
      simp only [rqOk, hk] at hok
      obtain ⟨-, -, -, x', hx', hget⟩ : alarmKindOk rq := hok
      rw [hs] at hx'; cases hx'
      exact hget
    ihave Hmp : apply.mPreV true E c (GoInterface.ok ai) info log Pre Q Post (apply.alarmCl E x rs Q Post) $$ [Hkv Hres]
    · -- the installed writer's close (`cc`), or the ordinary one where `E.PrB` is trivial
      cases cc
      · ihave Hkv := apply.kvOwnPreO_false _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv
        iapply apply.mPreV_CL _ _ _ _ _ _ _ _ _ (fun B => iprop(Q ={⊤}=∗ E.Pk B ∗ Post)) _ (fun _ B => by
          have hP := (Hcc.2 rfl rfl (Or.inl (Or.inr (Or.inr hk)))).1
          simp only [apply.alarmCl]; rw [hP]; exact backend.rbCloseS_of_close _ _ _ _ _ _ _)
        iapply apply.kvOwnPre_mPreV (rq := rq) (T := T) (hnc := by rw [hk]; decide) (hnl := by rw [hk]; decide) (hkeep := fun _ => apply.closeOk_keep _ _ _ _ _ (by simp [apply.backendStep, hk]) (by rw [hk]; decide) (by rw [hk]; decide))
        iframe Hkv Hres
      · ihave Hkv := apply.kvOwnPreO_true _ _ _ _ _ _ _ _ _ _ _ _ $$ Hkv
        iapply apply.mPreV_CL _ _ _ _ _ _ _ _ _ (apply.restWrCl E rq rs Q Post) _ (fun _ B => by
          simp only [apply.restWrCl, apply.alarmCl]
          rw [apply.restWrBkts_alarm hk, apply.restAfter_alarm rq x rs hk hs]; try exact .rfl)
        iapply apply.kvOwnPreC_mPreV
        iframe Hkv Hres
    wp_apply (hAlarm E Ch p opts c (GoInterface.ok ai) lAl x rs S log Pre Q Post info) $$ [Ha Htt Hmp HRO]
      as %resp %err ⟨Htt, Hpost, Hrt, %Herr, Hrsp, %a', %c', Ha', #Hs', #Hdj, HRO, %Hch⟩
    · iframe Ha Htt Hmp HRO
      iframe #
      ipureintro; exact ⟨hact, hN, hS⟩
    subst Herr
    ihave #HeI : (applyErrIs GoInterface.nil : IProp GF) $$ []
    · iapply applyErrIs_nil
    join_ar
    iunfold apply.mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    ihave HPP : apply.cPost true Pre Post
        (dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq true log crev T rs (Outcome.applied log false)) $$ [HPP]
    · iapply (apply.cPost_mono true Pre Post _ _ (fun h => ⟨by simp [hk], apply.dispatchNoEff_rest _ _ _ _ _ _ _ _ rfl
        (by rw [apply.restAfter_alarm _ _ _ hk hs]; exact h) (by simp [hk]) (by simp [hk]) (by simp [hk])⟩))
      simp only [apply.cPost, ↓reduceIte]
      iexact HPP
    iframe Htt Hrt Hres
    rw [apply.dispatchCrev_nonCmp c rq _ crev (by simp [hk])]
    iframe Hco
    iexists a', c', (Outcome.applied log false)
    simp only [apply.Outcome.logAfter]
    iframe Ha' Hs' Hdj Hkv
    grant_same
    isplitl [HPP]
    · iexact HPP
    isplitr
    · ipureintro
      refine ⟨?_, ?_, by simp [apply.kvFloorOk, apply.isFloorKind, hk]⟩
      · simp [apply.dispatchStepCl, apply.claimSkips, apply.dispatchStep, hk, apply.preV3Kind, apply.storeKind, apply.Outcome.logAfter]
      · unfold apply.chainAfterAt
        rw [if_pos ⟨rfl, hk⟩]
        refine ⟨x, S, hs, hS, ?_⟩
        rcases Hch with ⟨h1, h2, h3, -⟩ | h
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h.1, by rw [HcE]; exact h.2⟩
    isplitl []
    · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
    isplitl []
    · iapply (apply.grantRes_not_grant _ _ _ _ (by simp [hk]))
    isplitl [Hrsp]
    · iunfold apply.opAnsR
      rw [if_neg (fun h => by rw [hk] at h; cases h.1), if_pos ⟨hk, hn⟩]
      iexists _, x, S, resp
      iframe H0 Hrsp
      ipureintro; exact ⟨hs, hN, hS, rfl, rfl⟩
    isplitl []
    · iapply apply.resTrace_of $$ H0
      iapply apply.traceRes_null
    simp only [apply.dispatchResult, hk, apply.preV3Kind, _root_.true_or, _root_.or_true, ↓reduceIte]
    iframe %hn
    iexists _
    iframe H0
    isplitl; rotate_left
    · iexact HeI
    simp only [apply.dispatchAnswer, hk]
    ipureintro; exact ⟨⟨resp, rfl⟩, by first | rfl | trivial⟩
  have zAlarm : rq.alarm = none := nAl.1 (by simpa using Hif)
  obtain rfl : cc = false := hccO (apply.dispatchKind_ne_alarm zAlarm)
  wp_if_destruct
  · -- Authenticate (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lAu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nAu.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HAu
    have hk : dispatchKind rq = .authenticate := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthenticate : rq.authenticate = none := nAu.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthEnable (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lAE ≠ null := by simpa using Hif
    have hs : rq.authEnable = true := by
      cases h : rq.authEnable
      · exact absurd (nAE.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authEnable := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthEnable : rq.authEnable = false := nAE.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthDisable (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lAD ≠ null := by simpa using Hif
    have hs : rq.authDisable = true := by
      cases h : rq.authDisable
      · exact absurd (nAD.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authDisable := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthDisable : rq.authDisable = false := nAD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthStatus
    have hl : lAS ≠ null := by simpa using Hif
    have hs : rq.authStatus = true := by
      cases h : rq.authStatus
      · exact absurd (nAS.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authStatus := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, hs]
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreO_kvOwn _ true E _ _ _ log _ rs Pre Q Post $$ Hkv
    wp_apply HStatus $$ %log %info [Htt Hkv Hres] as %resp %err ⟨Htt, Hkv, Hres, #HeI, %Hrn, #Hro⟩
    · iframe
    join_ar
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜True⌝)) $$ [HPre]
    · iright; iframe HPre
    fin_same
    -- the reply frozen by the backend (#81 R-W D9 extended to `AuthStatus`)
    iexists resp; iframe Hro; ipureintro; exact ⟨rfl, Hrn⟩
  have zAuthStatus : rq.authStatus = false := nAS.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserAdd (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUA ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUA.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUA
    have hk : dispatchKind rq = .authUserAdd := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserAdd : rq.authUserAdd = none := nUA.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserDelete (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUD ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUD.2 h))
    have hk : dispatchKind rq = .authUserDelete := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserDelete : rq.authUserDelete = none := nUD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserChangePassword (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUC ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUC.2 h))
    have hk : dispatchKind rq = .authUserChangePassword := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserChangePassword : rq.authUserChangePassword = none := nUC.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserGrantRole (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUGR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUGR.2 h))
    have hk : dispatchKind rq = .authUserGrantRole := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserGrantRole : rq.authUserGrantRole = none := nUGR.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserGet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nUG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HUG
    have hk : dispatchKind rq = .authUserGet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserGet : rq.authUserGet = none := nUG.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserRevokeRole (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lURR ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nURR.2 h))
    have hk : dispatchKind rq = .authUserRevokeRole := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserRevokeRole : rq.authUserRevokeRole = none := nURR.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleAdd (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRA ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRA.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRA
    have hk : dispatchKind rq = .authRoleAdd := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthRoleAdd : rq.authRoleAdd = none := nRA.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleGrantPermission (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRGP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRGP.2 h))
    have hk : dispatchKind rq = .authRoleGrantPermission := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthRoleGrantPermission : rq.authRoleGrantPermission = none := nRGP.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleGet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRG ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRG.2 h))
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HRG
    have hk : dispatchKind rq = .authRoleGet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthRoleGet : rq.authRoleGet = none := nRG.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleRevokePermission (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRRP ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRRP.2 h))
    have hk : dispatchKind rq = .authRoleRevokePermission := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthRoleRevokePermission : rq.authRoleRevokePermission = none := nRRP.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleDelete (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRD ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRD.2 h))
    have hk : dispatchKind rq = .authRoleDelete := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthRoleDelete : rq.authRoleDelete = none := nRD.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthUserList (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lUL ≠ null := by simpa using Hif
    have hs : rq.authUserList = true := by
      cases h : rq.authUserList
      · exact absurd (nUL.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authUserList := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthUserList : rq.authUserList = false := nUL.1 (by simpa using Hif)
  wp_if_destruct
  · -- AuthRoleList (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lRL ≠ null := by simpa using Hif
    have hs : rq.authRoleList = true := by
      cases h : rq.authRoleList
      · exact absurd (nRL.2 h) hl
      · rfl
    have hk : dispatchKind rq = .authRoleList := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, zAuthUserList, hs]
    have hok := Hok.1
    simp only [rqOk, hk] at hok
  have zAuthRoleList : rq.authRoleList = false := nRL.1 (by simpa using Hif)
  -- `default`: `lg.Panic`: no field set, ruled out by the premise `dispatchOk`
  exfalso
  exact Hok.2.1.1 (by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, zCompaction, zLeaseGrant, zLeaseRevoke, zLeasePrimary, zLeaseCheckpoint, zAlarm, zAuthenticate, zAuthEnable, zAuthDisable, zAuthStatus, zAuthUserAdd, zAuthUserDelete, zAuthUserChangePassword, zAuthUserGrantRole, zAuthUserGet, zAuthUserRevokeRole, zAuthRoleAdd, zAuthRoleGrantPermission, zAuthRoleGet, zAuthRoleRevokePermission, zAuthRoleDelete, zAuthUserList, zAuthRoleList])
  -- after the join: `return ar` and the deferred metrics
  iintro Hj
  imod Hj with ⟨%resp, %err, %physc, %trace, %opS, a, r, ar, op, %Hop, #H0, #HeI, Hpost⟩
  -- (#81 F1) the reply lent to the warnings (`apply.warnLend_uber`), and back
  icases Hpost with ⟨Hqc, Hql, Hq1, Hq2, Hq3, Hq4, %a', %c', %o, Hq5, Hq6, Hq6b, Hq7, Hq8, Hq9, Hq10, Hq11, Hq12, Hq13,
    Hq14, Hq15, Hgr, Hrv, Hq16, Hdr⟩
  icases apply.warnLend_uber (T := T) hWL E rq log skip «$r0_ptr» o _ E.lm Hok.1 Hok.2.1.1 $$ [$H0 $Hgr $Hrv $Hdr]
    with ⟨%Pw, HPw, #Hdw, Hbw⟩
  ihave #H0' := H0
  iStructNamed H0'
  dtail
  all_goals
    ihave ⟨Hgr, Hrv, Hdr⟩ := Hbw $$ HPw
    iapply HΦ
    iframe HFS
    iframe Hqc Hql Hq1 Hq2 Hq3 Hq4
    iexists a', c', o
    iframe

end proof

end EtcdGrove
end Perennial
