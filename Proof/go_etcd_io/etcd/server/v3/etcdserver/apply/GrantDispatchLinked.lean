module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCall
public import Spec.errors.Is
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.ApplySecObserve
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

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

set_option maxHeartbeats 6000000 in
/-- The active grant branch of dispatch. The installed applier accepts the
write close, while the deferred warnings borrow the response and return it. -/
theorem apply.uberApplier.dispatch.wp_grant
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG))
    (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) (c : apply.Chain) (a : GoInterface)
    (r : Loc) (rq : IRRModel) (g : LeaseGrantModel) (skip : Bool) (log F : mvcc.Log) (Pre Q Post : IProp GF)
    (rs : apply.RestM) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (crev : Int) (T U : List w64) (cl : w64)
    (hk : dispatchKind rq = .leaseGrant) (hs : rq.leaseGrant = some g) (hok : apply.rqOk E.lm log rq) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      zapLoggerOk opts.Logger' ∗ structFieldRef uberApplier go!"lg" p ↦□ opts.Logger' ∗
      structFieldRef uberApplier go!"warningApplyDuration" p ↦□ opts.WarningApplyDuration' ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.chainRes c a info ∗
      structFieldRef uberApplier go!"applyV3" p ↦ a ∗ apply.grantCall E c a ∗
      apply.mPreVRest (grantGoes c rq) E log Pre Q Post (apply.grantClV E g T rs Q Post) ∗
      apply.grantPermRq E rq ∗ apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.grantFresh E rq U ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗ E.FS ∗ apply.ciSplit E Pre ∗ E.RO rs ∗
      apply.cmpOwn E crev Ch.loan ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.grantEv E rq cl T true }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"dispatch")) (Val #r)) (Val #true))
  {{ (ar : Loc), RET #ar; apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ apply.chainResAny c a ∗ E.FS ∗
      apply.cmpOwn E (apply.dispatchCrev c rq true crev) Ch.loan ∗
      ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
        structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.grantCall E c' a' ∗
        apply.kvOwn E (o.logAfter log) ∗
        apply.ltHalf E (apply.revokeIds rq true o (apply.grantIds rq true o T)) ∗
        apply.everOwn E (apply.grantIds rq true o U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRest T rq true o
          (apply.grantRest t rq true o (apply.restAfter rq true rs)))) ∗
        ⌜apply.grantOutOk c rq true T o⌝ ∗
        apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq true log crev T rs o) ∗
        ⌜apply.dispatchStepCl cl c rq true log o ∧ apply.chainAfter rq true c c' ∧
          apply.kvFloorOk rq true F log o ∧ a' = a ∧ c' = c⌝ ∗
        (∀ _ : true = true, apply.chainClass E.authMode info c rq o) ∗ apply.grantRes E rq o ar ∗
        apply.revokeAnsR E rq ar ∗ apply.resTrace ar ∗ apply.dispatchResult rq true log skip ar o }} := by
  wp_start as ⟨#HlgN, #Hlg, #Hwad, #Hw, Hres, Ha, #Hs, Hkv, #Hgp, HLt, HEv, #HGf, Hrv,
    Htt, HFS, #HSp, HRO, Hco, Hcl, Hlr, Hge⟩
  imod machineClockLb_min with #Hmclk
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
  ihave %nCV := apply.optReqIs_null _ _ _ (apply.clusterVersionSetIs_nn lCV) $$ HCV
  ihave %nCM := apply.optReqIs_null _ _ _ (apply.memberAttrSetIs_nn lCM) $$ HCM
  ihave %nDI := apply.optReqIs_null _ _ _ (apply.downgradeInfoSetIs_nn lDI) $$ HDI
  ihave %nDT := apply.presentIs_null _ _ $$ HDT
  ihave #Hsp := Hs
  iunfold apply.grantCall at Hsp
  icases Hsp with ⟨%ai, %Hai, #HGrant⟩
  subst Hai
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
    have hk' : dispatchKind rq = .clusterVersionSet := by simp [dispatchKind, hs]
    rw [hk] at hk'
    cases hk'
  have zClusterVersionSet : rq.clusterVersionSet = none := nCV.1 (by simpa using Hif)
  wp_if_destruct
  · -- ClusterMemberAttrSet
    have hl : lCM ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCM.2 h))
    have hk' : dispatchKind rq = .clusterMemberAttrSet := by simp [dispatchKind, zClusterVersionSet, hs]
    rw [hk] at hk'
    cases hk'
  have zClusterMemberAttrSet : rq.clusterMemberAttrSet = none := nCM.1 (by simpa using Hif)
  wp_if_destruct
  · -- DowngradeInfoSet (D22, 2026-10-23: not admitted, `rqOk`)
    have hl : lDI ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDI.2 h))
    have hk' : dispatchKind rq = .downgradeInfoSet := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, hs]
    rw [hk] at hk'
    cases hk'
  have zDowngradeInfoSet : rq.downgradeInfoSet = none := nDI.1 (by simpa using Hif)
  wp_if_destruct
  · -- DowngradeVersionTest: nothing
    have hl : lDT ≠ null := by simpa using Hif
    have hs : rq.downgradeVersionTest = true := by
      cases h : rq.downgradeVersionTest
      · exact absurd (nDT.2 h) hl
      · rfl
    have hk' : dispatchKind rq = .downgradeVersionTest := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, hs]
    rw [hk] at hk'
    cases hk'
  have zDowngradeVersionTest : rq.downgradeVersionTest = false := nDT.1 (by simpa using Hif)
  (try wp_auto)
  wp_join iprop(|==> ∃ (resp : google_golang_org.protobuf.reflect.protoreflect.ProtoMessage)
      (err : GoError) (physc : GoChan) (trace : Loc) (opS : GoString),
      a_ptr ↦ p ∗ r_ptr ↦ r ∗ ar_ptr ↦ «$r0_ptr» ∗ op_ptr ↦ opS ∗ ⌜utf8Valid opS⌝ ∗
      «$r0_ptr» ↦□ Result.mk resp err physc trace ∗ applyErrIs err ∗
      (apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.chainResAny c (GoInterface.ok ai) ∗ apply.cmpOwn E (apply.dispatchCrev c rq true crev) Ch.loan ∗
        ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
          structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.grantCall E c' a' ∗
          apply.kvOwn E (o.logAfter log) ∗
          apply.ltHalf E (apply.revokeIds rq true o (apply.grantIds rq true o T)) ∗
          apply.everOwn E (apply.grantIds rq true o U) ∗ apply.revokeOwn E rq ∗
          (∃ t : w64, ⌜apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRest T rq true o
            (apply.grantRest t rq true o (apply.restAfter rq true rs)))) ∗
          ⌜apply.grantOutOk c rq true T o⌝ ∗
          apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff c rq true log crev T rs o) ∗
          ⌜apply.dispatchStepCl cl c rq true log o ∧ apply.chainAfter rq true c c' ∧
            apply.kvFloorOk rq true F log o ∧ a' = GoInterface.ok ai ∧ c' = c⌝ ∗
          (∀ _ : true = true, apply.chainClass E.authMode info c rq o) ∗
          apply.grantRes E rq o «$r0_ptr» ∗ apply.revokeAnsR E rq «$r0_ptr» ∗
          apply.resTrace «$r0_ptr» ∗ apply.dispatchResult rq true log skip «$r0_ptr» o))
    with [a r ar op «$r0» Hres Ha Hkv Htt Hco HLt HEv HRO Hrv Hcl Hlr Hge]
  · -- Range
    have hl : lRa ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nRa.2 h))
    have hk' : dispatchKind rq = .range := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, hs]
    rw [hk] at hk'
    cases hk'
  have zRange : rq.range = none := nRa.1 (by simpa using Hif)
  wp_if_destruct
  · -- Put
    have hl : lPu ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nPu.2 h))
    have hk' : dispatchKind rq = .put := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, hs]
    rw [hk] at hk'
    cases hk'
  have zPut : rq.put = none := nPu.1 (by simpa using Hif)
  wp_if_destruct
  · -- DeleteRange
    have hl : lDe ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nDe.2 h))
    have hk' : dispatchKind rq = .deleteRange := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, hs]
    rw [hk] at hk'
    cases hk'
  have zDeleteRange : rq.deleteRange = none := nDe.1 (by simpa using Hif)
  wp_if_destruct
  · -- Txn
    have hl : lTx ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nTx.2 h))
    have hk' : dispatchKind rq = .txn := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, hs]
    rw [hk] at hk'
    cases hk'
  have zTxn : rq.txn = none := nTx.1 (by simpa using Hif)
  wp_if_destruct
  · -- Compaction (M2's apply side, 2026-10-31: the chain's `Compaction`, `cmpTriple`)
    have hl : lCo ≠ null := by simpa using Hif
    obtain ⟨x, hs⟩ := Option.ne_none_iff_exists'.mp (fun h => hl (nCo.2 h))
    have hk' : dispatchKind rq = .compaction := by simp [dispatchKind, zClusterVersionSet, zClusterMemberAttrSet, zDowngradeInfoSet, zDowngradeVersionTest, zRange, zPut, zDeleteRange, zTxn, hs]
    rw [hk] at hk'
    cases hk'
  have zCompaction : rq.compaction = none := nCo.1 (by simpa using Hif)
  wp_if_destruct
  · -- LeaseGrant
    ihave #HR := apply.optReqIs_some _ _ _ _ hs $$ HLG
    have hok := (apply.rqOk_leaseGrant _ _ _ hk).1 hok
    iunfold apply.grantPermRq at Hgp
    ihave #Hgr := Hgp $$ %hk
    have hlgT : E.lg = true := by simpa [apply.AEnv.lg_eq] using hok.1
    ihave HEv := apply.everOwn_of_lg E U hlgT $$ HEv
    iunfold apply.grantFresh at HGf
    ihave #HGf' := HGf $$ %hk %g %hs
    ihave Hmp := apply.mPreV_of_rest _ _ _ _ _ _ _ _ _ $$ [$Hkv $Hres]
    -- (lease stage B, ruling 1 (b)) the lessor-epoch resource `E.LE` lent out of `claimHalf` for the grant
    iunfold apply.claimHalf at Hcl
    icases Hcl with ⟨Hcl1, Hck, Hokn, HLE⟩
    -- (#90 S8c, 5e text 3) the grant's evidence, for the request's grant (`grantEv`)
    iunfold apply.grantEv at Hge
    rw [ite_eq_left (show dispatchKind rq = .leaseGrant ∧ true = true from ⟨hk, rfl⟩)]
    ihave Hge := Hge $$ %g %hs
    wp_apply HGrant $$ %lLG %rq %g %log %T %rs %U %cl %Pre %Q %Post %info
      [Htt HLt HRO Hmp HEv HLE Hge] as %resp %err ⟨Htt, %o, Hpost⟩
    · iframe Htt
      iunfold apply.grantPreClose
      isplitr
      · ipureintro; exact ⟨by simpa [apply.AEnv.lg_eq] using hok.1, hs, hk⟩
      iframe HR HSp HGf' Hmp HLt HRO HEv HLE Hge
      iapply Hgr $$ %g %hs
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
    icases HRO with ⟨%t, %Htt, HRO⟩
    isplitl [HRO]
    · iexists t
      isplitr
      · ipureintro; exact Htt
      rw [apply.restAfter_other rq true rs zClusterVersionSet zClusterMemberAttrSet,
          apply.revokeRest_nonRevoke _ _ _ _ _ (by simp [hk])]; iexact HRO
    isplitr
    · ipureintro
      intro _ _ g hg
      rw [hs] at hg; cases hg
      exact Hst.2.1.trans Hst.2.2
    isplitl [HPP]
    · simp only [apply.cPost, ↓reduceIte]
      icases HPP with (HP | ⟨HP, %hN⟩)
      · ileft; iexact HP
      · iright; iframe HP; ipureintro
        obtain ⟨e, rfl⟩ := hN
        exact ⟨by simp [hk], rfl, apply.dispatchCrev_nonCmp _ _ _ _ (by simp [hk]),
          by rw [apply.grantIds_rejected, apply.revokeIds_rejected],
          fun t => by
            rw [apply.restAfter_other rq true rs zClusterVersionSet zClusterMemberAttrSet,
              apply.grantRest_rejected, apply.revokeRest_rejected]⟩
    isplitr
    · ipureintro
      refine ⟨?_, Or.inl rfl, ?_, rfl, rfl⟩
      · refine apply.dispatchStepCl_of (apply.not_claimSkips_kind (by simp [hk])) ?_; rw [apply.dispatchStep, ite_eq_right (by simp [hk, apply.preV3Kind]), ite_eq_left (Or.inr hk)]
        exact Hst.1
      · simp [apply.kvFloorOk, apply.isFloorKind, hk]
    isplitl []
    · iintro %_; iapply (apply.chainClass_nonKV _ _ _ _ _ (by rw [hk]; rfl))
    isplitl [Hans HlE]
    · iunfold apply.grantRes
      rw [ite_eq_left ⟨hk, hn⟩]
      iexists _
      iframe H0
      isplitl [Hans]
      · iexact Hans
      iframe HlE
      ipureintro; exact Hst.2.1.mp
    isplitl []
    · iapply (apply.revokeAnsR_not_revoke _ _ _ (by simp [hk]))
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
  have hnil : rq.leaseGrant = none := nLG.1 (by simpa using Hif)
  rw [hs] at hnil
  cases hnil
  -- after the join: `return ar` and the deferred metrics
  iintro Hj
  imod Hj with ⟨%resp, %err, %physc, %trace, %opS, a, r, ar, op, %Hop, #H0, #HeI, Hpost⟩
  -- (#81 F1) the reply lent to the warnings (`apply.warnLend_uber`), and back
  icases Hpost with ⟨Hqc, Hql, Hq1, Hq2, Hq3, Hq4, %a', %c', %o, Hq5, Hq6, Hq7, Hq8, Hq9, Hq10, Hq11, Hq12, Hq13,
    Hq14, Hq15, Hgr, Hrv, Hq16, Hdr⟩
  icases apply.warnLend_uber hWL E rq log skip «$r0_ptr» o _ E.lm hok (by simp [hk]) $$ [$H0 $Hgr $Hrv $Hdr]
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
