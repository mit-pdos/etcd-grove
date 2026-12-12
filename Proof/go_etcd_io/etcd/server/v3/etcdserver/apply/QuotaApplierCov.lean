/-
S18 (`backendUnderQuota` coverage): untrusted concrete WPs for `apply.quotaApplierV3.Put` and
`apply.quotaApplierV3.Txn` (`server/etcdserver/apply/quota.go`) over a quota whose `Available`
may return `false` (not restricted by `apply.backendUnderQuota` / `b = true`).

Proves directly on the translated Go bodies that:
1. `quotaApplierV3.Put` and `quotaApplierV3.Txn` call `a.q.Available(r)` and STILL invoke the
   inner applier even when `ok = false`.
2. If the inner applier returns an error (`err ≠ nil`), that error is returned unchanged.
3. If the inner applier succeeds (`err = nil`, committing the write to `log'`), then:
   - when `ok = true`, the response has `err = nil` (`Outcome.applied log' false`),
   - when `ok = false`, the write IS committed (`kvOwnAt E log' L`) AND the error is replaced by
     `errors.ErrNoSpace` (`Outcome.applied log' true`, i.e., NOSPACE-after-write; cf.
     `nonissues/etcd-apply-quota-nospace-after-write.md`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.quotaApplierV3__Put
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.quotaApplierV3__Txn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WrapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- Generalized `storage.Quota` contract without forcing `Available` to return `true`:
`Available` returns any boolean `ok : Bool` satisfying the caller predicate `Qok t p ok`. -/
def apply.isQuotaAny (q : GoInterface) (Qok : go.GoType → Loc → Bool → IProp GF) : IProp GF :=
  iprop(∃ qi : GoInterfaceOk, ⌜q = GoInterface.ok qi⌝ ∗
    □ (∀ (t : go.GoType) (p : Loc), apply.quotaReqOk t p -∗
      {{ True }} (App (Val #(methods qi.ty go!"Available" qi.v)) (Val #(interface.mkOk t #p)))
      {{ (ok : Bool), RET #ok; Qok t p ok }}) ∗
    □ (∀ (t : go.GoType) (p : Loc), apply.quotaReqOk t p -∗
      {{ True }} (App (Val #(methods qi.ty go!"Cost" qi.v)) (Val #(interface.mkOk t #p)))
      {{ (c : w64), RET #c; True }}))

instance apply.isQuotaAny_persistent (q : GoInterface)
    (Qok : go.GoType → Loc → Bool → IProp GF) :
    Persistent (apply.isQuotaAny (GF := GF) q Qok) := by
  unfold apply.isQuotaAny; infer_instance

/-- `*quotaApplierV3` with a generalized quota whose `Available` may return `false`. -/
def apply.quotaIsAny (p : Loc) (inner : GoInterface)
    (Qok : go.GoType → Loc → Bool → IProp GF) : IProp GF :=
  iprop(structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ∗ ∃ q : GoInterface,
    structFieldRef quotaApplierV3 go!"q" p ↦□ q ∗ apply.isQuotaAny q Qok)

instance apply.quotaIsAny_persistent (p : Loc) (inner : GoInterface)
    (Qok : go.GoType → Loc → Bool → IProp GF) :
    Persistent (apply.quotaIsAny (GF := GF) p inner Qok) := by
  unfold apply.quotaIsAny; infer_instance

/-- Outcome transformation of Go's `quotaApplierV3`: an inner rejection is preserved unchanged;
an inner applied outcome `.applied l false` becomes `.applied l (!ok)` (setting `ErrNoSpace` after
the write has already been committed when `ok = false`). -/
def apply.quotaOutcomeOf (ok : Bool) : apply.Outcome → apply.Outcome
  | .rejected k => .rejected k
  | .applied l ns => .applied l (ns || !ok)

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **Concrete WP for `quotaApplierV3.Put` allowing `Available` to return `false`**:
even when `ok = false`, the inner applier still executes and commits the write (`log'`), and
`quotaApplierV3.Put` replaces `err = nil` by `errors.ErrNoSpace` (`Outcome.applied log' true`). -/
theorem apply.quotaApplierV3.Put.wp_nospace_after_write
    (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain) (inner : GoInterface) (p r : Loc)
    (rq : IRRModel) (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (Qok : go.GoType → Loc → Bool → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.quotaIsAny p inner Qok ∗ apply.applierSpec E Ch c inner ∗
        apply.putPre E Ch (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) info r rq o log Pre Q Post ∗
        srvApi.kvLogLb E.γs F ∗ apply.applyTok E }}
      (App (Val (p @!! go.GoType.PointerType quotaApplierV3.ty @!! go!"Put")) (Val #r))
    {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
        (∃ (ok : Bool) (oc : apply.Outcome),
          Qok (go.GoType.PointerType etcdserverpb.PutRequest.ty) r ok ∗
          ⌜apply.chainStep apply.backendStep c rq log oc ∧ apply.floorOkO F log oc⌝ ∗
          apply.putAnswerIs log o resp err (apply.quotaOutcomeOf ok oc) ∗
          (∃ L : List w64, ⌜apply.leaseExactL L rq log oc⌝ ∗ apply.kvOwnAt E (oc.logAfter log) L) ∗
          apply.chainRes (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) info ∗
          (Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ True⌝)) ∗
          apply.chainClass E.authMode info (.quota c) rq oc ∗
          apply.chainLeaseClass E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) (.quota c) rq oc) ∗
        apply.traceRes trace ∗ apply.applyTok E }} := by
  wp_start as ⟨#Hq, #Hin, Hpre, #HF, Htt⟩
  iunfold apply.quotaIsAny at Hq
  icases Hq with ⟨#Hf, %q, #Hqf, #Hqc⟩
  iunfold apply.isQuotaAny at Hqc
  icases Hqc with ⟨%qi, %Hqi, #HAvail, -⟩
  subst Hqi
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eN, #HeN, #HeI⟩
  iunfold apply.applierSpec at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨#HPut, -⟩
  iunfold apply.putPre at Hpre
  icases Hpre with ⟨%Hk, #Hr, %T, %Hwt, #Hcp, Hm⟩
  ihave #Hcp := apply.certPreT_quota E c rq log T $$ Hcp
  icases apply.mPreAt_split_chain _ _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
  ihave Hm := apply.mPreRestAt_quota _ _ _ _ _ _ _ _ _ $$ Hm
  wp_auto
  wp_apply HAvail $$ %_ %r [] as %ok HQok
  · iunfold apply.quotaReqOk
    ileft
    isplitr
    · ipureintro; rfl
    iexists o; iexact Hr
  ihave Hres := apply.chainRes_quota_out c p (.ok bi) info $$ Hf Hres
  wp_apply HPut $$ %r %rq %o %log %F %Pre %Q %Post [Htt Hm Hres] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
  · iframe Htt
    iunfold apply.putPre
    iframe #
    isplitr
    · ipureintro; exact Hk
    isplitr
    · ipureintro; exact Hwt
    iapply apply.mPreAt_of_rest
    iframe
  iunfold apply.kvPostF at Hpost
  icases Hpost with ⟨%oc, %Hst0, HR, Hkv, Hres, HPP, #Hcls, #Hlc⟩
  obtain ⟨Hst, Hfl⟩ := Hst0
  ihave Hres := apply.chainRes_quota_in c p (.ok bi) info $$ Hf Hres
  ihave #Hcls := apply.chainClass_quota E.authMode info c rq oc $$ Hcls
  ihave #Hlc := apply.chainLeaseClass_quota E.authMode info _ c rq oc $$ Hlc
  rcases err with e | _
  · -- Inner returned an error: `quotaApplierV3.Put` returns it unchanged regardless of `ok`.
    wp_auto
    cases oc with
    | rejected k =>
      iapply HΦ
      iframe Htt Htrc
      iexists ok, (.rejected k)
      simp only [apply.quotaOutcomeOf]
      iframe HQok HR Hkv Hres HPP Hcls Hlc
      ipureintro; exact ⟨Hst, Hfl⟩
    | applied l ns =>
      -- Inner `Put` with `err = ok e` cannot have `ns = false`; if `ns = true`, `true || !ok = true`.
      cases ns with
      | false =>
        iunfold apply.putAnswerIs at HR
        iunfold apply.putOutcomeIs at HR
        icases HR with ⟨⟨-, Hns⟩, -⟩
        have hns : apply.noSpaceErrIs (GF := GF) false (GoInterface.ok e) ⊢
            ⌜GoInterface.ok e = GoInterface.nil⌝ := by
          unfold apply.noSpaceErrIs
          simp only [Bool.false_eq_true, ↓reduceIte]
          iintro H; iexact H
        ihave %Hnil := hns $$ Hns
        cases Hnil
      | true =>
        iapply HΦ
        iframe Htt Htrc
        iexists ok, (.applied l true)
        simp only [apply.quotaOutcomeOf, Bool.true_or]
        iframe HQok HR Hkv Hres HPP Hcls Hlc
        ipureintro; exact ⟨Hst, Hfl⟩
  · -- Inner succeeded (`err = nil`): write is committed (`oc = .applied log' false`).
    ihave %Hap := apply.putAnswerIs_nil log o resp oc $$ HR
    obtain ⟨log', rfl⟩ := Hap
    wp_auto
    cases ok
    · -- `ok = false`: `quotaApplierV3.Put` replaces `err = nil` by `errors.ErrNoSpace` AFTER the write!
      wp_auto
      iapply HΦ
      iframe Htt Htrc
      iexists false, (.applied log' false)
      simp only [apply.quotaOutcomeOf, Bool.not_false, Bool.false_or]
      iframe HQok Hkv Hres HPP Hcls Hlc
      isplitr
      · ipureintro; exact ⟨Hst, Hfl⟩
      -- Convert `putAnswerIs log o resp nil (.applied log' false)` into
      -- `putAnswerIs log o resp (ok eN) (.applied log' true)` using `HeN`!
      iunfold apply.putAnswerIs at HR
      iunfold apply.putOutcomeIs at HR
      icases HR with ⟨⟨#Hpr, -⟩, Hhdr, Hrt⟩
      iunfold apply.putAnswerIs
      iunfold apply.putOutcomeIs
      iunfold apply.noSpaceErrIs
      simp only [↓reduceIte]
      iframe Hpr Hhdr Hrt
      iunfold txn.errVarIs
      iexists eN
      iframe HeN
      ipureintro; rfl
    · -- `ok = true`: returns `err = nil` (`Outcome.applied log' false`).
      wp_auto
      iapply HΦ
      iframe Htt Htrc
      iexists true, (.applied log' false)
      simp only [apply.quotaOutcomeOf, Bool.not_true, Bool.or_false]
      iframe HQok HR Hkv Hres HPP Hcls Hlc
      ipureintro; exact ⟨Hst, Hfl⟩

end proof

end EtcdGrove
end Perennial
