module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantBackendLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCallChainLinked
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.newApplierV3Backend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.newAuthApplierV3
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__restoreAlarms
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendQuota

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

namespace apply

theorem grantCall_alarm (E : AEnv GF) (ns cr : Bool) (base a : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      alarmShape ns cr base a ⊢ grantCall E (baseChain E.authOn) base -∗
      grantCall E (alarmChain E.authOn ns cr) a := by
  iintro ⟨#Hpkg, #Hsh⟩ Hb
  iunfold alarmShape at Hsh
  icases Hsh with ⟨%a1, #H1, #H2⟩
  ihave Ha1 : grantCall E (if ns then Chain.capped (baseChain E.authOn) else baseChain E.authOn)
      a1 $$ [Hb]
  · cases ns
    · iunfold cappedShape at H1
      icases H1 with %h1
      subst h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hb
    · iunfold cappedShape at H1
      icases H1 with ⟨%pc, %h1, #Hc⟩
      subst h1
      iunfold cappedIs at Hc
      simp only [↓reduceIte]
      iapply grantCall_capped E _ pc $$ Hpkg
  unfold alarmChain
  cases cr
  · iunfold corruptShape at H2
    icases H2 with %h2
    subst h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Ha1
  · iunfold corruptShape at H2
    icases H2 with ⟨%pr, %h2, #Hc⟩
    subst h2
    iunfold corruptIs at Hc
    simp only [↓reduceIte]
    iapply grantCall_corrupt E _ pr $$ Hpkg

end apply

/-- Keep the quota object needed to run Available on a grant. -/
theorem apply.newQuotaApplierV3.wp_grant
    (hNBQ : storage.NewBackendQuota.spec (GF := GF) (hG := hG))
    (lg : Loc) (cfg : w64) (be app : GoInterface) (Hbuq : apply.backendUnderQuota) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ zapLoggerOk lg ∗ apply.quotaBackend be }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.newQuotaApplierV3))
      (Val #lg)) (Val #cfg)) (Val #be)) (Val #app))
  {{ (a : GoInterface), RET #a;
      ∃ p : Loc, ⌜a = interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p⌝ ∗ apply.quotaIs p app }} := by
  wp_start as ⟨#Hlg, #HB⟩
  wp_auto
  wp_apply hNBQ _ _ _ _ Hbuq $$ [$Hlg $HB] as %q #Hq
  wp_alloc p as Hp
  iStructNamed Hp
  ipersist applierV3
  ipersist q
  wp_auto
  iapply HΦ
  iexists p
  isplitr
  · ipureintro; rfl
  iunfold apply.quotaIs
  iframe applierV3
  iexists _
  iframe q Hq

/-- Build the grant capability for the actual auth and quota wrappers. -/
theorem apply.newApplierV3.wp_grant
    (hB : apply.newApplierV3Backend.spec (GF := GF) (hG := hG))
    (hA : apply.newAuthApplierV3.spec (GF := GF) (hG := hG))
    (hNBQ : storage.NewBackendQuota.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (opts : ApplierOptions) (Hbuq : apply.backendUnderQuota) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ zapLoggerOk opts.Logger' ∗ apply.quotaBackend opts.Backend' }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.newApplierV3)) (Val #opts))
  {{ (a : GoInterface), RET #a;
      □ (∀ (E : AEnv GF) (Ch : apply.KChan GF), apply.backendGrantOpts E Ch opts -∗
        apply.grantCall E (apply.baseChain E.authOn) a) }} := by
  wp_start as ⟨#Hlg, #HB⟩
  wp_auto
  wp_apply (hB opts) $$ [] as %b ⟨⟨%pb, %Hpb, #Hpbo⟩, -⟩
  wp_apply (apply.newQuotaApplierV3.wp_grant hNBQ opts.Logger' opts.QuotaBackendBytesCfg' opts.Backend' b Hbuq)
    $$ [$Hlg $HB] as %q ⟨%pq, %Hpq, #Hq⟩
  wp_apply (hA opts.AuthStore' q opts.Lessor') $$ [] as %p ⟨#Hpaf, -⟩
  subst Hpb Hpq
  iapply HΦ
  iintro !> %E %Ch #Hopts
  ihave #Hbk : apply.backendGrantIs E Ch pb $$ []
  · iunfold apply.backendGrantIs; iexists opts; iframe Hpbo Hopts
  ihave #Hb := apply.grantCall_backend hsh E Ch pb $$ [$Hpkg $Hbk]
  ihave #Hqc := apply.grantCall_quota E .backend pq _ $$ [$Hpkg $Hq $Hb]
  unfold apply.baseChain
  iapply apply.grantCall_auth E E.authOn (.quota .backend) p _ $$ [$Hpkg $Hpaf $Hqc]

/-- After restoring alarms, the current applier offers the grant call for
any installed environment matching its options, including a new lease window. -/
theorem apply.NewUberApplier.wp_grant
    (hB : apply.newApplierV3Backend.spec (GF := GF) (hG := hG))
    (hA : apply.newAuthApplierV3.spec (GF := GF) (hG := hG))
    (hNBQ : storage.NewBackendQuota.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hR : apply.uberApplier.restoreAlarms.spec (GF := GF) (hG := hG))
    (opts : ApplierOptions) (T : IProp GF) (z : Bool) (Hbuq : apply.backendUnderQuota) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.alarmGetIs opts.AlarmStore' T z ∗ T ∗ zapLoggerOk opts.Logger' ∗ apply.quotaBackend opts.Backend' }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.NewUberApplier)) (Val #opts))
  {{ (ua : GoInterface), RET #ua; T ∗ ∃ p : Loc,
      ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
      structFieldRef uberApplier go!"lg" p ↦□ opts.Logger' ∗
      structFieldRef uberApplier go!"warningApplyDuration" p ↦□ opts.WarningApplyDuration' ∗
      ∃ (ns cr : Bool) (a : GoInterface), ⌜z = true → ns = false ∧ cr = false⌝ ∗
        structFieldRef uberApplier go!"applyV3" p ↦ a ∗
        □ (∀ (E : AEnv GF) (Ch : apply.KChan GF), apply.backendGrantOpts E Ch opts -∗
          apply.grantCall E (apply.alarmChain E.authOn ns cr) a) }} := by
  wp_start as ⟨#HGet, HT, #Hlg, #HB⟩
  wp_auto
  wp_apply (apply.newApplierV3.wp_grant hB hA hNBQ hsh opts Hbuq) $$ [$Hlg $HB] as %base #Hbase
  ihave ⟨Hu, %Hun⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  iStructNamed Hu
  ipersist lg
  ipersist warningApplyDuration
  ipersist alarmStore
  ipersist applyV3base
  wp_apply (hR «$r0_ptr» opts.AlarmStore' base _ T z) $$ [applyV3 HT]
    as ⟨HT, %ns, %cr, %a', %Hz, Ha', -, #Hsh⟩
  · iframe #
    iframe applyV3 HT
  iapply HΦ
  iframe HT
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iframe lg warningApplyDuration
  iexists ns, cr, a'
  iframe Ha'
  isplitr
  · ipureintro; exact Hz
  iintro !> %E %Ch #Hopts
  ihave #Hb := Hbase $$ %E %Ch Hopts
  iapply apply.grantCall_alarm E ns cr base a' $$ [$Hpkg $Hsh] Hb

end proof
end EtcdGrove
end Perennial
