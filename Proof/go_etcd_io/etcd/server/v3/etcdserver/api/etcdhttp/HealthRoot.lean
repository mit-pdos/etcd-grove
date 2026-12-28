/-
**`srv.AuthStore().WithRoot(ctx)`, as the health checks call it** (#102 item 9, 2026-12-22; `etcdhttp/health.go`,
`checkAPI`, `readCheck`), in both auth modes: from `WithRoot`'s two specs (auth off: `ctx` itself; the simple provider:
`ctx` or a context with the internal root token over it), a context the checks can read with (`healthCtx`). A lemma over
its callee's specs, as `ExpiryRoot.lean`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRead
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__WithRoot
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__WithRootOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section root
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.healthReadSrv_withRoot
    (hOff : auth.authStore.WithRoot.spec (GF := GF) (hG := hG))
    (hOn : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ etcdhttp.healthReadSrv s E ρ γr fl ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        □ ∀ ctx : GoInterfaceOk, {{ E.RD ∗ etcdhttp.healthCtx ctx }}
          (App (Val (stl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty @!! go!"WithRoot"))
            (Val #(GoInterface.ok ctx)))
          {{ (ctx' : GoInterfaceOk), RET #(GoInterface.ok ctx'); E.RD ∗ etcdhttp.healthCtx ctx' }} := by
  iintro ⟨#Hpkg, #Hs⟩
  iunfold etcdhttp.healthReadSrv at Hs
  icases Hs with ⟨#Hreq, #Hrd, -, -, ⟨%stl, #Hast⟩, #Hroot, -⟩
  iexists stl
  iframe Hast
  cases hau : ρ.kv.au with
  | false =>
    ihave #HEn := v3rpc.readOff_isAuthEnabled s stl E γr $$ [$Hrd $Hast]
    iintro !> %ctx %Φ !> ⟨HRD, #Hctx⟩ HΦ
    iapply hOff stl E.RD (GoInterface.ok ctx) $$ [HRD] [HΦ]
    · iframe Hpkg HRD; iexact HEn
    inext
    iintro HRD
    iapply HΦ
    iframe HRD Hctx
  | true =>
    ihave %hon := isServerReadM_authOn _ s E γr $$ Hrd
    obtain ⟨γa, ha⟩ := hon
    ihave #Hauth := srvAuthAt_of_viewsM _ s E ρ γr $$ [$Hreq $Hrd]
    ihave #Hr := Hroot $$ %rfl
    iunfold srvRootAuthAt at Hr
    ihave #Hr' := Hr $$ %γa %ha
    iunfold srvRootAuth at Hr'
    icases Hr' with ⟨%st, #Hfield, #Hstore, #Hsource⟩
    ihave ⟨%v, #Hv, #HAS⟩ := srvAuthAt_isAuthStore s E $$ Hauth
    icombine Hfield Hv gives %he
    subst he
    icombine Hfield Hast gives %he
    have hst : st = stl := by
      simp only [auth.authIface, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at he
      exact go.intoVal_inj he.2
    subst hst
    ihave #Hen := apply.isAuthStore_isAuthEnabled $$ HAS
    rw [ha]
    iintro !> %ctx %Φ !> ⟨HRD, #Hctx⟩ HΦ
    ihave #Hctx' := Hctx
    iunfold etcdhttp.healthCtx at Hctx'
    icases Hctx' with ⟨⟨%cd, #Hcd⟩, -⟩
    iapply hOn st γa E.RD ctx cd $$ [HRD] [HΦ]
    · iframe #; iframe HRD
    inext
    iintro %out ⟨HRD, #Hc, Hout⟩
    iapply HΦ $$ %out
    iframe HRD
    icases Hout with (%he | ⟨%pre, -, #Hch⟩)
    · subst he; iexact Hctx
    iapply etcdhttp.healthCtx_root ctx out cd _
    iframe #

end root

end EtcdGrove
end Perennial
