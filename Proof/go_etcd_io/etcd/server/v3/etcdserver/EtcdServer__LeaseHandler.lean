/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseHandler.lean`, over
`leasehttp.NewHandler`, `s.ApplyWaitCommit`, the lease-primary functions `s.leaseRenewAsPrimary` and
`s.leaseTimeToLiveAsPrimary` (the handler's `renew` and `timeToLive`, lent `levelTok 0 ∗ srvReadReader s γr`
per request) and the handler's `ServeHTTP` (#85, 2026-12-05; lease timing S5 stage B, 2026-12-07, ledger).
Lean-first (no Rocq counterpart). The time-to-live answer's encoding size bound comes from
`leaseTimeToLiveAsPrimary`'s keys guard (`ttlKeysSmall`, `leasehttp.ttlPrimaryResp_freeze`; the fork's
`lease-fix4`, 2026-12-07: until then a `sorry`). The request's context is a context by the handler's (`http.srvReqCtxOk`, from the interim step axiom
`http.ReqContext_isContext_interim` at `r.Context()`, 2026-12-07).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyWaitCommit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseRenewAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLiveAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.NewHandler
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler__ServeHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseHandlerDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A request the mux routes to one of the lease handler's two patterns is to that path** (both are
exact patterns: no trailing `/`). -/
theorem leasehttp.leasePath_of_muxRoute (pats : List GoString) (R : http.HReq) (p : GoString)
    (hp : p = go!"/leases" ∨ p = go!"/leases/internal") (h : http.muxRoute pats R = some p) :
    R.path = p := by
  have hm := route_matches pats R.path p (http.route_of_muxRoute h)
  unfold http.patMatches at hm
  have hl : p.getLast? ≠ some (W8 47) := by rcases hp with rfl | rfl <;> decide
  simp only [hl, ite_false] at hm
  exact (beq_iff_eq.1 hm).symm

/-- One route of the lease handler, from `ServeHTTP`'s spec, at the need `▷ X` (`X` given back by
`ServeHTTP`, under the later again). -/
theorem leasehttp.leaseRoute (hServe : leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (X : IProp GF) (H : http.HttpNet GF) (a : GoString) (pats : List GoString) (p : GoString) (h : Loc)
    (hp : p = go!"/leases" ∨ p = go!"/leases/internal") (rp : w64 → Rat → w64 → IProp GF)
    (hP : leasehttp.leaseProtoOk (H.proto a) rp) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp -∗
      leasehttp.leaseHandlerOk X rp h -∗
      http.handlerFor H a iprop(▷ X) pats p
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler.ty)
          #h) := by
  iintro #Hpkg #Hh
  iunfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl Hlt
  have hpath := leasehttp.leasePath_of_muxRoute pats R p hp Hr.2
  have hlp : leasehttp.leasePath R := by
    unfold leasehttp.leasePath; rw [hpath]; exact hp
  ihave Hb := http.reqBody_fixed H a R γk rd (hP R hlp).1 $$ Hbody
  ihave Hwp := (hServe X rp H a h wi r R γk rd Hr.1 hlp hP) $$ Hpkg Hh Hra Hreq Hb Hw Hhd %Hfl Hlt
  iapply wp_wand $$ Hwp
  iintro %v ⟨HX, Hd⟩
  iframe Hd
  inext
  iexact HX

theorem EtcdServer.LeaseHandler.wp_proof
    (hNew : leasehttp.NewHandler.spec (GF := GF) (hG := hG))
    (hAwc : EtcdServer.ApplyWaitCommit.spec (GF := GF) (hG := hG))
    (hRAP : EtcdServer.leaseRenewAsPrimary.spec (GF := GF) (hG := hG))
    (hTAP : EtcdServer.leaseTimeToLiveAsPrimary.spec (GF := GF) (hG := hG))
    (hServe : leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseHandler.spec (GF := GF) (hG := hG) := by
  intro _ s E ρ γr γl
  wp_start as ⟨#Hlr, #Hpool, #Hsrv, #Hreq⟩
  have Hth : threadBound GF ≤ 2 ^ 30 - 1 := ThreadBoundLe.le_of (2 ^ 29) (by decide)
  ihave #HpoolB := lease.lessorRdPoolB_intro γl Hth $$ Hpool
  ihave #Pes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hpkgl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp $$ []
  · iPkgInit
  ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plz
  icases Hli with ⟨#HNF, -, -, -, -, -, -, -, -, -, #HNP, -⟩
  ihave ⟨%et, %tm, #Het, #Htm⟩ := isServerReqM_cfgTicks ρ.kv.au s E ρ $$ Hreq
  ihave #Hlr0 := Hlr
  iunfold srvLessorRd at Hlr0
  icases Hlr0 with ⟨%lp, #Hla, -⟩
  wp_auto
  -- `s.ApplyWaitCommit`
  ihave #Hwc : leasehttp.waitchOk (GF := GF)
      (methods (go.GoType.PointerType EtcdServer.ty) go!"ApplyWaitCommit" #s) $$ []
  · iunfold leasehttp.waitchOk
    iintro !> %Φ' !> - HΦ'
    wp_apply (hAwc s ρ.kv.au E γr) as %ch ⟨%d, %Q, -, #Hb, -⟩
    · iframe #
    iapply HΦ'
    iexists Q
    iexact Hb
  -- `s.leaseRenewAsPrimary`, lent the request's level-0 token and read-loop reader slot
  ihave #Hrf : leasehttp.renewFnOk (GF := GF) iprop(levelTok 0 ∗ srvReadReader s γr) (renewPromiseK γr.kv)
      (methods (go.GoType.PointerType EtcdServer.ty) go!"leaseRenewAsPrimary" #s) $$ []
  · iunfold leasehttp.renewFnOk
    iintro !> %ctx %id %oτ0 %Φ' !> ⟨#Hc, ⟨Htk, Hrd⟩, #Hτ⟩ HΦ'
    iunfold http.srvReqCtxOk at Hc
    icases Hc with ⟨-, %cd, #Hcx⟩
    ihave Hlc : leaseCtx (GF := GF) false ctx cd $$ []
    · rw [leaseCtx_false]; iexact Hcx
    -- (#90 R2 texts 3+4) the request's send time (`oτ0`, from the protocol's request knowledge; was `none`)
    -- (#90 keepAliveOnce R (4)) no grant witness (`none`: the forwarded renewal has none)
    wp_apply (hRAP s E γr γl et tm false ctx cd id oτ0 _ none) $$ [Htk Hrd Hlc] as %ttl %err ⟨-, Hrd, Htk, Hre⟩
    · iframe #; iframe Htk Hrd Hlc
      iintro !> %hs; cases hs
    iapply HΦ'
    iframe Htk Hrd
    icases Hre with (⟨%Hn, %Hpos, Hnil⟩ | ⟨%e, #He, %Hre⟩ | ⟨%e, #He, %Hre, -⟩)
    · subst Hn
      isplitr
      · unfold leasehttp.handlerErrOk; ileft; ipureintro; rfl
      iintro -
      isplitr
      · ipureintro; exact Hpos
      cases oτ0 with
      | none =>
        imodintro
        iintro %τ1 %h
        exact absurd h (by simp)
      | some τ0 =>
        ihave #Hr : renewPromiseK γr.kv id (τ0 : Rat) ttl $$ [Hnil]
        · iunfold renewPromiseK
          iintro %hl %hx
          iapply Hnil $$ %hl %hx %τ0 %rfl
        imodintro
        iintro %τ1 %h
        cases Option.some.inj h
        iexact Hr
    · subst Hre
      isplitr
      · iapply leasehttp.handlerErrOk_of_leaseErrVar _ e $$ HNP He
      · iintro %hn; cases hn
    · subst Hre
      isplitr
      · iapply leasehttp.handlerErrOk_of_leaseErrVar _ e $$ HNF He
      · iintro %hn; cases hn
  -- `s.leaseTimeToLiveAsPrimary`, lent the same
  ihave #Htf : leasehttp.ttlFnOk (GF := GF) iprop(levelTok 0 ∗ srvReadReader s γr)
      (methods (go.GoType.PointerType EtcdServer.ty) go!"leaseTimeToLiveAsPrimary" #s) $$ []
  · iunfold leasehttp.ttlFnOk
    iintro !> %ctx %req %v %Φ' !> ⟨#Hc, ⟨Htk, Hrd⟩, Hrq⟩ HΦ'
    iunfold http.srvReqCtxOk at Hc
    icases Hc with ⟨-, %cd, #Hcx⟩
    ihave Hlc : leaseCtx (GF := GF) false ctx cd $$ []
    · rw [leaseCtx_false]; iexact Hcx
    iapply wp_fupd
    wp_apply (hTAP s E ρ γr γl et tm false ctx cd req (DFrac.own 1) v) $$ [Htk Hrd Hrq Hlc]
      as %resp %err ⟨-, Hrd, Htk, Hrq, Hres⟩
    · iframe #; iframe Htk Hrd Hrq Hlc
    icases Hres with (⟨%Herr, %x, Hx, %Hhn, %Hid, Hh, Hu, Hk⟩ | ⟨%Hn, #He⟩)
    · imod leasehttp.ttlPrimaryResp_freeze resp x ⊤ $$ [Hx Hh Hu Hk] with ⟨%c, #Hro, %Hhd⟩
      · iframe
      imodintro
      iapply HΦ'
      iframe Htk Hrd
      ileft
      isplitr
      · ipureintro; exact Herr
      iexists c
      iframe Hro
      ipureintro
      exact Hhd
    · imodintro
      iapply HΦ'
      iframe Htk Hrd
      iright
      isplitr
      · ipureintro; exact Hn.2
      iapply leasehttp.handlerErrOk_of_applyErrIs; iexact He
  wp_apply (hNew iprop(levelTok 0 ∗ srvReadReader s γr) (renewPromiseK γr.kv) _ _ _) as %h #Hh
  · iframe #
  iapply HΦ
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ h
  iintro !> %H %a %pats %rp %hP #Hconv
  ihave #Hh' := leasehttp.leaseHandlerOk_mono _ rp _ h $$ Hconv Hh
  isplitl
  · iapply (leasehttp.leaseRoute hServe _ H a pats _ h (Or.inl rfl) rp hP) $$ Hpkgl Hh'
  · iapply (leasehttp.leaseRoute hServe _ H a pats _ h (Or.inr rfl) rp hP) $$ Hpkgl Hh'

end proof

end EtcdGrove
end Perennial
