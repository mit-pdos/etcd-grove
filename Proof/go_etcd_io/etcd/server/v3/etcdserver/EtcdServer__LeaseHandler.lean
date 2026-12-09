/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseHandler.lean`, over
`leasehttp.NewHandler`, `s.ApplyWaitCommit` and the handler's `ServeHTTP` (#85, 2026-12-05). Lean-first
(no Rocq counterpart). Not linked: `leaseHandler.ServeHTTP` is not linked yet (its proof has two `sorry`s).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyWaitCommit
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.NewHandler
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler__ServeHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs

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

/-- One route of the lease handler, from `ServeHTTP`'s spec. -/
theorem leasehttp.leaseRoute (hServe : leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (H : http.HttpNet GF) (a : GoString) (pats : List GoString) (p : GoString) (h : Loc) (γl : GName)
    (hp : p = go!"/leases" ∨ p = go!"/leases/internal") (hP : leasehttp.leaseProtoOk (H.proto a)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp -∗
      leasehttp.leaseHandlerOk h γl -∗
      http.handlerFor H a (levelTok 0) pats p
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
  iapply (hServe H a γl h wi r R γk rd Hr.1 hlp hP) $$ Hpkg Hh Hra Hreq Hb Hw Hhd %Hfl Hlt

theorem EtcdServer.LeaseHandler.wp_proof
    (hNew : leasehttp.NewHandler.spec (GF := GF) (hG := hG))
    (hAwc : EtcdServer.ApplyWaitCommit.spec (GF := GF) (hG := hG))
    (hServe : leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseHandler.spec (GF := GF) (hG := hG) := by
  intro _ s on E γr γl
  wp_start as ⟨#Hlr, #Hpool, #Hsrv⟩
  have Hth : threadBound GF ≤ 2 ^ 30 - 1 := ThreadBoundLe.le_of (2 ^ 29) (by decide)
  ihave #Hpkgl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp $$ []
  · iPkgInit
  iunfold srvLessorRd at Hlr
  icases Hlr with ⟨%lp, #Hla, #Hinv⟩
  wp_auto
  ihave #Hwc : leasehttp.waitchOk (GF := GF)
      (methods (go.GoType.PointerType EtcdServer.ty) go!"ApplyWaitCommit" #s) $$ []
  · iunfold leasehttp.waitchOk
    iintro !> %Φ' !> - HΦ'
    wp_apply (hAwc s on E γr) as %ch ⟨%d, %Q, -, #Hb, -⟩
    · iexact Hsrv
    iapply HΦ'
    iexists Q
    iexact Hb
  wp_apply (hNew lp γl _) as %h #Hh
  · iframe #
    ipureintro; exact Hth
  iapply HΦ
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ h
  iintro !> %H %a %pats %hP
  isplitl
  · iapply (leasehttp.leaseRoute hServe H a pats _ h γl (Or.inl rfl) hP) $$ Hpkgl Hh
  · iapply (leasehttp.leaseRoute hServe H a pats _ h γl (Or.inr rfl) hP) $$ Hpkgl Hh

end proof

end EtcdGrove
end Perennial
