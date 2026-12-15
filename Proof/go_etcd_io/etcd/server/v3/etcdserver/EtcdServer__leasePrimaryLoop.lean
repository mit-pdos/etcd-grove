/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leasePrimaryLoop.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): a ticker at `δ/2` (positive at a covered
configuration: `config.leaseDelta_half_pos`, from `srvLeaseClaimInv`'s `leaseExtOk`), then a loop
waiting on the ticker, the wake-up channel (`kick_recv_au`) or `s.stopping` (the return, with the
deferred `Stop`), then `confirmLeaseClaim` at a claim of this member's, else `claimLeasePrimary` at the
leader. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leasePrimaryLoop
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__confirmLeaseClaim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__claimLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCall
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeaseLocalAckWindow
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas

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

set_option hygiene false in
/-- At a claim of this member's: `confirmLeaseClaim`, then `continue`. -/
local macro "tail_confirm" : tactic => `(tactic| (
  wp_apply (hCf s E γr et tm m _) $$ [Hrrd] as Hrrd
  · iframe #; iframe Hrrd
  (try wp_auto)
  wp_for_post
  (try unfold named)
  iframe))

set_option hygiene false in
/-- Else: `claimLeasePrimary` at the leader; then again. -/
local macro "tail_claim" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (hL ρ.raft.raft.cl s id) $$ [] as %b #Hseen
  · iframe #
  cases b
  · (try wp_auto)
    wp_for_post
    (try unfold named)
    iframe
  · (try wp_auto)
    wp_apply (hCl s E ρ γr id) $$ [Hltr HRD Hlgr] as ⟨Hltr, HRD, Hlgr⟩
    · iframe #; iframe Hltr HRD Hlgr
      iintro !> %hn
      iapply Hseen; ipureintro; exact ⟨rfl, hn⟩
    (try wp_auto)
    wp_for_post
    (try unfold named)
    iframe))

set_option hygiene false in
/-- The loop's body after the `select`: `if mine := s.leaseClaimMine.Load(); mine != 0`. -/
local macro "loop_tail" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %m -
  · iframe #
  (try wp_auto)
  wp_if_destruct <;> first | tail_confirm | tail_claim))

set_option maxHeartbeats 4000000 in
theorem EtcdServer.leasePrimaryLoop.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hW : config.ServerConfig.LeaseLocalAckWindow.spec (GF := GF) (hG := hG))
    (hCf : EtcdServer.confirmLeaseClaim.spec (GF := GF) (hG := hG))
    (hCl : EtcdServer.claimLeasePrimary.spec (GF := GF) (hG := hG))
    (hL : EtcdServer.isLeader.specAt (GF := GF) (hG := hG)) :
    EtcdServer.leasePrimaryLoop.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr id
  wp_start as ⟨#Hq, #Hr, #Hmid, #Hlead, Hrrd, Hltr, HRD, #Hidc, Hlgr, Htt⟩
  ihave ⟨#Hci, #Hcf⟩ := isServerReadM_leasePrimary _ _ _ _ $$ Hr
  ihave ⟨%et, %tm, #Het, #Htm⟩ := isServerReqM_cfgTicks _ _ _ _ $$ Hq
  ihave #Hci' := Hci
  iunfold srvLeaseClaimInv at Hci'
  icases Hci' with ⟨-, -, %x, #Hx, %Hext⟩
  ihave #Hcf' := Hcf
  iunfold srvLeaseConfInv at Hcf'
  icases Hcf' with ⟨-, %kc, %γk, #Hkc, #Hkch, #Hkinv⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hstf, #Hstc, -⟩
  iunfold stopChan at Hstc
  icases Hstc with ⟨%γst, #Hstc⟩
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (hW (structFieldRef EtcdServer go!"Cfg" s) x) as %δ %Hδall
  · iframe #
  obtain ⟨Hδ, -⟩ := Hδall
  (try wp_auto)
  wp_apply time.wp_NewTicker as %t %tch %γt #Ht
  · iframe #
    ipureintro
    have h := config.leaseDelta_half_pos x Hext.1
    subst Hδ
    word
  ihave #Ht' := Ht
  iunfold time.isTicker at Ht'
  icases Ht' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
  (try wp_auto)
  ihave IH : iprop(srvReadReader s γr ∗ srvLeadTimeReader s ∗ E.RD ∗ srvLgReader s) $$ [Hrrd Hltr HRD Hlgr]
  · iframe
  -- `wp_for`'s own `wp_auto` would take the steps the select's credits come from
  wp_for_core
  first
    | wp_auto_lc 2
    | (wp_auto_lc 1; irename Hlc1 => HlcA; cleanup_bool_decide; wp_auto_lc 1;
       irename Hlc1 => Hlc2; irename HlcA => Hlc1)
  (try cleanup_bool_decide)
  (try wp_auto)
  icases IH with ⟨Hrrd, Hltr, HRD, Hlgr⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- a tick
    simp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htbag
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htbag
    inext
    iintro %tm0 -
    loop_tail
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- a wake-up
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, kc, γk
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hkch
    iapply kick_recv_au γk _ $$ Hkinv
    loop_tail
  iapply BigAndL.bigAndL_singleton.2
  -- `s.stopping`: the deferred `Stop`, the return
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.stopping, γst
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownStopChan_is_chan $$ Hstc
  iapply stop_chan_receive _ _ _ _ _ $$ Hstc
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  wp_apply time.Ticker.wp_Stop t $$ []
  · iexists tch, γt; iunfold time.isTicker; iframe #
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
