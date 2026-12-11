/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__waitLeaseAckWindow.lean` (lease timing
S5 stage B, #90, 2026-12-06; the first slice, safety): `δ` and a timer at `ReqTimeout`, then a loop
over `leaseClaimMine` and `leaseConf` (`LeasePrimaryOps`): a nil confirmation returns, else
`time.Since(conf.at)` against `δ` (a clock read, `time.Since.atomicSpec`; S8b, pg51), else a `select` over the confirmation's close-once `done`
(`lease.once_recvAu`), the caller's context's `Done()` (then its `Err()`, `leaseCtx_wp_Err`), the timer
and `s.stopping`; the deferred `Stop` of the timer. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeaseAckWindow
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeaseLocalAckWindow
public import Spec.time.SinceAtomic
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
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
/-- A return from the loop: the deferred `timer.Stop()`, then the postcondition (`IH`, the context). -/
local macro "ack_ret" : tactic => `(tactic| (
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  wp_apply time.Timer.wp_Stop t $$ [] as %b -
  · ileft; iexists tch, γt; iexact Ht
  (try wp_auto)
  iapply HΦ
  iexact IH))

set_option hygiene false in
/-- The loop's `select` (the confirmation's `done`, the context's `Done()`, the timer, `s.stopping`). -/
local macro "ack_select" : tactic => `(tactic| (
  wp_apply (lc := 2) HDone as %chD %γD #HcD
  (try wp_auto)
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-conf.done`: a newer confirmation; again
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, cf.done', γoc
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hoch
    iapply lease.once_recvAu γoc γo _ $$ Hoci
    iintro %u
    (try wp_auto)
    wp_for_post
    unfold named
    iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-ctx.Done()`: `ctx.Err()`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chD, γD
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply context.isContextDone_is_chan $$ HcD
    iapply context.isContextDone_receive _ _ _ _ $$ HcD
    iintro -
    (try wp_auto)
    wp_apply (leaseCtx_wp_Err w ctx cd) $$ [IH] as %err IH
    · iexact IH
    ack_ret
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the timer: `ErrNotPrimary`
    simp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htbag
    ihave Hlcs : iprop(£ 1 ∗ £ 1) $$ [Hlc1 Hlc2]
    · iframe Hlc1 Hlc2
    iapply bag_recv_au $$ Hlcs Htbag
    inext
    iintro %tm0 -
    ack_ret
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `s.stopping`: `ErrStopped`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.stopping, γst
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownStopChan_is_chan $$ Hstc
    iapply stop_chan_receive _ _ _ _ _ $$ Hstc
    iintro ⟨-, -⟩
    ack_ret
  iapply BigAndL.bigAndL_nil.2
  itrivial))

set_option maxHeartbeats 4000000 in
theorem EtcdServer.waitLeaseAckWindow.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hW : config.ServerConfig.LeaseLocalAckWindow.spec (GF := GF) (hG := hG))
    (hSince : time.Since.atomicSpec (GF := GF) (hG := hG)) :
    EtcdServer.waitLeaseAckWindow.spec (GF := GF) (hG := hG) := by
  intro s E γr et tm w ctx cd claim au
  wp_start as ⟨#Hr, #Het, #Htm, Hctx⟩
  ihave ⟨#Hci, #Hcf⟩ := isServerReadM_leasePrimary _ _ _ _ $$ Hr
  ihave #Hci' := Hci
  iunfold srvLeaseClaimInv at Hci'
  icases Hci' with ⟨-, -, %x, #Hx, -⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hstf, #Hstc, -⟩
  iunfold stopChan at Hstc
  icases Hstc with ⟨%γst, #Hstc⟩
  ihave ⟨Hctx, #Hde⟩ := leaseCtx_doneErr w ctx cd $$ Hctx
  ihave #Hde' := Hde
  iunfold v3rpc.ctxDoneErr at Hde'
  iNamed Hde'
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  -- the error variables: `lease.ErrNotPrimary` (the lessor's package's), `ErrStopped`
  ihave #Plp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plp
  icases Hli with ⟨-, -, -, -, -, -, -, -, -, -, #Hnp, -⟩
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnp
  icases Hnp with ⟨%eNP, #HeNP, -⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, -, ⟨-, -, #HStop, -⟩⟩, -⟩
  ihave ⟨%eStop, #HeStop, -⟩ := errVarLeaf_get _ $$ HStop
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (hW (structFieldRef EtcdServer go!"Cfg" s) x) as %δ -
  · iframe #
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply time.wp_NewTimer as %t %tch %γt #Ht
  ihave #Ht' := Ht
  iunfold time.isTimer at Ht'
  icases Ht' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
  (try wp_auto)
  ihave IH : iprop(leaseCtx w ctx cd) $$ [Hctx]
  · iexact Hctx
  wp_for
  (try wp_auto)
  wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %m -
  · iframe #
  (try wp_auto)
  -- `if s.leaseClaimMine.Load() != claim`: `ErrNotPrimary` (not this member's claim any more)
  wp_if_destruct
  all_goals first | (ack_ret; done) | skip
  wp_apply (srvLeaseConf_wp_load γr.kv s) $$ [] as %pc Hpc
  · iframe #
  (try wp_auto)
  icases Hpc with (%Hnil | ⟨%cf, %γo, #Hcfp, #Hor, -⟩)
  · subst Hnil
    ack_ret
  ihave ⟨Hcf2, %Hcfnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hcfp
  iStructNamed Hcf2
  (try wp_auto)
  iunfold lease.onceRecv at Hor
  icases Hor with ⟨%γoc, #Hoch, #Hoci⟩
  -- `if conf.claim == claim && time.Since(conf.at) <= delta { return nil }`, then the `select`
  -- `if conf == nil`: it is not (`Hcfnn`)
  rw [decide_eq_false Hcfnn]
  (try wp_auto)
  by_cases hc : cf.claim' = claim
  · rw [decide_eq_true hc]
    (try wp_auto)
    imod machineClockLb_min with #Hmclk
    -- (#90 S8b, pg51) `time.Since` as a clock read (`time.Since.atomicSpec`), nothing kept at the read yet
    wp_apply (hSince _ _ (fun _ _ => iprop(True))) $$ [$Ptime $Hmclk] as %d -
    · iapply Clock.readAU_true
    (try wp_auto)
    wp_if_destruct <;> first | ack_ret | ack_select
  · rw [decide_eq_false hc]
    (try wp_auto)
    ack_select

end proof

end EtcdGrove
end Perennial
