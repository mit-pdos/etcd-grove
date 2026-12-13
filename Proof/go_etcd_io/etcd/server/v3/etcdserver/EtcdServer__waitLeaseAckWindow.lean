/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__waitLeaseAckWindow.lean` (lease timing
S5 stage B, #90, 2026-12-06; the first slice, safety): `δ` and a timer at `ReqTimeout`, then a loop
over `leaseClaimMine` and `leaseConf` (`LeasePrimaryOps`): a nil confirmation returns, else
`time.Since(conf.at)` against `δ` (a clock read, `time.Since.atomicSpec`; S8b, pg51), else a `select` over the confirmation's close-once `done`
(`lease.once_recvAu`), the caller's context's `Done()` (then its `Err()`, `leaseCtx_wp_Err`), the timer
and `s.stopping`; the deferred `Stop` of the timer. Lean-first. (#90 S8b, pg52) The `nil` return: the
confirmation's guarded stamp and anchor (`srvLeaseConf_wp_load`), the `Since` reading past the caller's `τ0`
(`lease.realTimeLbX_readAU`), the two readings within the drift bound (`lease.xAnchor_pairOk`) and the
configuration's `δ(1+ρ) ≤ D(1−ρ)` at the cluster's `D` (`srvLeaseClaimInv`'s tie): `ackWindow_bound`. Every
other return is a non-nil error (the context's `Err()` after its `Done()`: `leaseCtx_wp_ErrDone`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeaseAckWindow
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeaseLocalAckWindow
public import Spec.time.SinceAtomic
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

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

/-- (#90 S8b, pg52) **The window's bound**: a confirmation's `at` read at `(monoA, nA)` (`startNano` `sS`), a
later `Since(at)` reading `(mono, τ')` at most `δ`, both in `(0, 2^62)` and within the drift bound
(`clockPairOk`), and `δ(1+ρ) ≤ D(1−ρ)`: the reading's real time is within `D/(1+ρ)` of `nA`. -/
theorem ackWindow_bound {monoA mono sS d δ : w64} {nA τ' : Nat} {D : Int}
    (hs : 0 ≤ sint.Z sS)
    (hA : 0 < sint.Z monoA ∧ sint.Z monoA < 2 ^ 62) (hm : 0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62)
    (hd : d = time.subMonoOf (time.nanoOf mono - sS) (monoA - sS))
    (hle : sint.Z d ≤ sint.Z δ) (hδ0 : 0 ≤ sint.Z δ)
    (hδ : ((sint.Z δ : Int) : Rat) * (1 + Clock.rho) ≤ (D : Rat) * (1 - Clock.rho))
    (hp : Clock.clockPairOk (monoA, nA) (mono, τ')) :
    (τ' : Rat) ≤ (nA : Rat) + (D : Rat) / (1 + Clock.rho) := by
  rw [Clock.nanoOf_pos hm.1] at hd
  have ht : sint.Z (mono - sS) = sint.Z mono - sint.Z sS := Clock.sint_sub_pos hm.1 hs
  have hu : sint.Z (monoA - sS) = sint.Z monoA - sint.Z sS := Clock.sint_sub_pos hA.1 hs
  have hz := Clock.sint_sub (mono - sS) (monoA - sS)
  have hb := Clock.sint_bounds (mono - sS - (monoA - sS))
  have hdv : sint.Z d = sint.Z mono - sint.Z monoA := by
    subst hd
    unfold time.subMonoOf
    split
    · omega
    · split
      · omega
      · omega
  have hdq : ((sint.Z mono - sint.Z monoA : Int) : Rat) ≤ ((sint.Z δ : Int) : Rat) := by
    exact_mod_cast (by omega : sint.Z mono - sint.Z monoA ≤ sint.Z δ)
  have hδq : (0 : Rat) ≤ ((sint.Z δ : Int) : Rat) := by exact_mod_cast hδ0
  unfold Clock.clockPairOk Clock.driftOk at hp
  try simp only at hp
  rcases hp with ⟨-, h1, -⟩ | ⟨hτ, -⟩
  · unfold Clock.rho at h1 hδ ⊢
    grind
  · have hq : (τ' : Rat) ≤ (nA : Rat) := by exact_mod_cast hτ
    unfold Clock.rho at hδ ⊢
    grind

set_option hygiene false in
/-- A return from the loop: the deferred `timer.Stop()`. -/
local macro "ack_stop" : tactic => `(tactic| (
  (try wp_auto)
  wp_for_post
  (try wp_auto)
  wp_apply time.Timer.wp_Stop t $$ [] as %b -
  · ileft; iexists tch, γt; iexact Ht
  (try wp_auto)))

set_option hygiene false in
/-- A return of a non-nil error from the loop: the deferred `timer.Stop()`, then the postcondition (`IH`, the
context; the nil arm vacuous: a package error, or the context's `Err()` after `Done()`, `hne`). -/
local macro "ack_ret" : tactic => `(tactic| (
  ack_stop
  iapply HΦ
  iframe IH
  iintro %hn
  iexfalso
  ipureintro
  first | (cases hn; done) | exact hne hn))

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
    iintro ⟨-, Hcl⟩
    (try wp_auto)
    wp_apply (leaseCtx_wp_ErrDone w ctx cd) $$ [IH Hcl] as %err ⟨%hne, IH⟩
    · iframe IH Hcl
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
  intro s E γr et tm w ctx cd claim oτ0 au
  wp_start as ⟨#Hr, #Het, #Htm, Hctx, #Hτ0⟩
  ihave ⟨#Hci, #Hcf⟩ := isServerReadM_leasePrimary _ _ _ _ $$ Hr
  ihave #Hci' := Hci
  iunfold srvLeaseClaimInv at Hci'
  icases Hci' with ⟨-, -, %x, #Hx, %HxD⟩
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
  -- (#90 S8b, pg52) `startNano`, not negative
  ihave ⟨%s0, %mono0, #Hs0, -, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Ptime
  have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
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
  wp_apply (hW (structFieldRef EtcdServer go!"Cfg" s) x) as %δ %Hδ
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
  icases Hpc with (%Hnil | ⟨%cf, %γo, #Hcfp, #Hor, Hst⟩)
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
    -- (#90 S8b, pg51, pg52) `time.Since` as a clock read (`time.Since.atomicSpec`): the reading `(mono, τ')`, a
    -- reading of this boot past the caller's `τ0` (`realTimeLbX_readAU`)
    wp_apply (hSince _ _ (fun τ' mono => iprop(⌜∀ τ0 : Nat, oτ0 = some τ0 → ((τ0 : Nat) : Rat) ≤ (τ' : Rat)⌝ ∗
        Clock.bootReading (GF := GF) (hG := hG) (mono, τ') ∗ realTimeLb (G := hG.goose_globalGS) τ')))
        $$ [$Ptime $Hmclk] as %d ⟨%mono, %sS, %τ', ⟨%Hτ', #Hb, #Hτ⟩, -, -, #HsS, %Hd⟩
    · iapply Clock.readAU_reading
      iapply (lease.realTimeLbX_readAU (GF := GF) oτ0 _)
      iexact Hτ0
    (try wp_auto)
    wp_if_destruct
    · -- `return nil`: the confirmation's stamp, its `at` within `D/(1+ρ)` of the reading
      have hle : sint.Z d ≤ sint.Z δ := by simpa using Hif
      ack_stop
      iapply HΦ
      iframe IH
      iintro %_ %hrev %hS3 %hcl
      ihave Hs := Hst $$ %hrev
      ihave ⟨%τc, #Hstamp, #Hanc⟩ : iprop(∃ τc : Rat, stampOkK (GF := GF) γr.kv cf.claim' τc ∗
          lease.xAnchorAt cf.at' τc) $$ [Hs]
      · iapply Hs; ipureintro; rw [hc]; exact hcl
      iexists τc
      isplitr
      · rw [← hc]; iexact Hstamp
      iintro %τ0 %hτ0
      iunfold lease.xAnchorAt at Hanc
      icases Hanc with ⟨%monoA, %sA, %nA, %hτc, #HxA, #HsA, %hAt⟩
      icombine HsA HsS gives %HssA
      icombine Hs0 HsS gives %Hss0
      ihave #Hxy : lease.xAnchor (GF := GF) (mono, τ') $$ []
      · iunfold lease.xAnchor
        iexists inferInstance, inferInstance, inferInstance
        isplit
        · iexact Hb
        · iexact Hτ
      ihave %HmA := lease.xAnchor_mono_lt (monoA, nA) $$ HxA
      ihave %Hmy := lease.xAnchor_mono_lt (mono, τ') $$ Hxy
      ihave %Hpair := lease.xAnchor_pairOk (monoA, nA) (mono, τ') $$ [HxA Hxy]
      · isplitl []
        · iexact HxA
        · iexact Hxy
      ipureintro
      obtain ⟨-, -, hδ0, -, hδ⟩ := Hδ
      rw [HxD.2] at hδ
      have hhm : cf.at'.hasMono = true := (hAt.2 hS3).1
      have hss : sA = sS := HssA
      have hs : 0 ≤ sint.Z sS := by rw [← Hss0]; exact hs0
      have hd : d = time.subMonoOf (time.nanoOf mono - sS) (monoA - sS) := by
        rw [Hd hhm, hAt.1 hhm, hss]
      have hb := ackWindow_bound hs (HmA hS3) (Hmy hS3) hd hle hδ0 hδ (Hpair hS3)
      rw [hτc]
      exact Rat.le_trans (Hτ' τ0 hτ0) hb
    · ack_select
  · rw [decide_eq_false hc]
    (try wp_auto)
    ack_select

end proof

end EtcdGrove
end Perennial
