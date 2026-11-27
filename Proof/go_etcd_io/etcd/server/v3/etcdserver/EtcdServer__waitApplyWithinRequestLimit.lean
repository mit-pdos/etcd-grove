/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__waitApplyWithinRequestLimit.lean`:
`s.waitApplyWithinRequestLimit(timeout)` (`server.go`, added by etcd-io/etcd#22527), over its body:
`s.getCommittedIndex()`, then (above `maxNormalGap`) `time.NewTimer(timeout)` with its deferred `Stop`
and a `select` over `s.applyWait.Wait(ci - maxNormalGap)` (the read side's `isWaitTime`), the timer's
channel (Perennial's bag of times) and `s.stopping` (the server's stop channel), as
`waitAppliedIndex`'s proof.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitApplyWithinRequestLimit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getCommittedIndex
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Inv
public import Perennial.Proof.time.Link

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

theorem EtcdServer.waitApplyWithinRequestLimit.wp_proof
    (hGCI : EtcdServer.getCommittedIndex.spec (GF := GF) (hG := hG)) :
    EtcdServer.waitApplyWithinRequestLimit.spec (GF := GF) (hG := hG) := by
  intro on s d E γr
  wp_start as #Hrd
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCI, #Haw, #HisW, -, -, #Hstf,
    #Hstc, -⟩
  iunfold stopChan at Hstc
  icases Hstc with ⟨%γst, #Hstc⟩
  iunfold isWaitTime at HisW
  icases HisW with ⟨%wi, %Hwi, #HW, -⟩
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hGCI s γr none $$ [] as %ci ⟨-, -, -⟩
  · iframe #
    simp only [srvCommittedOwnOpt]
    itrivial
  (try wp_auto)
  wp_if_destruct
  · -- `ci <= maxNormalGap`: return at once
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_apply (lc := 2) time.wp_NewTimer as %tm %tch %γt #Htm
  ihave #Htm' := Htm
  iunfold time.isTimer at Htm'
  icases Htm' with ⟨#HtC, #HtI, #HtR, #Hbag⟩
  (try wp_auto)
  rw [Hwi]
  (try wp_auto)
  wp_apply HW $$ %_ as %awc ⟨%Qaw, #Hawc, -⟩
  (try wp_auto)
  ihave #Hawc' : (bcastOrClosed awc Qaw : IProp GF) $$ []
  · unfold bcastOrClosed bcastChan
    iunfold waitBcast at Hawc
    iexact Hawc
  icases bcastOrClosed_receive _ _ $$ Hawc' with ⟨%γaw, #Hawch, #Hawr⟩
  (try wp_auto)
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the applied index caught up
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, awc, γaw
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hawch
    iapply Hawr
    iintro -
    (try wp_auto)
    wp_apply time.Timer.wp_Stop $$ [] as %_ -
    · ileft; iexists tch, γt; iexact Htm
    (try wp_auto)
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the timeout
    simp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance,
      tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Hbag
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %t -
    (try wp_auto)
    wp_apply time.Timer.wp_Stop $$ [] as %_ -
    · ileft; iexists tch, γt; iexact Htm
    (try wp_auto)
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `s.stopping`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.stopping, γst
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownStopChan_is_chan $$ Hstc
    iapply stop_chan_receive _ _ _ _ _ $$ Hstc
    iintro ⟨-, -⟩
    (try wp_auto)
    wp_apply time.Timer.wp_Stop $$ [] as %_ -
    · ileft; iexists tch, γt; iexact Htm
    (try wp_auto)
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
