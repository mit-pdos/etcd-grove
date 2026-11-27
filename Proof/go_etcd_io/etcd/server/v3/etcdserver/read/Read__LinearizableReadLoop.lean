/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/read/Read__LinearizableReadLoop.lean`.
Lean-first (no Rocq counterpart); the request path's unit 4a.

(pr-nocrash/etcd-22242) etcd-io/etcd#22242: the loop no longer logs its slow traces itself
(`trace.LogAllStepsIfLong(100ms)`), it hands a trace that took longer than `slowReadLoopThreshold`
to a goroutine of its own over `traceC := make(chan *traceutil.Trace, 1)`, with a non-blocking send
(the trace dropped, `droppedReadLoopTraces.Inc()`, when the goroutine is behind), and closes
`traceC` when it returns (`defer close(traceC)`); the goroutine ranges over `traceC`, logging each
trace (`t.Log()`). `traceC` is a bag channel its one sender closes (`TraceChan.lean`): each trace
sent carries its `ownTrace`, and the loop's token (`traceChanTok`) rules out a send or a second
close after the close.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.Read__LinearizableReadLoop
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.Read__requestCurrentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.newNotifier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.notifier__notify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.isStopped
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__AddField
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Log
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.TraceChan
public import Spec.strconv.FormatUint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.read

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.read.Assumptions]

set_option hygiene false in
/-- A return: the deferred `close(traceC)`, by the token's holder. -/
local macro "close_ret" : tactic => `(tactic| (
  (try wp_auto)
  wp_bind (App (Val #(functions go.close _)) _)
  wp_apply_core chan.wp_close (V := Loc) ch γc $$ Hchc
  iintro -
  iapply traceChan_close_au $$ Htc Htok
  (try wp_auto)
  iapply HΦ
  itrivial))

set_option hygiene false in
/-- After the applied index reached `ci` (`Hai'`, `Hle'`): `nr.notify(nil)`, the trace handed to
the logging goroutine if the iteration was slow (dropped if the goroutine is behind), the next
iteration. -/
local macro "loop_tail" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hNotify nc γn γr GoInterface.nil $$ [Hown]
  · iframe #; iframe Hown
    isplitr
    · iapply readErrIs_nil
    iintro -
    iunfold frozenOk
    iexists n, ci, _, gs
    iframe Hfz Hlf Hai' Hwit
    ipureintro; constructor <;> word
  (try wp_auto)
  wp_apply hStep t false _ slice.nil $$ [Htrc] as Htrc
  · iframe Htrc; iapply traceutil.ownFields_nil
  (try wp_auto)
  wp_apply _root_.Perennial.time.wp_Since as %el -
  (try wp_auto)
  wp_if_destruct
  · wp_apply_core chan.wp_select_nonblocking
    isplit
    · iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.nonblockingClausePre]
        iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc, t
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · iexact Hchc
        unfold nonblockingSendAu
        isplit
        · iapply traceChan_nb_send_au $$ Htc Htok Htrc
          iintro Htok
          (try wp_auto)
          wp_for_post
          iframe
        · itrivial
      iapply BigAndL.bigAndL_nil.2
      itrivial
    · (try wp_auto)
      wp_apply HIncD
      (try wp_auto)
      wp_for_post
      iframe
  · (try wp_auto)
    wp_for_post
    iframe))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem read.Read.LinearizableReadLoop.wp_proof
    (hET : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hNN : read.newNotifier.spec (GF := GF) (hG := hG))
    (hRCI : read.Read.requestCurrentIndex.spec (GF := GF) (hG := hG))
    (hStopped : read.isStopped.spec (GF := GF) (hG := hG))
    (hNotify : read.notifier.notify.spec (GF := GF) (hG := hG))
    (hStep : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (hAdd : traceutil.Trace.AddField.spec (GF := GF) (hG := hG))
    (hFU : strconv.FormatUint.spec (GF := GF) (hG := hG))
    (hLog : traceutil.Trace.Log.spec (GF := GF) (hG := hG)) :
    read.Read.LinearizableReadLoop.spec (GF := GF) (hG := hG) := by
  intro r γr RQ LR NR F
  wp_start as ⟨#Hpre, HLR, #HNRu⟩
  ihave #Hpre' := Hpre
  iunfold isReadLoopPre at Hpre'
  icases Hpre' with ⟨%srv, %rf, %wc, %γw, #Hsf, #Hsrv, #Hrf, #Hraft, #Hwcf, #Hbag, #Hinv, #Hguard,
    #Hcci, #Hcomp, -⟩
  iunfold isReadServer at Hsrv
  icases Hsrv with ⟨-, %si, %Hsi, #HStopping, #HLC, -, #HLg, #HAI, #HAW, -, -⟩
  subst Hsi
  iunfold srvStopOk at HStopping
  iunfold srvChanOkR at HLC
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Ptu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, -, -, -, -, -, -, -, ⟨%cD, #HcD, #HcDs⟩⟩
  iunfold go_etcd_io.etcd.server.v3.storage.mvcc.counterSpec at HcDs
  icases HcDs with ⟨#HIncD, -⟩
  wp_apply wp_with_defer as %defer Hdefer
  (try wp_auto)
  wp_apply chan.wp_make2 (V := Loc) (W64 1) as %ch %γc ⟨#Hch, %_, Hoc⟩
  · ipureintro; decide
  ihave Hoc : ownChan γc Loc (.Buffered []) $$ Hoc
  imod (start_traceChan (fun v => traceutil.ownTrace v false) ch γc) $$ Hch Hoc
    with ⟨%γt, #Htc, Htok⟩
  ihave #Hchc := traceChan_is_chan γc γt ch _ $$ Htc
  (try wp_auto)
  -- `traceC` is only read from now on: the goroutine and the loop share it
  ipersist traceC
  -- `go func() { for t := range traceC { t.Log() } }()`
  wp_apply wp_fork
  · (try wp_auto)
    ihave Ht : (∃ x : Loc, "t" ∷ t_ptr ↦ x : IProp GF) $$ [t]
    · iexists _; iexact t
    wp_for Ht
    wp_bind (App (Val (chan.receive _)) (Val #ch))
    iapply (chan.wp_receive (V := Loc) ch γc) $$ Hchc
    iintro ⟨Hlc1, Hlc2, -, -⟩
    iapply traceChan_recv_au γc γt ch (fun v => traceutil.ownTrace v false) $$ [$Hlc1 $Hlc2] Htc
    inext
    isplit
    · iintro %v Hv
      (try wp_auto)
      wp_apply hLog v false $$ [Hv]
      · iframe #; iexact Hv
      (try wp_auto)
      wp_for_post
      iexists _
      iframe
    · (try wp_auto)
      wp_for_post
      itrivial
  (try wp_auto)
  wp_for
  wp_apply (lc := 3) HLC $$ [$HLR] as %lcn ⟨#Hlcn, HLR⟩
  wp_apply HStopping as %stc #Hstc
  ihave #Hlcnc := Hlcn
  ihave #Hstcc := Hstc
  iunfold bcastChan at Hlcnc
  iunfold stopChan at Hstcc
  icases Hlcnc with ⟨%γlc, #Hlcn'⟩
  icases Hstcc with ⟨%γst, #Hstc'⟩
  wp_apply_core chan.wp_select_blocking
  -- `<-leaderChangedNotifier`: continue
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, lcn, γlc
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hlcn'
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hlcn'
    iintro ⟨-, -⟩
    wp_auto
    wp_for_post
    iframe
  -- `<-r.waitC`: a client waits
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, wc, γw
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Hbag
    iapply bag_recv_au γw wc _ _ $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %u -
    wp_auto
    wp_apply _root_.Perennial.time.wp_Now as %start -
    (try wp_auto)
    wp_apply context.wp_Background
    wp_apply HLg $$ [$HLR] as %lg ⟨#Hlg, HLR⟩
    wp_apply hET context.backgroundCtxVal mvcc.neverCd none false lg _ slice.nil $$ []
      as %ctx' %t ⟨⟨%Ht, -⟩, Htrc, -⟩
    · iframe #
      isplitl []
      · iunfold mvcc.txnCtx
        ileft
        iunfold mvcc.doneNil
        iintro !> %Φ' !> - HΦ'
        iapply context.wp_background_Done $$ [] HΦ'
        itrivial
      isplitl []
      · iapply traceutil.ctxTraceIs_background
      isplitl []
      · simp only [traceutil.ownTraceOpt]; itrivial
      isplitl []
      · iapply traceutil.ownFields_nil
      iapply zapLoggerOk_orNil; iexact Hlg
    wp_apply hNN γr as %nc' ⟨%γn', #Hnis', Hown', Hauth', Hlist'⟩
    wp_apply sync.RWMutex.wp_Lock_guard (readMuAddr r) (readMuP r γr) $$ [] as ⟨Hwl, HP⟩
    · iframe #
    iunfold readMuP at HP
    icases HP with ⟨%nc, %γn, Hpt, Hg⟩
    wp_auto
    imod read_swap γr nc γn nc' γn' F $$ Hinv Hlc3 Hg Hnis' Hown' Hauth' Hlist'
      with ⟨Hg, Hown, %n, %gs, #Hfz, #Hcn, #Hlf, #Hregs⟩
    ihave #Hcomp' := Hcomp
    iunfold readCompose at Hcomp'
    ihave #HRA := Hcomp' $$ %gs Hregs
    wp_apply sync.RWMutex.wp_Unlock_guard (readMuAddr r) (readMuP r γr) $$ [Hwl Hpt Hg]
    · iframe #; iframe Hwl; iunfold readMuP; iexists nc', γn'; iframe Hpt Hg
    wp_apply hRCI r γr RQ LR NR lcn n (readQs gs) F $$ [HLR] as %ci %err ⟨HLR, #HaE, #HrE, Hci⟩
    · iframe #; iframe HLR
    wp_apply hStopped err $$ [] as %bst Hns
    · iframe #
    cases bst
    rotate_left
    · wp_auto
      wp_for_post
      close_ret
    cases err with
    | ok ei =>
      wp_auto
      wp_apply hNotify nc γn γr (GoInterface.ok ei) $$ [Hown Hns]
      · iframe #; iframe Hown
        isplitl [Hns]
        · iunfold readLoopErrIs at HrE
          icases HrE with (#H | #H)
          · iexact H
          · ihave %Hne := Hns $$ %(GoInterface.ok ei) %rfl H
            exact absurd rfl Hne
        iintro %h; cases h
      wp_for_post
      iframe
    | nil =>
    ihave ⟨%Hci', #Hwit⟩ := Hci $$ %rfl
    wp_auto
    wp_apply hStep t false _ slice.nil $$ [$Htrc] as Htrc
    · iapply traceutil.ownFields_nil
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fs1 ⟨Hfs1, -⟩
    (try wp_auto)
    wp_apply hAdd t false _ _ _ $$ [$Htrc $Hfs1] as ⟨Htrc, -⟩
    · ipureintro; exact traceutil.fieldsWf_cons_int _ _ _ (.uint64 _) _ traceutil.fieldsWf_nil
    (try wp_auto)
    wp_apply HAI as %ai #Hai
    wp_apply hFU $$ [] as %str -
    · iframe #; ipureintro; decide
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fs2 ⟨Hfs2, -⟩
    (try wp_auto)
    wp_apply hAdd t false _ _ _ $$ [$Htrc $Hfs2] as ⟨Htrc, -⟩
    · ipureintro; exact traceutil.fieldsWf_cons_string _ _ _ traceutil.fieldsWf_nil
    (try wp_auto)
    wp_if_destruct
    · wp_apply HAW $$ %ci as %awc ⟨%Qaw, #Hawc, #Hawq⟩
      wp_apply HStopping as %stc2 #Hstc2
      icases bcastOrClosed_receive _ _ $$ Hawc with ⟨%γaw, #Hawch, #Hawr⟩
      iunfold stopChan at Hstc2
      icases Hstc2 with ⟨%γst2, #Hstc2⟩
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, awc, γaw
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hawch
        iapply Hawr
        iintro #HQaw
        ihave #Hai' := Hawq $$ HQaw
        have Hle' : uint.Z ci ≤ uint.Z ci := Int.le_refl _
        loop_tail
      iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc2, γst2
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply ownStopChan_is_chan $$ Hstc2
        iapply stop_chan_receive _ _ _ _ _ $$ Hstc2
        iintro ⟨-, -⟩
        wp_auto
        wp_for_post
        close_ret
      iapply BigAndL.bigAndL_nil.2
      itrivial
    · ihave #Hai' := Hai
      loop_tail
  -- `<-r.server.Stopping()`: return
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownStopChan_is_chan $$ Hstc'
    iapply stop_chan_receive _ _ _ _ _ $$ Hstc'
    iintro ⟨-, -⟩
    wp_auto
    wp_for_post
    close_ret
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
