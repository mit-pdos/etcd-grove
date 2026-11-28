/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/read/Read__LinearizableReadNotify.lean`.
Lean-first (no Rocq counterpart); the request path's unit 4a.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.Read__LinearizableReadNotify
public import Spec.context.ErrDone

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.requestid.FromContext
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Logger__Debug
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
/-- (etcd#21401) After the notifier's close: the context's request id, the debug log through the
server's logger (the caller's `LN`), then `return nc.err`. -/
local macro "lrn_log" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hFromCtx ctx reqIdRes (fun _ h => h) $$ [] as %x -
  · iframe #
  (try wp_auto)
  wp_apply hZU as %f1 -
  (try wp_auto)
  wp_apply hZU as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fs ⟨-, -⟩
  (try wp_auto)
  wp_apply HLgr $$ [HLN] as %lg ⟨#Hlgz, HLN⟩
  · iexact HLN
  wp_apply hD lg _ _ $$ []
  · iframe #
  (try wp_auto)))

set_option hygiene false in
/-- The notifier's case of the final `select`: its close tells `notified`. -/
local macro "notify_nc_clause" : tactic => `(tactic| (
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownBroadcastChan_is_chan $$ Hbc
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
  iintro ⟨#HQ, -⟩
  iunfold notified at HQ
  icases HQ with ⟨%err, #He, #HerrE, #HrE, #Hor, %rid, #Hrid⟩
  icases Hor with (%Hne | #Hfz)
  · lrn_log
    iapply HΦ; iunfold readReader; iframe Hrr HLN HerrE HrE; iintro %h; exact absurd h Hne
  · imod read_frozenOk_readIndexOk γn γr c $$ Hfz Hlb with #Hok
    imod read_frozenOk_served γn γr c k g $$ Hfz Hlb Hidx with #Hsv
    lrn_log
    iapply HΦ; iunfold readReader; iframe Hrr HLN HerrE HrE; iintro -; iframe Hok Hsv))

set_option hygiene false in
/-- The server's `Done()` case of the final `select`: `ErrStopped`. -/
local macro "notify_done_clause" : tactic => `(tactic| (
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chS, γS
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownBroadcastChan_is_chan $$ HchS
  iapply broadcast_chan_receive _ _ _ _ _ $$ HchS
  iintro ⟨-, -⟩
  ihave ⟨%eS, #HeS, #HaS⟩ := errVarLeaf_get _ $$ HStop
  wp_auto
  iapply HΦ; iunfold readReader; iframe Hrr HLN HaS
  isplitr
  · iunfold readErrIs; iright; iright; ileft; iexact HeS
  iintro %h; cases h))

theorem read.Read.LinearizableReadNotify.wp_proof
    (hED : context.ErrDone.spec (GF := GF) (hG := hG))
    (hFromCtx : requestid.FromContext.spec (GF := GF) (hG := hG))
    (hZU : zap.Uint64.spec (GF := GF) (hG := hG))
    (hD : zap.Logger.Debug.spec (GF := GF) (hG := hG)) :
    read.Read.LinearizableReadNotify.spec (GF := GF) (hG := hG) := by
  intro r γr LN ctx cd c g Q F
  wp_start as ⟨#Hpre, #Hctx, #HridOk, #Hc, Hrr, HLN, #HsQ, #HdQ⟩
  iunfold context.reqIdOk at HridOk
  iunfold isReadPre at Hpre
  icases Hpre with ⟨%srv, %wc, %γw, #Hsf, #Hdone, #HlgS, #Hwcf, #Hbag, #Hinv⟩
  ihave #Preq : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.requestid $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold readReader at Hrr
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply sync.RWMutex.wp_RLock (readMuAddr r) (readMuP r γr) $$ [Hrr] as ⟨Hrl, HP⟩
  · iframe #; iexact Hrr
  iunfold readMuP at HP
  icases HP with ⟨%nc, %γn, Hpt, Hg⟩
  wp_auto_lc 3
  imod read_need_deposit γr _ nc γn c g Q F $$ Hinv Hlc1 Hg Hc HsQ HdQ with ⟨Hg, #Hnis, #Hlb, %k, #Hidx⟩
  wp_apply sync.RWMutex.wp_RUnlock (readMuAddr r) (readMuP r γr) $$ [Hrl Hpt Hg] as Hrr
  · iframe #; iframe Hrl; iunfold readMuP; iexists nc, γn; iframe Hpt Hg
  wp_join iprop(r_ptr ↦ r ∗ ctx_ptr ↦ GoInterface.ok ctx ∗ nc_ptr ↦ nc ∗
      sync.ownRWMutex (readMuAddr r) (readMuP r γr)) at next with [r ctx nc Hrr Hlc2 Hlc3]
    as ⟨r, ctx, nc, Hrr⟩
  · wp_apply_core chan.wp_select_nonblocking
    isplit
    · iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.nonblockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, wc, γw, ()
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · iapply is_bag_is_chan $$ Hbag
        iapply blocking_send_implies_nonblocking
        iapply bag_send_au γw wc _ () _ $$ [$Hlc2 $Hlc3] Hbag []
        · itrivial
        inext
        wp_auto
        wp_join_done
      · iapply BigAndL.bigAndL_nil.2; itrivial
    · wp_auto
      wp_join_done
  iunfold notifierIs at Hnis
  icases Hnis with ⟨%ch, #Hcf, #Hbc⟩
  iunfold bcastChan at Hbc
  icases Hbc with ⟨%γc, #Hbc⟩
  iunfold srvDoneOk at Hdone
  icases Hdone with ⟨%si, %Hsi, #HD⟩
  subst Hsi
  iunfold readSrvLogger at HlgS
  icases HlgS with ⟨%si', %Hsi', #HLgr⟩
  simp only [GoInterface.ok.injEq] at Hsi'
  subst Hsi'
  iunfold srvChanOk at HD
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, -, #HStop, -, -, -, #HCan, #HDE⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  iunfold mvcc.txnCtx at Hctx
  icases Hctx with (#Hnil | #Hcctx)
  · -- a context whose `Done()` is `nil`: never done
    iunfold mvcc.doneNil at Hnil
    wp_apply Hnil
    wp_apply HD as %chS #HchS
    icases HchS with ⟨%QS, #HchS⟩
    iunfold bcastChan at HchS
    icases HchS with ⟨%γS, #HchS⟩
    wp_apply_core chan.wp_select_blocking_nil
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft; notify_nc_clause
    iapply BigAndL.bigAndL_cons.2
    isplit
    · iright; iapply chan.nilClausePre_recv Unit _ _ rfl
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft; notify_done_clause
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · ihave #Hcctx' := Hcctx
    iNamed Hcctx'
    wp_apply HDone as %chD %γD #HcD
    wp_apply HD as %chS #HchS
    icases HchS with ⟨%QS, #HchS⟩
    iunfold bcastChan at HchS
    icases HchS with ⟨%γS, #HchS⟩
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · notify_nc_clause
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- the context done: its error
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chD, γD
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply context.isContextDone_is_chan $$ HcD
      iapply context.isContextDone_receive _ _ _ _ $$ HcD
      iintro ⟨#HPD, #HCC⟩
      wp_auto
      wp_apply hED ctx cd $$ [HCC] as %cerr ⟨%Htyped, #Hcv⟩
      · iframe #
      cases cerr with
      | nil => exact absurd Htyped (by simp [context.isTypedErr])
      | ok ce =>
        icases Hcv with (#Hcv | #Hcv)
        · ihave #Ha := errVar_applyErrIs _ (GoInterface.ok ce) $$ HCan
          ihave #Ha' : applyErrIs (GF := GF) (GoInterface.ok ce) $$ []
          · iapply Ha; iexists ce; iframe Hcv; ipureintro; rfl
          ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
          · iPkgInit
          iapply HΦ; iunfold readReader; iframe Hrr HLN Ha'
          isplitr
          · iunfold readErrIs; iright; ileft
            iapply context.isCtxErr_of_Canceled $$ Pctx Hcv
          iintro %h; cases h
        · icases HDE with ⟨%eD, #HeD, %HDl, #HDm⟩
          icombine Hcv HeD gives %Hce
          cases Hce
          obtain ⟨hl, hIs, hty, hkey, hG, hF⟩ := HDl
          -- (errors-is-deadline) `DeadlineExceeded`'s value is `deadlineExceededError{}`
          ihave #PctxD : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
          · iPkgInit
          ihave %HdeD := deadlineExceeded_deTypedErr _ $$ PctxD HeD
          ihave #Ha := applyErrIs_valLeaf _ hl hIs hty hkey hG hF HdeD $$ HDm
          ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
          · iPkgInit
          iapply HΦ; iunfold readReader; iframe Hrr HLN Ha
          isplitr
          · iunfold readErrIs; iright; ileft
            iapply context.isCtxErr_of_DeadlineExceeded $$ Pctx HeD
          iintro %h; cases h
    iapply BigAndL.bigAndL_cons.2
    isplit
    · notify_done_clause
    iapply BigAndL.bigAndL_nil.2
    itrivial

end proof

end EtcdGrove
end Perennial
