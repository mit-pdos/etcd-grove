/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__MoveLeader.lean`: `s.MoveLeader(ctx,
lead, transferee)` (`server.go:1309-1344`): the transferee's member (`s.cluster.Member`, a fresh clone or
`nil`), `ErrBadLeaderTransferee` for none or a learner; the log, the raft node's `TransferLeadership`,
then while `s.Lead() != transferee` a `select` over `ctx.Done()` (`ErrTimeoutLeaderTransfer`) and
`time.After(interval)` (ask again); the log, `nil`. Lean-first; #101 item 10 (2026-12-21).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MoveLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Lead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Member
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init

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

set_option maxHeartbeats 1600000 in
theorem EtcdServer.MoveLeader.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hMem : membership.RaftCluster.Member.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Lead.spec (GF := GF) (hG := hG))
    (hDur : zap.Duration.spec (GF := GF) (hG := hG)) :
    EtcdServer.MoveLeader.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr ctx cd lead transferee
  wp_start as ⟨#Hreq, #Hrd, Hlr, #Hctx⟩
  imod machineClockLb_min with #Hmclk
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hreq
  iunfold srvReqFieldsAtM at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, -, #Htm, -, -, -, -, #Hmid, #Hlead, #Hcl, -, #Hpeers,
    -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, -, -, #Hpuo⟩
  iunfold srvPeerUrlsOk at Hpuo
  icases Hpuo with ⟨%γn, #Hcd, -, -⟩
  iunfold srvClusterDir at Hcd
  icases Hcd with ⟨%Ucl, #Hrc, -⟩
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgok, -, -, -, -, -, -, -, -, -, -, -, -, -,
    #Hlck, -⟩
  -- raft's `TransferLeadership`, called on the node the embedded configuration holds
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, ⟨%nd, %ni, #Hnd, %Hni, -, #HTL⟩, -⟩
  subst Hni
  ihave #HLI : srvLeadInv (GF := GF) s $$ []
  · iunfold srvAtomicU64 at Hlead; iunfold srvLeadInv; iexact Hlead
  ihave #Pmb : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  -- the two error variables (`etcdserver/errors`' package facts)
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Herr
  icases Hei with ⟨-, #Hev, -⟩
  ihave #NBad := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrBadLeaderTransferee)
    (m := go!"etcdserver: bad leader transferee")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ Hev
  ihave #LBad := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NBad
  ihave ⟨%eBad, #HeBad, #HaBad⟩ := errVarLeaf_get _ $$ LBad
  ihave #NTo := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutLeaderTransfer)
    (m := go!"etcdserver: request timed out, leader transfer took too long")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ Hev
  ihave #LTo := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NTo
  ihave ⟨%eTo, #HeTo, #HaTo⟩ := errVarLeaf_get _ $$ LTo
  -- the context's `Done()`: `nil` (never done), or a context's Done channel
  ihave #HDone : iprop({{ True }} (App (Val #(methods ctx.ty go!"Done" ctx.v)) (Val #()))
      {{ (ch : GoChan), RET #ch; ⌜ch = chan.nil⌝ ∨ ∃ γch : ChanNames,
          context.isContextDone cd ch γch }}) $$ []
  · ihave #Hctx' := Hctx
    iunfold mvcc.txnCtx at Hctx'
    icases Hctx' with (#Hdn | #Hic)
    · iunfold mvcc.doneNil at Hdn
      iintro !> %Φ - HΦ'
      wp_apply Hdn $$ []
      iapply HΦ'
      ileft; ipureintro; rfl
    · ihave #Hde := v3rpc.ctxDoneErr_of_isContext ctx cd $$ Hic
      iunfold v3rpc.ctxDoneErr at Hde
      iNamed Hde
      iintro !> %Φ - HΦ'
      wp_apply HDone as %ch %γch #Hch
      iapply HΦ'
      iright; iexists γch; iexact Hch
  ihave #Hnctx : nodeCtx ctx cd $$ []
  · iapply txnCtx_nodeCtx $$ Hctx
  wp_auto
  -- `member := s.cluster.Member(types.ID(transferee))`
  wp_apply (membership.RaftCluster.Member.spec_static hMem rv.cluster Ucl transferee) $$ []
    as %l0 Hl0
  · iframe #
  (try wp_auto)
  icases Hl0 with (%Hnull | ⟨%mv, %pus, %cus, Hm, -, -, -⟩)
  · -- no such member: `ErrBadLeaderTransferee`
    subst Hnull
    (try wp_auto)
    iapply HΦ
    iframe Hlr
    iright
    isplitr
    · ipureintro; exact fun h => by cases h
    iframe HaBad
    ileft; iexact HeBad
  ihave %Hmn := typedPointsto_not_null _ _ _ $$ Hm
  ipersist Hm
  ihave #Hm2 := Hm
  iStructNamed Hm2
  iStructNamed RaftAttributes
  (try wp_auto)
  -- `member == nil` (not: `member` points to `mv`)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    iframe Hlr
    iright
    isplitr
    · ipureintro; exact fun h => by cases h
    iframe HaBad
    ileft; iexact HeBad
  -- `member.IsLearner`: `ErrBadLeaderTransferee`
  cases hL : mv.RaftAttributes'.IsLearner'
  rotate_left
  · (try wp_auto)
    iapply HΦ
    iframe Hlr
    iright
    isplitr
    · ipureintro; exact fun h => by cases h
    iframe HaBad
    ileft; iexact HeBad
  (try wp_auto)
  -- the transfer
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  (try wp_auto)
  wp_apply hLg s v.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply hMID s rv.memberID $$ []
  · iframe #
  wp_apply hIDS as %ids1 -
  wp_apply hStr as %f0 -
  (try wp_auto)
  wp_apply hIDS as %ids2 -
  wp_apply hStr as %f1 -
  (try wp_auto)
  wp_apply hIDS as %ids3 -
  wp_apply hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  (try wp_auto)
  wp_apply hInfo _ _ _ $$ []
  · iframe #
  (try wp_auto)
  wp_apply HTL $$ %ctx %cd %lead %transferee []
  · iframe #
  (try wp_auto)
  -- `for s.Lead() != transferee { select { ... } }`
  wp_for
  wp_apply hLead s $$ [] as %ld -
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · -- not yet: wait
    wp_apply HDone $$ [] as %chD HcD
    (try wp_auto)
    wp_apply (lc := 2) (time.After.spec_pkgInit time.wp_After _) as %tch %γa #Htch
    (try wp_auto)
    wp_apply_core chan.wp_select_blocking_nil
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- the context done: `ErrTimeoutLeaderTransfer`
      icases HcD with (%Hnil | ⟨%γD, #HcD⟩)
      · iright
        iapply (chan.nilClausePre_recv Unit chD _ Hnil)
      ileft
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chD, γD
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply context.isContextDone_is_chan $$ HcD
      iapply context.isContextDone_receive _ _ _ _ $$ HcD
      iintro -
      (try wp_auto)
      wp_for_post
      iapply HΦ
      iframe Hlr
      iright
      isplitr
      · ipureintro; exact fun h => by cases h
      iframe HaTo
      iright; iexact HeTo
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- the timer: ask again
      ileft
      simp only [chan.blockingClausePre]
      iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γa
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Htch
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
      inext
      iintro %t -
      (try wp_auto)
      wp_for_post
      iframe
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · -- the leader is the transferee (at that load): `nil`
    have hb : (!decide (ld = transferee)) = false := by
      cases hb : (!decide (ld = transferee))
      · rfl
      · rw [hb] at Hif; exact absurd rfl Hif
    rw [hb, if_pos (decide_eq_true rfl)]
    (try wp_auto)
    wp_apply hMID s rv.memberID $$ []
    · iframe #
    wp_apply hIDS as %ids4 -
    wp_apply hStr as %f3 -
    (try wp_auto)
    wp_apply hIDS as %ids5 -
    wp_apply hStr as %f4 -
    (try wp_auto)
    wp_apply hIDS as %ids6 -
    wp_apply hStr as %f5 -
    (try wp_auto)
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
    wp_apply hDur as %f6 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl2 -
    (try wp_auto)
    wp_apply hInfo _ _ _ $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Hlr
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
