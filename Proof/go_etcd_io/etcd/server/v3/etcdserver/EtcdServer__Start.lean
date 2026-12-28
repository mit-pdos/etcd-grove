/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Start.lean`. Lean-first (no Rocq
counterpart); see `InvStart.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leasePrimaryLoop
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__start
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__GoAttach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachTok
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachSwap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__adjustTicks
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__publishV3
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__purgeFile
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.monitorFileDescriptor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorClusterVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorKVHash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorCompactHash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorDowngrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__PeriodicCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__CompactHashCheck
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.Read__LinearizableReadLoop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL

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



set_option maxHeartbeats 0 in
/-- **`Start.spec`**, in both auth modes (the auth component's 2c, 2026-11-04: one proof over the
component `C`; until then `wp_proofOff` and `wp_proofOn`, one per mode). -/
theorem EtcdServer.Start.wp_proofLink {lent : Option (SrvLent GF)} {IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF}
    {pool : Bool}
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (hStart : EtcdServer.start.spec (GF := GF) (hG := hG) lent IL links prs qo)
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hAdj : EtcdServer.adjustTicks.spec (GF := GF) (hG := hG))
    (hPub : EtcdServer.publishV3.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hPurge : EtcdServer.purgeFile.spec (GF := GF) (hG := hG))
    (hMFD : monitorFileDescriptor.spec (GF := GF) (hG := hG))
    (hMCV : EtcdServer.monitorClusterVersions.spec (GF := GF) (hG := hG))
    (hMSV : EtcdServer.monitorStorageVersion.spec (GF := GF) (hG := hG))
    (hRL : read.Read.LinearizableReadLoop.spec (GF := GF) (hG := hG))
    (hKVH : EtcdServer.monitorKVHash.spec (GF := GF) (hG := hG))
    (hCH : EtcdServer.monitorCompactHash.spec (GF := GF) (hG := hG))
    (hDG : EtcdServer.monitorDowngrade.spec (GF := GF) (hG := hG))
    (hLPL : EtcdServer.leasePrimaryLoop.spec (GF := GF) (hG := hG))
    (hPC : corruptionChecker.PeriodicCheck.spec (GF := GF) (hG := hG))
    -- (#99 boot6, 2026-12-19, lead-approved) `CompactHashCheck` runs only with the pool (not linked yet)
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF)) :
    EtcdServer.Start.spec (GF := GF) (hG := hG) lent IL links prs qo pool := by
  intro K nv s γ ci TM γa E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N
  wp_start as ⟨%hC, #HexReady, Hb, Htok, Hlg, Hlgm, Hsv, Hoff, Hlgd, Hrc⟩
  -- (rdslot) `monitorDowngrade`'s `lgMu` slot; `adjustTicks`'s transport slot and switch
  iunfold srvMonitorRes at Hlgd
  icases Hlgd with ⟨Hlgd, HtrA, #Hie, HvmR⟩
  obtain ⟨hm, hRB, Hrb, Hai0⟩ := hC
  -- (2026-11-02, the cluster-rows stage) the member id field, a voter: the monitors' permission
  icases isServerBuiltCL_mid lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N _
    (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (qo := qo) $$ Hb with ⟨Hb, #HmidS, %HmidcS⟩
  -- (#102 item 6) the request names are this server's read names'
  ihave %Hρrd := isServerBuiltCL_rd lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N _
    (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (qo := qo) $$ Hb
  -- (prove-ps2-srv) the raft wrapper's contract, for `adjustTicks`
  icases isServerBuiltCL_rn lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N _
    (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (qo := qo) $$ Hb with ⟨Hb, #HrnS⟩
  -- (lease timing S5 stage B, 2026-12-07) the `lead` field's invariant, for `leasePrimaryLoop`
  icases isServerBuiltCL_lead lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N _
    (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (qo := qo) $$ Hb with ⟨Hb, #HleadI⟩
  -- (#102 item 11) the pools of the goroutines' reader slots, for `monitorClusterVersions`
  icases isServerBuiltCL_revoke lent (.on γa) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N _
    (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (qo := qo) $$ Hb with ⟨Hb, #HrvkS⟩
  wp_auto
  wp_apply hStart K s γ ci TM γa E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N $$ [Hb]
    as ⟨%γw, #Hreq, #Hrd, #Hlb, Hst, %γp, %γg, #Hwp, #Hreg, HWmon, Hgo, Hmt1, Hmt2, Htks, %dd, Hright⟩
  · iframe #; iframe Hb; ipureintro; exact ⟨hm, hRB, Hrb, Hai0⟩
  iunfold srvStarted at Hst
  iNamed Hst
  ihave Hgr : srvGoResAt s γg $$ [Hgo Htok]
  · iunfold srvGoResAt; iframe Hgo Htok
  ipersist s
  ihave %hau := isServerReqM_au _ s E _ $$ Hreq
  ihave #Hreq' := (isServerReqM_split γr.kv.au s E _).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, -, -, -, -, -, -, -, -, -, %HcfgP⟩
  obtain ⟨Hcfg, -⟩ := HcfgP
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%vd, #Hvd⟩
  iunfold srvReadFieldsAtM at Hvd
  icases Hvd with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgn, -, -, -, -, -, -, -, -, -, -,
    #Hstpf, #Hstpc, -⟩
  -- (premise-fixes-6) the server's logger a zap logger (the monitors' and `adjustTicks`'s)
  ihave #HlgOk : srvLoggerOk s $$ []
  · iunfold srvLoggerOk; iexists vd.lg; iframe Hlgf Hlgn
  -- (srvloops2, 2026-11-21, bounds B2 for `lgMu`) `GoAttach`'s pool of `lgMu` reader slots
  -- (`raftPool`), from which the goroutines that call `Logger()` borrow one with their level 1
  iunfold srvGoResAt at Hgr
  icases Hgr with ⟨Hwr, Hgt⟩
  iunfold srvWgReaderAt at Hwr
  icases Hwr with ⟨#Hgok, Hwm⟩
  ihave Hgr : srvGoResAt s γg $$ [Hwm Hgt]
  · iunfold srvGoResAt; iunfold srvWgReaderAt; iframe Hwm Hgt; iframe #
  ihave #Hgok' := Hgok
  iunfold srvGoAttachOk at Hgok'
  icases Hgok' with ⟨%gch, %gc, -, -, -, -, -, -, -, #HrP, -⟩
  -- `func() { s.adjustTicks() }`, with `GoAttach`'s `lgMu` pool and the goroutine's level 1
  wp_apply wp_GoAttach_tokT hGA s γg _ (srvTrReader s) $$ [Hgr HtrA] as Hgr
  · iframe Hgr HtrA
    iintro !> %Φ' ⟨HtrA, Hrun, Htf⟩ HΦ'
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    (try wp_auto)
    wp_apply hAdj γr.kv.au s E { wait := γw, rd := ρ.rd, lw := ρ.lw } Er γn γg $$ [G1 HtrA] as ⟨G1, -⟩
    · iframe #; iframe G1 HtrA
    iapply HΦ'
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe
  -- `func() { s.publishV3(s.Cfg.ReqTimeout()) }`, with the right to close `readych` (and the `lgMu`
  -- pool and the goroutine's level 1)
  -- (lease timing S5 stage B, 2026-12-07) `publishV3`'s part of `NewServer`'s slots; `leasePrimaryLoop`'s
  -- kept for its goroutine below
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hch, Hattr, Hlt, HRD, Hll⟩
  -- (#102 item 6) the channel's close right against the boot evidence, and a receiver that gives it
  iapply fupd_wp
  imod srvReadyCh_after s (srvBootApplied ρ) $$ Hch with ⟨Hch, #Hrecv⟩
  imodintro
  ihave #Hrboot := srvReadyBoot_intro s ρ (srvBootApplied ρ) .rfl $$ Hrecv
  ihave Hrc : srvPublishRes s E ρ $$ [Hch Hattr Hlt HRD]
  · iunfold srvPublishRes; iframe Hch Hattr Hlt HRD
  wp_apply wp_GoAttach_tokT hGA s γg _ (srvPublishRes s E ρ) $$ [Hgr Hrc] as Hgr
  · iframe Hgr Hrc
    iintro !> %Φ' ⟨Hrc, Hrun, Htf⟩ HΦ'
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    (try wp_auto)
    wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) vq.electionTicks vq.tickMs $$ [] as %d -
    · iframe #
    -- (prove-ps2-srvgoroutines, 2026-11-24) with the read view and the request names' credential
    wp_apply hPub γr.kv.au s _ E { wait := γw, rd := ρ.rd, lw := ρ.lw } γr $$ [Hrc G1] as G1
    · rw [show srvPublishRes s E { ρ with wait := γw } = srvPublishRes s E ρ from rfl]
      iframe #; iframe Hrc G1
      isplitr
      · ipureintro; exact ⟨hau, Hρrd⟩
      iapply srvMonitorPermitM_of γr.kv.au s E { wait := γw, rd := ρ.rd, lw := ρ.lw } γn.id HmidcS; iframe Hreq HlgOk HmidS
    iapply HΦ'
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe
  -- `s.purgeFile` (wal-link L2): over `GoAttach`'s protocol and its goroutine's tokens, with no WAL
  -- purge (`srvMonitorsRun`'s `MaxWALFiles`)
  iunfold srvMonitorsRun at Hoff
  icases Hoff with ⟨%tcc, %bch, %Htcc, #Hcct, #Hdct, ⟨%fg, #Hfgf, #Hfgo⟩, #Hmwf, Hcres⟩
  wp_apply wp_GoAttach_tokT hGA s γg _ iprop(True) $$ [Hgr] as Hgr
  · iframe Hgr
    isplitr
    · itrivial
    iintro !> %Φ' ⟨-, Hrun, Htf⟩ HΦ'
    wp_apply hPurge s γg $$ [Htf] as Htf
    · iframe #; iframe Htf
    iapply HΦ'
    iframe
  -- `func() { monitorFileDescriptor(s.Logger(), s.stopping) }` (prove-ps2-srvgoroutines, 2026-11-24: with
  -- `s.stopping`'s stop channel, the read view's)
  wp_apply wp_GoAttach_tok hGA s γg _ (srvLgReader s) $$ [Hgr Hlgm] as Hgr
  · iframe Hgr Hlgm
    iintro !> %Φ' ⟨HL, Hrun⟩ HΦ'
    ihave HΦ' := goRunning_frame γg _ $$ Hrun HΦ'
    wp_auto
    wp_apply hLg s vd.lg $$ [HL] as ⟨#Hlg', -⟩
    · iframe #; iframe HL
    wp_apply hMFD $$ []
    · iframe #
    iapply HΦ'
    try itrivial
  -- `s.monitorClusterVersions` (#102 item 11, 2026-12-22: over its body): with the pools of the goroutines' reader
  -- slots and its level 1, the peers' round tripper and a slot of the first-commit notifier (`srvVersionMonitorRes`), and
  -- one of `wgMu`'s, for the proposals it attaches
  icases replicate_take1 _ _ (by
    unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide) $$ Hwgs with ⟨HwgM, Hwgs⟩
  wp_apply wp_GoAttach_tokT hGA s γg _ iprop(srvVersionMonitorRes s ∗ srvWgReader s) $$ [Hgr HvmR HwgM] as Hgr
  · iframe Hgr HvmR HwgM
    iintro !> %Φ' ⟨⟨HvmR, HwgM⟩, Hrun, Htf⟩ HΦ'
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    (try wp_auto)
    iunfold srvWgReader at HwgM
    icases HwgM with ⟨%γgM, HwgM⟩
    wp_apply hMCV γr.kv.au s E { wait := γw, rd := ρ.rd, lw := ρ.lw } γr γgM $$ [G1 HvmR HwgM] as G1
    · iframe #; iframe G1 HvmR HwgM
      isplitr
      · ipureintro; exact hau
      iapply srvMonitorPermitM_of γr.kv.au s E { wait := γw, rd := ρ.rd, lw := ρ.lw } γn.id HmidcS; iframe Hreq HlgOk HmidS
    iapply HΦ'
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe
  -- `s.monitorStorageVersion` (with the `lgMu` pool and the goroutine's level 1)
  -- (H2, 2026-11-05) with its receipt at `γg`, the budget's registered name
  wp_apply wp_GoAttach_tokT hGA s γg _ iprop(srvSVRes s E ∗ srvWTMon γp) $$ [Hgr Hsv HWmon] as Hgr
  · iframe Hgr Hsv HWmon
    iintro !> %Φ' ⟨⟨HL, HWmon⟩, Hrun, Htf⟩ HΦ'
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    (try wp_auto)
    iunfold goRunning at Hrun
    haveI : ReceiptBoundLe GF (2 ^ 48) := ⟨hRB⟩
    wp_apply hMSV γr.kv.au s E { wait := γw, rd := ρ.rd, lw := ρ.lw } γr γp γg.run $$ [HL HWmon Hrun G1] as ⟨Hrun, G1⟩
    · iframe #; iframe HL HWmon Hrun G1
    iapply HΦ'
    iunfold goRunning
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe
  -- `s.read.LinearizableReadLoop`, verified
  icases Hrl with ⟨%rd, #Hrdf, #Hrlp⟩
  wp_auto
  wp_apply wp_GoAttach_tok hGA s γg _ iprop(isReadLoopPre rd γr Er.RQ (srvReadLR s) (idCred ρ.ids 1) (kvStM γr.kv.au γr.kv) ∗
      srvReadLR s ∗
      □ (|==> idCred ρ.ids 1)) $$ [Hgr HLR] as Hgr
  · iframe Hgr HLR Hrlp HNR
    iintro !> %Φ' ⟨⟨#Hpre, HL, #HN⟩, Hrun⟩ HΦ'
    ihave HΦ' := goRunning_frame γg _ $$ Hrun HΦ'
    ihave #Hpread : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
    · iPkgInit
    wp_apply hRL rd γr Er.RQ (srvReadLR s) (idCred ρ.ids 1) $$ [HL]
    · iframe #; iframe HL
    iapply HΦ'
    try itrivial
  -- `s.monitorKVHash`, `s.monitorCompactHash`, `s.monitorDowngrade`
  -- (#99 boot3) each hash monitor off (`t = 0`, `b = false`) or running (`srvCorruptRes`): the checks'
  -- contracts assembled here from their specs; (#102 item 6, C0, 2026-12-22) each takes its store token for its
  -- life (`srvMonTicket`), and `monitorKVHash` its own read barrier's slot
  ihave #HleadS : srvLeadInv s $$ []
  · iapply leadCell_read; iexact HleadI
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init; iexact Hctxp
  ihave #Hrd2 := Hrd
  iunfold isServerReadM at Hrd2
  icases Hrd2 with ⟨%vd2, #Hvd2⟩
  iunfold srvReadFieldsAtM at Hvd2
  icases Hvd2 with ⟨#HrdA, #HrdN, -⟩
  ihave #HrdN' : isReadNotify vd2.read γr $$ []
  · iExactEq HrdN; rfl
  -- (#99 boot4) the run pool's share of the read loop's slots, and with `pool` the gRPC run pool built
  -- from them and the serving stocks (`srvRunPool_init`)
  icases srvStartReadSlots_split s γr $$ Hrds with ⟨Hrds, Hrun⟩
  -- (#102 item 6, 2026-12-27) the member's kind: at `nv`, the stop right given up
  ihave HrightG : iprop(|==> ((if (pool && nv) = true then goNeverStops γg else iprop(True)) ∗
      (if (pool && nv) = true then iprop(True) else srvStopRightG (GF := GF) s γg E ρ dd (srvStopImgL IL lent ρ γn dd)
        (srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop)))) $$ [Hright]
  · cases pool <;> cases nv <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    · imodintro; iframe Hright
    · imodintro; iframe Hright
    · imodintro; iframe Hright
    · imod srvStopRightG_giveUp s γg E ρ dd _ _ $$ Hright with #Hn
      imodintro
      iframe Hn
  imod HrightG with ⟨Hnv, Hright⟩
  ihave Hst2 : iprop((if pool = true then iprop((⌜tcc = W64 0 ∧ bch = false⌝ ∨ ⌜srvLevels (GF := GF)⌝ ∗ srvCorruptRes s E γr) ∗
        srvServeStock s E ∗ srvServeTickets s E γg ∗ (if nv = true then goNeverStops γg else iprop(True)))
      else iprop(⌜tcc = W64 0 ∧ bch = false⌝)) ∗
      (if pool = true then iprop(True) else srvServeTickets s E γg)) $$ [Hcres Htks Hnv]
  · cases pool
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl [Hcres]
      · iexact Hcres
      · iexact Htks
    · simp only [Bool.true_and, ↓reduceIte]
      icases Hcres with ⟨Hc, Hstk⟩
      isplitl
      · isplitl [Hc]
        · iexact Hc
        isplitl [Hstk]
        · iexact Hstk
        isplitl [Htks]
        · iexact Htks
        · iexact Hnv
      · itrivial
  icases Hst2 with ⟨Hcres, Htks⟩
  imod srvMonitorsRun_pool hP.2.2.2.2.2.2.2.1 s E γr γg pool nv tcc bch $$ [Hcres Hrun] with ⟨Hpo, Hmon⟩
  · isplitl [Hcres]
    · iexact Hcres
    · iexact Hrun
  -- (#102 item 6, C0, 2026-12-22) each running monitor has its store token (and `monitorKVHash` a read-loop slot) for
  -- its life: no check borrows from the run pool
  ihave HresKC : iprop((⌜tcc = W64 0⌝ ∨
        srvPeriodicOk s iprop(srvLgReader s ∗ (levelTok 0 ∗ ▷ mvcc.api.mvccReaders E.γ 1) ∗ readReader vd2.read γr) ∗
        srvLgReader s ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ readReader vd2.read γr ∗
        srvMonTicket E γg) ∗
      (⌜bch = false⌝ ∨ ∃ cm : Loc,
        srvCompactOk s iprop(CorruptionCheck.checkerReader cm ∗ srvLgReader s ∗
          (levelTok 0 ∗ ▷ mvcc.api.mvccReaders E.γ 1) ∗ True) ∗
        CorruptionCheck.checkerReader cm ∗ srvLgReader s ∗ srvLgReader s ∗
        (∃ t' : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t') ∗ srvMonTicket E γg))
      $$ [Hmon Hmrd Hmt1 Hmt2]
  · icases Hmon with (⟨%Ht0, %Hb0⟩ | ⟨%hpool, Hcres⟩)
    · isplitl
      · ileft; ipureintro; exact Ht0
      · ileft; ipureintro; exact Hb0
    iunfold srvCorruptRes at Hcres
    icases Hcres with ⟨%cm, %hz, %V, #Hcf, #Hck, Hcr, #HL, #HRd, Hlg₁, Hlg₂, Hlg₃, Hlg₄, Hbe, %tch, #Hcht⟩
    iunfold srvReadReader at Hmrd
    icases Hmrd with ⟨%rk, #Hrk, Hrr⟩
    ihave %Hrkeq := typedPointsto_agree_wand _ _ _ _ _ $$ Hrk HrdA
    subst Hrkeq
    isplitl [Hlg₁ Hlg₂ Hbe Hrr Hmt1]
    · iright
      iframe Hlg₁ Hlg₂ Hbe Hrr Hmt1
      iunfold srvPeriodicOk
      iexists ⟨go.GoType.PointerType corruptionChecker.ty, #cm⟩
      isplitr
      · iexact Hcf
      icases HL $$ %(readReader vd2.read γr) with ⟨#HH, #HP⟩
      ihave #HRd' := HRd $$ %vd2.read Hrk HrdN'
      iintro !> %Φ !> ⟨Hlc, HlgR, ⟨H0, Hm⟩, Hrr⟩ HΦ
      -- the loan's later, stripped by the check's later credit
      iapply fupd_wp
      imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hm with Hm
      imodintro
      wp_apply (hPC (vocabTok V (srvHashTok s E (readReader vd2.read γr))) cm hz) $$ [HlgR H0 Hm Hrr]
        as %e HT
      · iframe #
        ihave HT : iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ readReader vd2.read γr)
          $$ [HlgR H0 Hm Hrr]
        · iframe HlgR H0 Hm Hrr
        iExactEq HT; rfl
      ihave HT' : iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ readReader vd2.read γr) $$ [HT]
      · iExactEq HT; rfl
      icases HT' with ⟨HlgR, ⟨H0, Hm⟩, Hrr⟩
      iapply HΦ
      iframe HlgR H0 Hrr
      inext; iexact Hm
    · iright
      iexists cm
      iframe Hcr Hlg₃ Hlg₄ Hmt2
      isplitr
      · iunfold srvCompactOk
        iexists ⟨go.GoType.PointerType corruptionChecker.ty, #cm⟩
        isplitr
        · iexact Hcf
        icases HL $$ %(iprop(True) : IProp GF) with ⟨#HH, #HP⟩
        iintro !> %Φ !> ⟨Hlc, Hcr, HlgR, ⟨H0, Hm⟩, -⟩ HΦ
        iapply fupd_wp
        imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hm with Hm
        imodintro
        ihave HT : iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ True) $$ [HlgR H0 Hm]
        · iframe HlgR H0 Hm
        wp_apply (hCHC hpool (vocabTok V (srvHashTok s E iprop(True))) cm hz) $$ [Hcr HT]
          as ⟨Hcr, HT⟩
        · iframe #; iframe Hcr; iExactEq HT; rfl
        ihave HT' : iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ True) $$ [HT]
        · iExactEq HT; rfl
        icases HT' with ⟨HlgR, ⟨H0, Hm⟩, -⟩
        iapply HΦ
        iframe Hcr HlgR H0
        inext; iexact Hm
      iexists tch; iexact Hcht
  icases HresKC with ⟨HresK, HresC⟩
  wp_apply wp_GoAttach_tokT hGA s γg _ iprop(⌜tcc = W64 0⌝ ∨
      srvPeriodicOk s iprop(srvLgReader s ∗ (levelTok 0 ∗ ▷ mvcc.api.mvccReaders E.γ 1) ∗ readReader vd2.read γr) ∗
      srvLgReader s ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ readReader vd2.read γr ∗
      srvMonTicket E γg) $$ [Hgr HresK] as Hgr
  · iframe Hgr HresK
    iintro !> %Φ' ⟨HresK, Hrun, Htf⟩ HΦ'
    icases HresK with (%Ht0 | ⟨#Hck₁, HlgR, HlgK, HbeK, Hrr, Hmt⟩)
    · (try wp_auto)
      wp_apply (hKVH γr.kv.au s E γr tcc iprop(True) Htcc) $$ []
      · iframe #
        isplitr
        · itrivial
        ileft; ipureintro; exact Ht0
      iapply HΦ'
      iframe
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    -- (#99 boot7) the checks' storage lock slot: the goroutine lends its level 1 for level 0 (`goAttach_lend0`)
    imod (goAttach_lend0 s γg) $$ [Hrun G1] with ⟨Hpd, H0⟩
    · iframe Hgok Hrun G1
    -- (#102 item 6, C0) its store token for its life, its receipt in the loan's place
    imod goLoan_take γg _ $$ [$Hmt $Hpd] with ⟨Hm, Hout⟩
    (try wp_auto)
    iapply wp_fupd
    wp_apply (hKVH γr.kv.au s E γr tcc
        iprop(srvLgReader s ∗ (levelTok 0 ∗ ▷ mvcc.api.mvccReaders E.γ 1) ∗ readReader vd2.read γr) Htcc)
        $$ [HlgR H0 Hm Hrr HlgK HbeK]
      as ⟨-, ⟨H0, Hm⟩, -⟩
    · iframe #; iframe HlgR H0 Hm Hrr
      iright
      iunfold srvKVHashRes; iunfold srvCheckMonRes
      iframe Hrd HlgOk HleadS Hck₁ HlgK HbeK
      iexists _; iexact HmidS
    imod goLoan_return γg _ $$ [$Hout $Hm] with ⟨Hpd, -⟩
    imod (goAttach_return0 s γg) $$ [Hpd H0] with ⟨Hrun, G1⟩
    · iframe Hgok Hpd H0
    imodintro
    iapply HΦ'
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe G1 Gt2
  wp_apply wp_GoAttach_tokT hGA s γg _ iprop(⌜bch = false⌝ ∨ ∃ cm : Loc,
      srvCompactOk s iprop(CorruptionCheck.checkerReader cm ∗ srvLgReader s ∗
        (levelTok 0 ∗ ▷ mvcc.api.mvccReaders E.γ 1) ∗ True) ∗
      CorruptionCheck.checkerReader cm ∗ srvLgReader s ∗ srvLgReader s ∗
      (∃ t' : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t') ∗ srvMonTicket E γg) $$ [Hgr HresC] as Hgr
  · iframe Hgr HresC
    iintro !> %Φ' ⟨HresC, Hrun, Htf⟩ HΦ'
    icases HresC with (%Hb0 | ⟨%cm, #Hck₂, Hcr, HlgR, HlgC, #Htch, Hmt⟩)
    · (try wp_auto)
      wp_apply (hCH γr.kv.au s E γr fg bch iprop(True)) $$ []
      · iframe #
        isplitr
        · itrivial
        ileft; ipureintro; exact Hb0
      iapply HΦ'
      iframe
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    -- as `monitorKVHash`'s goroutine: level 1 lent for level 0, the store token for its life
    imod (goAttach_lend0 s γg) $$ [Hrun G1] with ⟨Hpd, H0⟩
    · iframe Hgok Hrun G1
    imod goLoan_take γg _ $$ [$Hmt $Hpd] with ⟨Hm, Hout⟩
    (try wp_auto)
    iapply wp_fupd
    wp_apply (hCH γr.kv.au s E γr fg bch
        iprop(CorruptionCheck.checkerReader cm ∗ srvLgReader s ∗ (levelTok 0 ∗ ▷ mvcc.api.mvccReaders E.γ 1) ∗ True))
        $$ [Hcr HlgR H0 Hm HlgC]
      as ⟨-, -, ⟨H0, Hm⟩, -⟩
    · iframe #; iframe Hcr HlgR H0 Hm
      iright
      iunfold srvCompactHashRes; iunfold srvCheckMonRes
      iframe Hrd HlgOk HleadS Hck₂ HlgC Htch
      iexists _; iexact HmidS
    imod goLoan_return γg _ $$ [$Hout $Hm] with ⟨Hpd, -⟩
    imod (goAttach_return0 s γg) $$ [Hpd H0] with ⟨Hrun, G1⟩
    · iframe Hgok Hpd H0
    imodintro
    iapply HΦ'
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe G1 Gt2
  wp_apply wp_GoAttach_tok hGA s γg _ (srvLgReader s) $$ [Hgr Hlgd] as Hgr
  · iframe Hgr Hlgd
    iintro !> %Φ' ⟨HL, Hrun⟩ HΦ'
    ihave HΦ' := goRunning_frame γg _ $$ Hrun HΦ'
    wp_apply hDG s vd.lg $$ [HL]
    · iframe #; iframe HL
    iapply HΦ'
    try itrivial
  -- (lease timing S5 stage B, 2026-12-06) `s.leasePrimaryLoop`, the fork's: with `GoAttach`'s protocol
  -- and its goroutine's levels (as `publishV3`)
  wp_apply wp_GoAttach_tokT hGA s γg _ iprop(srvReadReader s γr ∗ srvLeaseLoopRes s E) $$ [Hgr Hlrd Hll]
    as Hgr
  · iframe Hgr Hlrd Hll
    iintro !> %Φ' ⟨⟨Hrr, Hll⟩, Hrun, Htf⟩ HΦ'
    iunfold srvLeaseLoopRes at Hll
    icases Hll with ⟨Hlt, HRD, Hlgr⟩
    (try wp_auto)
    wp_apply (hLPL s E { wait := γw, rd := ρ.rd, lw := ρ.lw } γr _) $$ [Htf Hrr Hlt HRD Hlgr] as ⟨-, -, -, -, Htf⟩
    · (try rw [hau]); iframe #; iframe Htf Hrr Hlt HRD Hlgr
    iapply HΦ'
    iframe
  ihave Hgr := srvGoResAt_close s γg $$ Hgr
  iapply HΦ
  iexists γw
  iunfold srvStartReaders
  rw [show Int.toNat sync.rwmutex.actualMaxReaders - 3 - 2 * srvRevokePoolN =
    Int.toNat sync.rwmutex.actualMaxReaders - 2 - 2 * srvRevokePoolN - 1 by omega]
  iframe Hreq Hrd Hlb Hrboot Hgr Hlg Hrds Hpo Hwgs Hlcs
  cases pool <;> cases nv <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | itrivial
    | (iexists γg, dd
       isplitl [Htks]
       · first
           | iexact Htks
           | (iunfold srvServeKit; iframe Htks; ipureintro; exact hP.2.2.2.2.2.2.2.1)
       · iexact Hright)

/-- I-L. The original Start proof at the default server link. -/
theorem EtcdServer.Start.wp_proof {lent : Option (SrvLent GF)} {IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF}
    {pool : Bool}
    (hStart : EtcdServer.start.spec (GF := GF) (hG := hG) lent IL)
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hAdj : EtcdServer.adjustTicks.spec (GF := GF) (hG := hG))
    (hPub : EtcdServer.publishV3.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hPurge : EtcdServer.purgeFile.spec (GF := GF) (hG := hG))
    (hMFD : monitorFileDescriptor.spec (GF := GF) (hG := hG))
    (hMCV : EtcdServer.monitorClusterVersions.spec (GF := GF) (hG := hG))
    (hMSV : EtcdServer.monitorStorageVersion.spec (GF := GF) (hG := hG))
    (hRL : read.Read.LinearizableReadLoop.spec (GF := GF) (hG := hG))
    (hKVH : EtcdServer.monitorKVHash.spec (GF := GF) (hG := hG))
    (hCH : EtcdServer.monitorCompactHash.spec (GF := GF) (hG := hG))
    (hDG : EtcdServer.monitorDowngrade.spec (GF := GF) (hG := hG))
    (hLPL : EtcdServer.leasePrimaryLoop.spec (GF := GF) (hG := hG))
    (hPC : corruptionChecker.PeriodicCheck.spec (GF := GF) (hG := hG))
    -- (#99 boot6, 2026-12-19, lead-approved) `CompactHashCheck` runs only with the pool (not linked yet)
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF)) :
    EtcdServer.Start.spec (GF := GF) (hG := hG) lent IL (pool := pool) :=
  EtcdServer.Start.wp_proofLink (lent := lent) (IL := IL) (pool := pool) (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) none
    hStart hGA hLg hAdj hPub hReqT hPurge hMFD hMCV hMSV
    hRL hKVH hCH hDG hLPL hPC hCHC hP

end proof

end EtcdGrove
end Perennial
