/- Public Start at the same families as the verified internal start. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachSwap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__publishV3
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnce
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

abbrev readyCloserFrom (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (high : Option (List EntryModel)) : IProp GF :=
  match high with
  | none => srvReadyCloser s E
  | some H => iprop(srvReadyCloser s E ∗ srvReqLogLb ρ.raft H)

abbrev readyPrefix (high : Option (List EntryModel)) : List EntryModel :=
  match high with
  | none => []
  | some H => H

/-- A restarting member supplies the previous generation's requested-log bound.
The original startup contract supplies the empty bound. -/
private theorem startFloor (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (high : Option (List EntryModel)) :
    readyCloserFrom s E ρ high ⊢
      |={⊤}=> srvReadyCloser s E ∗ srvReqLogLb ρ.raft (readyPrefix high) := by
  cases high with
  | some H => iintro H; imodintro; iExactEq H; rfl
  | none =>
    iintro Hrc
    imod monoListLbOwn_nil (GF := GF) (A := EntryModel) ρ.raft.raft.log with #Hnil
    imodintro
    iframe Hrc
    iunfold srvReqLogLb
    iExactEq Hnil; rfl

/-- The public call carries the same constructor resources as its internal call.
With `ready` it also returns a receiver for the publication on this generation's store. -/
abbrev EtcdServer.Start.specF (lent : Option (SrvLent GF) := none)
    (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF := srvImgNone)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMt : Cluster → Option Nat → TMFam GF) (tag0 : Option Nat)
    (MSt : Cluster → ApplyNames → RNNames GF → IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF) (be : Loc → apply.AEnv GF → GName → IProp GF)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF) (ready : Bool := false)
    (high : Option (List EntryModel) := none) (pool : Bool := false) : Prop :=
  ∀ (K nv : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ receiptBound GF ≤ N + 1 ∧ ai₀ = W64 0⌝ ∗
      srvExpiryReady s E ρ ∗
      isServerBuiltCL lent (.on γa) s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLM K γn (srvRAddr s))
        (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) qo (TMt γr.raft.raft.cl tag0) HkSp (CIPc γr.raft.raft.cl)
        (MSt γr.raft.raft.cl γ γn) Chan be (TMht γr.raft.raft.cl tag0) ∗ threadTok ∗
      srvLgReader s ∗ srvLgReader s ∗
      -- (D19i part 2) the storage version monitor's backend access (`NewServer`'s)
      srvSVRes s E ∗
      -- (audit B4a, D19m) the hash and downgrade monitors off, and `monitorDowngrade`'s `lgMu`
      -- reader slot with (rdslot) `adjustTicks`'s transport slot and switch (`NewServer`'s
      -- `srvMonitorCfg`)
      -- (#99 boot6, 2026-12-19, as `Start.spec`'s since boot4) with `pool`, the serving stocks and the checks off or
      -- running (`srvMonitorsRun`; until then `srvMonitorsOff`)
      srvMonitorsRun s E γr pool ∗ srvMonitorRes s ∗
      -- (2026-10-23) `publishV3`'s right to close `readych` (`NewServer`'s)
      readyCloserFrom s E ρ high }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
  {{ RET #(); ∃ γw : GName, isServerReqM γr.kv.au s E { ρ with wait := γw } ∗
      isServerReadM γr.kv.au s E γr ∗
      (bif ready then iprop(srvAuthLb s E ∗ srvReadyRecvAt s (readyPublished E ρ (readyPrefix high))) else srvAuthLb s E) ∗
      srvGoRes s ∗ srvLgReader s ∗ srvStartReaders s E γr pool nv ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 1) (),
        ∃ n : Loc, srvLeaderChangedAddr s ↦□ n ∗ notifyReader n) ∗
      -- (as `Start.spec`'s)
      (if pool && nv then iprop(True) else ∃ (γg : GoNames) (dd : GoString),
        (if pool then iprop(True) else srvServeKit s E γg) ∗
        srvStopRightG s γg E ρ dd (srvStopImgL IL lent ρ γn dd)
          (srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop)) }}

private instance srvFieldsBuilt_persistentPublicStart (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γk : KVNames) (γr0 : SrvRaft) (lw : GName) (v : SrvFields)
    (PrW : GMap GoString backend.BktData → IProp GF)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [hHk : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] (TMh : ApplyNames → TMFam GF) :
    Persistent (srvFieldsBuilt s γ ci cl TM E γk γr0 lw v PrW TMs HkS TMh) := by
  unfold srvFieldsBuilt; infer_instance
  try dsimp only [SrvLent.tmhOpt]

/-- Read the member, raft, leader and cluster version facts while retaining
the constructor row, including the selected backend and both lock families. -/
theorem isServerBuiltCL_startFactsF (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF) (Lk : TLink GF) (PrW : GMap GoString backend.BktData → IProp GF) (qo : Option Qp)
    (TMs : TMFam GF) (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF) (MS : IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF) (be : Loc → apply.AEnv GF → GName → IProp GF)
    (TMh : ApplyNames → TMFam GF)
    [hMSP : Persistent MS] [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ⊢
      isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ∗
      srvMemberIDAddr s ↦□ γn.id ∗ ⌜γn.id ∈ ρ.raft.raft.cfg ∧ ρ.rd = γr⌝ ∗ isRaftNode Er γn (srvRAddr s) ∗
      leadCell (srvLeadAddr s) ρ.raft.raft.cl γn.id ∗ kvInv γr.raft γr.kv ∗ clusterVersionOk s ∗
      srvRevokeBuilt s E := by
  iintro H
  iunfold isServerBuiltCL at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRCL at H
  iNamed H
  have hm : γn.id ∈ ρ.raft.raft.cfg := by rw [ReqNames.raft, Hρrd]; exact Hmidc
  ihave #Hfb' := Hfb
  icases Hfb' with ⟨%v, Hfb'⟩
  iunfold srvFieldsBuilt at Hfb'
  icases Hfb' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, #HmidF, #Hli, -⟩
  isplitl
  · iunfold isServerBuiltCL
    iframe Hskeep
    iunfold srvBuiltRCL
    iframe % # ∗
  iunfold srvKVInvsC at Hkvi
  icases Hkvi with ⟨#Hkv, -⟩
  icombine Hmid HmidF gives %HmidEq
  ihave #Hli : leadCell (srvLeadAddr s) ρ.raft.raft.cl γn.id $$ []
  · rw [ReqNames.raft, Hρrd, HmidEq]; iexact Hli
  iframe Hmid Hrn Hli Hcv Hkv Hrvkb
  ipureintro; exact ⟨hm, Hρrd⟩

set_option maxHeartbeats 0 in
/-- Lift a verified internal start to public Start with the same families. -/
theorem EtcdServer.Start.wp_proofLinkF {pool : Bool} {lent : Option (SrvLent GF)} {IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat}
    {MSt : Cluster → ApplyNames → RNNames GF → IProp GF}
    {Chan : ApplyNames → GName → apply.KChan GF} {be : Loc → apply.AEnv GF → GName → IProp GF}
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)] [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (hStart : EtcdServer.start.spec (GF := GF) (hG := hG) lent IL links prs qo CIPc HkSp TMt tag0 MSt Chan be TMht)
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hAdj : EtcdServer.adjustTicks.spec (GF := GF) (hG := hG))
    (hPub : EtcdServer.publishV3.specAfter (GF := GF) (hG := hG) true)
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
    -- (#99 boot6) the running checks' specs (`Start.wp_proofLink`'s); `CompactHashCheck`'s only with the pool,
    -- the only case where a check runs
    (hPC : corruptionChecker.PeriodicCheck.spec (GF := GF) (hG := hG))
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG)) (hP : mvcc.api.persistent.law (GF := GF)) (ready : Bool := false)
    (high : Option (List EntryModel) := none) :
    EtcdServer.Start.specF (GF := GF) (hG := hG) lent IL links prs qo CIPc HkSp TMt tag0 MSt Chan be TMht ready high
      pool := by
  intro K nv s γ ci TM γa E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N
  wp_start as ⟨%hC, #HexReady, Hb, Htok, Hlg, Hlgm, Hsv, Hoff, Hlgd, Hrc⟩
  -- (rdslot) `monitorDowngrade`'s `lgMu` slot; `adjustTicks`'s transport slot and switch
  iunfold srvMonitorRes at Hlgd
  icases Hlgd with ⟨Hlgd, HtrA, #Hie, HvmR⟩
  obtain ⟨hm, hRB, Hrb, Hai0⟩ := hC
  icases isServerBuiltCL_startFactsF lent (.on γa) s γ ci TM E ρ γr (k0 := k0) Er γn b ai₀ at₀ c₀ x₀ N
    (rnWalTokLM K γn (srvRAddr s)) (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) qo
    (TMt γr.raft.raft.cl tag0) HkSp (CIPc γr.raft.raft.cl) (MSt γr.raft.raft.cl γ γn) Chan be
    (TMht γr.raft.raft.cl tag0) $$ Hb with ⟨Hb, #HmidS, %HmidcR, #HrnS, #HleadI, -, -, #HrvkS⟩
  obtain ⟨HmidcS, Hρrd⟩ := HmidcR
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
  iapply fupd_wp
  imod startFloor s E ρ high $$ Hrc with ⟨Hrc, #Hhigh⟩
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hch, Hattr, Hlt, HRD, Hll⟩
  imod srvReadyCh_after s (readyPublished E ρ (readyPrefix high)) $$ Hch with ⟨Hafter, #Hrecv⟩
  imodintro
  ihave Hrc : srvPublishResAfter s E ρ true $$ [Hafter Hattr Hlt HRD]
  · iunfold srvPublishResAfter
    iexists readyPrefix high
    iframe Hhigh Hafter Hattr Hlt HRD
    ipureintro; intro hf; cases hf
  wp_apply wp_GoAttach_tokT hGA s γg _ (srvPublishResAfter s E ρ true) $$ [Hgr Hrc] as Hgr
  · iframe Hgr Hrc
    iintro !> %Φ' ⟨Hrc, Hrun, Htf⟩ HΦ'
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htf with ⟨G1, Gt2⟩
    (try wp_auto)
    wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) vq.electionTicks vq.tickMs $$ [] as %d -
    · iframe #
    -- (prove-ps2-srvgoroutines, 2026-11-24) with the read view and the request names' credential
    wp_apply hPub γr.kv.au s _ E { wait := γw, rd := ρ.rd, lw := ρ.lw } γr $$ [Hrc G1] as G1
    · rw [show srvPublishResAfter s E { ρ with wait := γw } true = srvPublishResAfter s E ρ true from rfl]
      iframe #; iframe Hrc G1
      isplitr
      · ipureintro; exact ⟨hau, Hρrd⟩
      iapply srvMonitorPermitM_of γr.kv.au s E { wait := γw, rd := ρ.rd, lw := ρ.lw } γn.id HmidcS; iframe Hreq HlgOk HmidS
    iapply HΦ'
    iframe Hrun
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe
  -- `s.purgeFile` (wal-link L2): over `GoAttach`'s protocol and its goroutine's tokens, with no WAL
  -- purge (`srvMonitorsOff`'s `MaxWALFiles`)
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
  iframe Hreq Hrd Hgr Hlg Hrds Hpo Hwgs Hlcs
  isplitr
  · cases ready
    · simp only [Bool.cond_false]; iexact Hlb
    · simp only [Bool.cond_true]; iframe Hlb Hrecv
  cases pool <;> cases nv <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | itrivial
    | (iexists γg, dd
       isplitl [Htks]
       · first
           | iexact Htks
           | (iunfold srvServeKit; iframe Htks; ipureintro; exact hP.2.2.2.2.2.2.2.1)
       · iexact Hright)

open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

private theorem wp_publishRequest [HasExt reflectExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.raftRequest.specFloor (GF := GF) (hG := hG) true :=
  EtcdServer.raftRequest.wp_proofFloor true
    (EtcdServer.processInternalRaftRequestOnce.wp_proofFloor true
      EtcdServer.wp_getAppliedIndex EtcdServer.wp_getCommittedIndex EtcdServer.wp_FeatureEnabled
      wp_exceedsRequestLimit idutil.Generator.wp_Next EtcdServer.wp_AuthInfoFromCtx wp_getRequestType
      proto.wp_MarshalIRR config.ServerConfig.wp_ReqTimeout trace.wp_SpanFromContext
      EtcdServer.wp_parseProposeCtxErr context.wp_ErrDone strconv.wp_FormatBool time.Duration.wp_Seconds
      prometheus.HistogramVec.wp_WithLabelValues)
    trace.wp_SpanFromContext context.wp_ValueStartTime traceutil.Trace.wp_GetStartTime
    traceutil.Trace.wp_SetStartTime traceutil.Trace.wp_InsertStep traceutil.Trace.wp_LogIfLong

/-- The public wrapper linked to the monitor and startup implementations. -/
theorem EtcdServer.wp_StartL_of_startF [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    {links : ReadNames → Nat → GName → TLink GF}
    {prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF}
    {L : SrvLent GF} {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat}
    {MSt : Cluster → ApplyNames → RNNames GF → IProp GF}
    {Chan : ApplyNames → GName → apply.KChan GF} {be : Loc → apply.AEnv GF → GName → IProp GF}
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)] [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hStart : EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo
      CIPc HkSp TMt tag0 MSt Chan be TMht) (ready : Bool := false)
    (high : Option (List EntryModel) := none) (pool : Bool := false)
    -- (#99 boot6) `CompactHashCheck`'s spec, not linked yet: needed only with the pool
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) := by intro h; cases h) :
    EtcdServer.Start.specF (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo
      CIPc HkSp TMt tag0 MSt Chan be TMht ready high pool :=
  EtcdServer.Start.wp_proofLinkF (pool := pool) (lent := some L) (IL := srvStopLeft) links prs qo
    hStart EtcdServer.wp_GoAttach EtcdServer.wp_Logger
    EtcdServer.wp_adjustTicks
    (EtcdServer.publishV3.wp_proofAfter true EtcdServer.wp_MemberID EtcdServer.wp_Logger wp_publishRequest
      types.ID.wp_String membership.RaftCluster.wp_ID zap.wp_String zap.wp_Duration zap.wp_Error
      zap.Logger.wp_Info zap.Logger.wp_Warn _root_.Perennial.fmt.wp_Sprintf _root_.Perennial.strings.wp_Join)
    config.ServerConfig.wp_ReqTimeout EtcdServer.wp_purgeFile
    wp_monitorFileDescriptor EtcdServer.wp_monitorClusterVersions EtcdServer.wp_monitorStorageVersion
    read.Read.wp_LinearizableReadLoop EtcdServer.wp_monitorKVHash EtcdServer.wp_monitorCompactHash
    EtcdServer.wp_monitorDowngrade EtcdServer.wp_leasePrimaryLoop corruptionChecker.wp_PeriodicCheck hCHC mvcc.api.mvccApi_persistent_law_holds ready high

end proof
end EtcdGrove
end Perennial
