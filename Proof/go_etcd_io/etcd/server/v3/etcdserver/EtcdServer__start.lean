/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__start.lean`. Lean-first (no Rocq
counterpart); see `InvStart.lean`.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.CtxLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__start
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__run
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Cluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.pkg.v3.wait.New
public import Spec.go_etcd_io.etcd.pkg.v3.wait.NewTimeList
public import Spec.go_etcd_io.etcd.pkg.v3.wait.timeList__Wait
public import Spec.go_etcd_io.etcd.pkg.v3.wait.timeList__Trigger
public import Spec.go_etcd_io.etcd.pkg.v3.notify.NewNotifier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.NewRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmRaise
public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeListIfc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadRaft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Perennial.Proof.context
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.types
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterVerApp
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart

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
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

set_option hygiene false in
/-- `lg.Info(msg, fields...)`: the fields' slice literal, then `Info` (`hInfo`, `Hlgn`). -/
local macro "start_info" : tactic => `(tactic| (
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo _ _ _ $$ []
  · iframe #
  (try wp_auto)))

/-- (ledger "Amendment D1 start at the families") `srvFieldsBuilt_persistent` at any meta family `TMs` and any
persistent hook triple `HkS` (local: `start.wp_proofLinkF`'s `#Hfb`). -/
private instance srvFieldsBuilt_persistentF (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γk : KVNames) (γr0 : SrvRaft) (lw : GName) (v : SrvFields)
    (PrW : GMap GoString backend.BktData → IProp GF)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [hHk : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] (TMh : ApplyNames → TMFam GF) :
    Persistent (srvFieldsBuilt s γ ci cl TM E γk γr0 lw v PrW TMs HkS TMh) := by
  unfold srvFieldsBuilt; infer_instance
  try dsimp only [SrvLent.tmhOpt]

/-- (ledger "Amendment D1 start at the families") **`start`'s meta-snapshot law at the defaults**: the built row's
meta-snapshot is `run`'s at every generation's family (one family) and the seed is `True`. -/
theorem startMSLaw_default (cl : Cluster) (γ : ApplyNames) (γn : RNNames GF) :
    srvMetaSnap (GF := GF) cl γ ⊢
      (∀ _tag : Option Nat, srvMetaSnap (GF := GF) cl γ (@metaTMR _ _ _ _ _ cl)) ∗ iprop(True) := by
  iintro #H
  isplitr
  · iintro %_; iexact H
  ipureintro; trivial

/-- Project the lessor information from the initial snapshot resources
before transferring the snapshot ticket to the apply thread. -/
theorem srvSnapROM_leaseSite (lent : Option (SrvLent GF)) (s ci : Loc)
    (E : apply.AEnv GF) (γr : ReadNames) :
    srvSnapROM (GF := GF) lent s ci E γr ⊢ srvLeaseSite s E := by
  iintro #Hro
  ihave ⟨%Rm, #H⟩ := srvSnapROM_ex lent s ci E γr $$ Hro
  iunfold srvSnapROL at H
  icases H with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d,
    %Hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Half, -, #Hlpf, -, -, -, -, -, -, -, #Hcfg, #Hmt,
    -, -, -, -, #Hinv, -, -, -, -, #HregNew, -⟩
  obtain ⟨htie, -, -, -, -, -, -, -, -, -, -, hlp, -, -, hRO, -⟩ := Hp
  iunfold srvLeaseSite
  iexists d, al, ast, lp, cl, (membership.memUrls (memBoot γr.raft.raft.boot))
  iframe Half Hlpf Hcfg Hmt Hinv HregNew
  ipureintro; exact ⟨htie, hlp, hRO⟩

set_option maxHeartbeats 0 in

/-- **`start.spec`**, in both auth modes (the auth component's 2c, 2026-11-04: one proof over the
component `C`; until then `wp_proofOff` and `wp_proofOn`, one per mode): the views at `C.isOn`,
the read side from the component's row (`acRes_read`), the compactor's run with auth off only
(`compactorRun`), `run` from `isServerRunC C`. -/
theorem EtcdServer.start.wp_proofLinkF {lent : Option (SrvLent GF)} {IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF}
    -- (ledger "Amendment D1 start at the families") the families, from `hRun` and the statement (implicit: the
    -- callees are passed positionally); the law `hMS` last (`wp_proofLink`: the defaults)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat}
    {MSt : Cluster → ApplyNames → RNNames GF → IProp GF} {MirS : ApplyNames → RNNames GF → IProp GF}
    {Chan : ApplyNames → GName → apply.KChan GF} {be : Loc → apply.AEnv GF → GName → IProp GF}
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)] [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZU : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWN : wait.New.spec (GF := GF) (hG := hG))
    (hTL : wait.NewTimeList.spec (GF := GF) (hG := hG))
    (hTLW : wait.timeList.Wait.spec (GF := GF) (hG := hG))
    (hTLT : wait.timeList.Trigger.spec (GF := GF) (hG := hG))
    (hNR : read.NewRead.spec (GF := GF) (hG := hG))
    (hNN : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hCl : EtcdServer.Cluster.spec (GF := GF) (hG := hG))
    (hRCID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hVS : semver.Version.String.spec (GF := GF) (hG := hG))
    (hVC : version.Cluster.spec (GF := GF) (hG := hG))
    (hGW : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (hRun : EtcdServer.run.spec (GF := GF) (hG := hG) lent IL links prs qo CIPc HkSp TMt tag0 MirS Chan be TMht)
    (hAW : EtcdServer.ApplyWait.spec (GF := GF) (hG := hG))
    (hDone : EtcdServer.Done.spec (GF := GF) (hG := hG))
    (hStop : EtcdServer.Stopping.spec (GF := GF) (hG := hG))
    (hLC : EtcdServer.LeaderChanged.spec (GF := GF) (hG := hG))
    (hFC : EtcdServer.FirstCommitInTermNotify.spec (GF := GF) (hG := hG))
    (hNRID : EtcdServer.NextRequestID.spec (GF := GF) (hG := hG))
    (hRT : EtcdServer.RequestTimeout.spec (GF := GF) (hG := hG))
    (hAI : EtcdServer.AppliedIndex.spec (GF := GF) (hG := hG))
    (hRSt : raftNode.ReadState.spec (GF := GF) (hG := hG))
    (hRI : raftNode.ReadIndex.spec (GF := GF) (hG := hG))
    -- (#89 piece F, 2026-12-24) the alarm goroutine's request (`srvAlarmRaiseOk`)
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    -- (srvloops2, 2026-11-21) raft's `node.Status`, for the leadership check's view (`srvLeadCheckOk`)
    (hSt : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Status.spec (GF := GF) (hG := hG))
    -- (#102 item 6, C0, 2026-12-22) the store readers' split, for the hash monitors' two
    (hRdS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hMS : ∀ cl γ γn, MSt cl γ γn ⊢ (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (TMt cl tag)) ∗ MirS γ γn) :
    EtcdServer.start.spec (GF := GF) (hG := hG) lent IL links prs qo CIPc HkSp TMt tag0 MSt Chan be TMht := by
  intro K s γ ci TM γa E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N
  let C : AuthC := .on γa
  wp_start as ⟨%hC, #HexReady, Hb⟩
  obtain ⟨hm, hRB, Hrb, Hai0⟩ := hC
  have hm : E.authMode = C.mode := hm
  have hon : E.authOn = true := by rw [apply.AEnv.authOn_eq, hm]; rfl
  iunfold isServerBuiltCL at Hb
  icases Hb with ⟨Hb, Hskeep⟩
  iunfold srvBuiltRCL at Hb
  iNamed Hb
  irename Hcancel => Hcancel0
  ihave #Hfb' := Hfb
  icases Hfb' with ⟨%fv, #Hfv⟩
  ihave #Hfv' := Hfv
  iunfold srvFieldsBuilt at Hfv'
  icases Hfv' with ⟨#Hlgf, #Hlgn, -, %HenvF, -, -, -, #Hfcf, -, #Hclf, -, -, -, #Hmidf, -, -, -, -, -, -,
    #Hlci⟩
  -- the cluster's id (the request path's view of the same `s.cluster`)
  ihave #Hreqb' := Hreqb
  icases Hreqb' with ⟨%vq0, #Hvq0⟩
  iunfold srvReqBuiltM at Hvq0
  icases Hvq0 with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, #Hclq, -, #Hpq, -⟩
  icombine Hclf Hclq gives %Hcleq
  iunfold srvPeersOk at Hpq
  icases Hpq with ⟨#Hcidq, -, -⟩
  wp_auto
  wp_apply hLg s fv.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe Hlgf; iframe Hlr Hlgn
  icases Hsc with ⟨%sc0, Hsc⟩
  icases Hscu with ⟨%scu0, Hscu, %Hscu0⟩
  wp_auto
  -- the snapshot defaults
  wp_join iprop(∃ n : w64, srvSnapCountAddr s ↦ n ∗ s_ptr ↦ s ∗ lg_ptr ↦ fv.lg) with [Hsc s lg]
    as ⟨%sc1, Hsc, s, lg⟩
  · wp_apply hZU as %f1 -
    wp_apply hZU as %f2 -
    start_info
    wp_join_done
  -- (auth-lease S4) in the no-snapshot mode `SnapshotCatchUpEntries` stays at least the receipts'
  -- bound: at `0` the mode is off or the bound `0`, below the default
  wp_join iprop(∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝ ∗ s_ptr ↦ s ∗ lg_ptr ↦ fv.lg)
    with [Hscu s lg]
    as ⟨%scu1, Hscu, %Hscu1, s, lg⟩
  · wp_apply hZU as %f1 -
    wp_apply hZU as %f2 -
    start_info
    simp only [DefaultSnapshotCatchUpEntries]
    wp_auto
    wp_join_done
    iexists _
    iframe
    ipureintro; intro hm
    have h := Hscu0 hm; have : uint.Z (W64 0) = 0 := rfl
    word
  · -- `SnapshotCatchUpEntries` kept
    iexists scu0
    iframe
    ipureintro; exact Hscu0
  ipersist Hsc
  ipersist Hscu
  -- `s.w = wait.New()`
  wp_apply hWN ρ.ids (reqWaitRM ρ E) as %w ⟨%γw, %RD, #Hwait, HRD⟩
  -- (linkv-txn stage B1) the member's registry, in the cluster's registries' map
  imod idWaitTok_set ρ.ids γw $$ Hwtok with #Hwn
  icases Hw with ⟨%w0, Hw⟩
  wp_auto
  -- `s.applyWait = wait.NewTimeList()`
  imod monoNatLbOwn_0 γr.applied with #H0
  ihave #Hmono : waitMono (appliedAtLeast (GF := GF) γr) $$ []
  · iunfold waitMono
    iintro !> %d %d' %Hle H
    iunfold appliedAtLeast at H
    iunfold appliedAtLeast
    iapply monoNatLbOwn_le _ (by word) $$ H
  wp_apply hTL (appliedAtLeast γr) $$ [] as %tl #Htl
  · iframe Hmono
    iunfold appliedAtLeast
    rw [show uint.nat (W64 0) = 0 by word]
    iexact H0
  icases Haw with ⟨%aw0, Haw⟩
  wp_auto_lc 1
  -- (auth-schema-fix S1 option A) `s.applyWait` set: the token provider's readiness fired
  ipersist Haw
  ihave #Hpwait : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait $$ []
  · iPkgInit
  ihave #Hwt := isWaitTime_of_timeList hTLW hTLT tl (appliedAtLeast γr) $$ [$Hpwait $Htl]
  imod (srvTpPend_fire s E.authMode _ (appliedAtLeast γr)) $$ [$Htpp $Haw $Hwt $Hlc1] with #Hrdy
  -- (R2c-4) the stop's: the configuration's data directory (the slot's), the right's claim
  iunfold srvStop.slotL at Hskeep
  icases Hskeep with ⟨%cfgk, %γkp, Hkeep, %hSTk⟩
  icases srvStop.dataDirFieldL lent s cfgk E γn γkp _ $$ Hkeep with ⟨#Hddf, Hkeep⟩
  imod token_alloc with ⟨%cs, Hcs⟩
  -- `s.done`, `s.stop`, `s.stopping`: `done`'s close announces the stopped server's image,
  -- escrowed for the claim (`srvDoneInv`; R2c-4: until then `True`)
  wp_apply chan.wp_make1 (V := Unit) as %dch %γd ⟨#Hdch, %Hdcap, Hdo⟩
  imod alloc_broadcast_chan (E := ⊤) (srvDoneInvG (srvStopImgL IL lent ρ γn cfgk.DataDir') cs) γd dch
    $$ Hdch Hdo with Hdc
  icases Hdone with ⟨%d0, Hdone⟩
  wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %stc %γst ⟨#Hstc, %Hstcap, Hsto⟩
  icases Hstop with ⟨%st0, Hstop⟩
  wp_auto
  -- `if s.stopping == nil`: `NewServer` made it
  iunfold srvStoppingBuilt at Hstopping
  icases Hstopping with ⟨%sgc, %γsg, %Hsgn, Hstopping, Hsg⟩
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hsgn
  -- `s.ctx, s.cancel = context.WithCancel(context.Background())`
  ihave #Hpctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_apply context.wp_Background
  -- (R8, 2026-11-07) with its trace and span facts (`traceutil.wp_WithCancelBackground_noTrace`:
  -- the revocation's `LeaseRevoke` takes the span fact, `srvRevokeCtx`)
  wp_apply traceutil.wp_WithCancelBackground_noTrace $$ [] as %cctx %γcx %cancel
    ⟨#Hcancel, #Hcctx, -, #Hcspan, #Hcst, #Hclib, #Hcfrom, #Hinner⟩
  iunfold context.cancelSpec at Hcancel
  icases Hctx with ⟨%ctx0, Hctx⟩
  icases Hcancel0 with ⟨%cn0, Hcancel0⟩
  wp_auto
  ipersist Hw
  ipersist Hdone
  ipersist Hstop
  ipersist Hstopping
  ipersist Hctx
  ipersist Hcancel0
  -- `s.read = read.NewRead(s, &s.r)`
  icases ownBroadcastChan_open _ _ _ _ $$ Hdc with ⟨%γdi, #Hdint, Hdtok⟩
  ihave #HdcU : ownBroadcastChan (GF := GF) dch γd
      (srvDoneInvG (srvStopImgL IL lent ρ γn cfgk.DataDir') cs) .Unknown $$ []
  · iapply ownBroadcastChan_close _ _ _ _ γdi; iframe Hdint
  ihave Hdc := ownBroadcastChan_close _ _ _ .Pending γdi $$ [$Hdint $Hdtok]
  ihave #Hdok : srvDoneOk (GF := GF) (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s) $$ []
  · iunfold srvDoneOk
    iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
    isplitr
    · ipureintro; rfl
    iunfold srvChanOk
    iintro !> %Φ' !> - HΦ'
    wp_apply hDone s dch $$ []
    · iframe Hdone
    iapply HΦ'
    iexists _
    iunfold bcastChan
    iexists γd
    iexact HdcU
  icases Hnot with ⟨%x0, Hnot⟩
  ihave #Hprd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
  · iPkgInit
  wp_apply hNR _ _ γr x0 (kvStM γr.kv.au γr.kv) $$ [Hnot] as %rd ⟨#Hisrd, #Hrlp, Hrslots⟩
  · iframe Hdok Hcci; iframe Hnot
  icases Hread with ⟨%rd0, Hread⟩
  wp_auto
  ipersist Hread
  -- `s.leaderChanged = notify.NewNotifier()`
  ihave #Hpnot : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  wp_apply hNN as %lcn ⟨#Hlcn, Hlcslots⟩
  icases Hlc with ⟨⟨%lc0, Hlc⟩, Hlso⟩
  wp_auto
  ipersist Hlc
  -- (lease timing S5 stage B, 2026-12-06) `s.leasePrimaryKickC = make(chan struct{}, 1)`: a buffered
  -- channel nothing closes (`kickStateOk`)
  iunfold srvLeaseStartOwn at Hlso
  icases Hlso with ⟨⟨%kc0, Hkick⟩, ⟨%pc0, Hconf⟩⟩
  wp_apply chan.wp_make2 (V := Unit) (W64 1) as %kc %γk ⟨#Hkc, %Hkcap, Hkown⟩
  · ipureintro; word
  imod (inv_alloc srvLeasePrimaryN ⊤ iprop(∃ st : ChanState Unit, ownChan γk Unit st ∗ ⌜kickStateOk st⌝))
    $$ [Hkown] with #Hkinv
  · inext; iexists _; iframe Hkown; ipureintro
    by_cases h : (W64 1) = W64 0 <;> simp [h, kickStateOk]
  (try wp_auto)
  ipersist Hkick
  -- `s.leaseConf.Store(&leaseConfirmation{done: make(chan struct{})})`: a fresh confirmation, its `done`
  -- a close-once channel with its token (`confPtrOk`, as `confirmLeaseClaim`'s)
  wp_apply +noauto chan.wp_make1 (V := Unit) as %dc %γc ⟨#Hch, -, Hown⟩
  imod (token_alloc (GF := GF)) with ⟨%γt, Htok⟩
  imod (inv_alloc lease.onceChanN ⊤ (lease.onceChanInv γc γt)) $$ [Hown] with #Hoi
  · inext; iunfold lease.onceChanInv; iexists .Idle; dsimp only; iframe Hown
  ihave #Hrecv : lease.onceRecv (GF := GF) dc γt $$ []
  · iunfold lease.onceRecv; iexists γc; iframe Hch Hoi
  (try wp_auto)
  -- the confirmation, allocated by `wp_auto` (goose binds it to `$a0`)
  irename «$a0» => Hp
  ipersist Hp
  (try wp_auto)
  ihave #Hpatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_apply_core (sync.atomic.Pointer.wp_Store (T' := leaseConfirmation) leaseConfirmation.ty _ _) $$ [] [-]
  · iexact Hpatomic
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists _
  iframe Hconf
  iintro Hconf
  imod Hmask with _
  imodintro
  imod (inv_alloc srvLeasePrimaryN ⊤ iprop(∃ pc : Loc,
      sync.atomic.ownPointer (T' := leaseConfirmation) (srvLeaseConfAddr s) (DFrac.own 1) pc ∗ confPtrOk γr.kv pc))
    $$ [Hconf Htok] with #Hcinv
  · inext; iexists «$a0_ptr»; iframe Hconf
    iunfold confPtrOk; iright; iexists _, γt; iframe Hp Htok Hrecv
    -- (#90 S7b, pg40) the start's confirmation is of claim `0`: no stamp to carry
    iintro %_ %hc
    exact absurd rfl hc
  ihave #Hlcf : srvLeaseConfInv (GF := GF) γr.kv s $$ []
  · iunfold srvLeaseConfInv
    iframe Hcinv
    iexists kc, γk
    iframe Hkick Hkc Hkinv
  (try wp_auto)
  -- the start's log line (and the cluster version gauge, if the version is known)
  ihave #Hcv' := Hcv
  iunfold clusterVersionOk at Hcv'
  icases Hcv' with ⟨%clv, #Hclv, -, #Hcvt⟩
  icombine Hclf Hclv gives %Hclveq
  subst Hclveq
  -- (AR-8) the apply thread's share of the cluster's version slot, borrowed from its built resources
  -- (the apply loop not started yet) for the three `ClusterVersion()` calls, given back after them
  ihave ⟨%γv, %bv, Htok, HBrBack⟩ := srvBuiltRestartRL_verApp HenvF _ _ _ _ _ _ _ _ _ qo (TMt γr.raft.raft.cl tag0) Chan be
    (TMht γr.raft.raft.cl tag0) $$ HBr
  ihave Htok : membership.rcVerTok (GF := GF) fv.cluster (some (γv, bv)) $$ [Htok]
  · rw [membership.rcVerTok_some]; iexact Htok
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗
        globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
        (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
        (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨#Hverv, -⟩
  ihave #Hpmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hmi : (go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpmem
  icases Hmi with ⟨⟨%cvm, #Hcvm, %Hcvml⟩, -⟩
  ihave #Hptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hpsemver : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hpprom : isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  wp_join at next with [s lg Htok]
  · wp_bind (App (Val #(methods (go.GoType.PointerType EtcdServer.ty) go!"ClusterVersion" #s))
      (Val #()))
    iapply Hcvt $$ %(some (γv, bv)) [Htok]
    · iexact Htok
    inext
    iintro %cv Hcvr
    icases Hcvr with ⟨Hcvr, Htok, %Hret⟩
    wp_auto
    wp_if_destruct
    · -- not known: the log line without the cluster's id and version
      wp_apply hMID s fv.memberID $$ []
      · iframe Hmidf
      wp_apply hIDS as %ids1 -
      wp_apply hZS as %f0 -
      wp_apply hZS as %f1 -
      wp_apply hZS as %f2 -
      start_info
      wp_join_done
    -- known: the log line with the cluster's id and version, and the gauge
    icases Hcvr with (%Hcv0 | ⟨-, -⟩)
    · exact absurd Hcv0 Hif
    have hbv : bv = true := by
      cases bv
      · exact absurd ((Hret _ _ rfl).2 rfl) Hif
      · rfl
    wp_apply hMID s fv.memberID $$ []
    · iframe Hmidf
    wp_apply hIDS as %ids1 -
    wp_apply hZS as %f0 -
    wp_apply hZS as %f1 -
    wp_apply hCl s fv.cluster $$ []
    · iframe Hclf
    wp_apply hRCID fv.cluster vq0.cid $$ []
    · rw [Hcleq]; iframe Hcidq
    wp_apply hIDS as %ids2 -
    wp_apply hZS as %f2 -
    wp_bind (App (Val #(methods (go.GoType.PointerType EtcdServer.ty) go!"ClusterVersion" #s))
      (Val #()))
    iapply Hcvt $$ %(some (γv, bv)) [Htok]
    · iexact Htok
    inext
    iintro %cv1 Hcv1
    icases Hcv1 with ⟨Hcv1, Htok, %Hret1⟩
    icases Hcv1 with (%Hcv1 | ⟨%Hcv1, ⟨%xv1, #Hxv1, -⟩⟩)
    · exact absurd ((Hret1 _ _ rfl).1 Hcv1) (by simp [hbv])
    (try wp_auto)
    wp_apply hVS
    wp_apply hVC as %cvs1 -
    wp_apply hZS as %f3 -
    start_info
    wp_bind (App (Val #(methods (go.GoType.PointerType EtcdServer.ty) go!"ClusterVersion" #s))
      (Val #()))
    iapply Hcvt $$ %(some (γv, bv)) [Htok]
    · iexact Htok
    inext
    iintro %cv2 Hcv2
    icases Hcv2 with ⟨Hcv2, Htok, %Hret2⟩
    icases Hcv2 with (%Hcv2 | ⟨%Hcv2, ⟨%xv2, #Hxv2, -⟩⟩)
    · exact absurd ((Hret2 _ _ rfl).1 Hcv2) (by simp [hbv])
    (try wp_auto)
    wp_apply hVS
    have Hvs2 := semver.semverStr_render xv2
    wp_apply hVC as %cvs2 %Hcvs2
    wp_apply wp_map_make1 (K := GoString) (V := GoString) as %lm Hlm
    wp_apply wp_mapInsert go.string lm _ go!"cluster_version" cvs2 $$ [$Hlm] as Hlm
    wp_apply Hcvml.2 lm _ _ $$ [Hlm] as %g ⟨%gi, %Hg, #Hgset, -⟩
    · iframe Hlm; ipureintro
      exact (prometheus.labelMapOk_one _ _ (utf8Valid_of_ascii _ (Hcvs2 Hvs2)))
    subst Hg
    wp_auto
    wp_bind (App (Val #(methods gi.ty go!"Set" gi.v)) (Val #(W64 4607182418800017408)))
    iapply Hgset $$ %(W64 4607182418800017408) []
    · itrivial
    inext
    iintro -
    wp_auto
    wp_join_done
  -- (AR-8) the version share back to the apply thread's resources
  ihave HBr := HBrBack $$ %bv [Htok]
  · rw [← membership.rcVerTok_some]; iexact Htok
  -- `GoAttach`'s protocol
  icases ownStopChan_pending_unknown _ _ _ $$ Hsg with ⟨Hsg, #HsgU⟩
  ihave #HrP := srvRevokeBuilt_raftPool s E $$ Hrvkb
  imod goAttach_init s sgc γsg (GoInterface.ok cctx) fv.lg
    (by unfold backend.rdPoolN at Hbound; omega) $$ Hstopping Hsg Hwg HwgMu
    Hctx Hlgf Hlgn HrP with ⟨%γg, #Hgok, Hclose, Hh, Hwgs⟩
  -- `stop`: the stop requests (`srvStopReq`, what `HardStop` sends; R2c-4: until then `False`)
  -- with the stop's hold (`goHold`; #102 item 6, 2026-12-27)
  imod start_bag (V := Unit) (fun _ => iprop(goHold γg ∗ srvStopReqK (lent.isNone && K) s E ρ cfgk.DataDir' γn.wal.stop)) _ stc γst (by trivial)
    $$ Hstc Hsto with #Hstb
  -- the stop's slot, for `run`'s shutdown, less the hash monitors' two store readers and the requests'
  ihave Hskeep : srvStop.slotL (GF := GF) lent s E γn Er $$ [Hkeep]
  · iunfold srvStop.slotL
    iexists cfgk, γkp
    iframe Hkeep
    ipureintro; exact hSTk
  icases srvStop.slotL_lend hRdS lent s E γn Er $$ Hskeep with ⟨Hreqs, Hm1, Hm2, Hskeep⟩
  -- (R2c-4) the right to stop the server: the channels, the claim, the data directory's field
  ihave Hright : iprop(∃ dd : GoString, srvStopRightG (GF := GF) s γg E ρ dd (srvStopImgL IL lent ρ γn dd)
      (srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop))
      $$ [Hcs Hh]
  · iexists cfgk.DataDir'
    iunfold srvStopRightG
    iexists stc, dch, γst, γd, cs
    iframe Hh Hcs
    iframe #
  icases replicate_take2 _ _ sync.actualMaxReaders_ge_2 $$ Hwgs with ⟨Hwg1, Hwg2, Hwgs⟩
  -- (revoke-open, 2026-11-06) the outer pool's `wgMu` slots
  icases replicate_takeN _ srvRevokePoolN _ (by
      unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide)
    $$ Hwgs with ⟨HwgB, Hwgs⟩
  -- (#102 item 6, 2026-12-27) the requests', for `attach`, at the server's names
  icases replicate_takeN _ srvRevokePoolN _ (by
      unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide)
    $$ Hwgs with ⟨HwgR, Hwgs⟩
  rw [show Int.toNat sync.rwmutex.actualMaxReaders - 2 - srvRevokePoolN - srvRevokePoolN =
    Int.toNat sync.rwmutex.actualMaxReaders - 2 - 2 * srvRevokePoolN by omega]
  ihave Hwg1 : srvWgReader s $$ [Hwg1]
  · iunfold srvWgReader; iexists γg; iexact Hwg1
  ihave Hwgs := replicate_map _ (srvWgReader s) (srvGoAttachOk s γg) _ $$ [$Hgok $Hwgs]
  · iintro ⟨-, Hslot⟩
    iunfold srvWgReader
    iexists γg
    iexact Hslot
  iunfold srvBuiltRestartRL at HBr
  icases HBr with ⟨%P, %HPa, ⟨%ms, #Hms, Hsnap⟩, Hloop, Happly, Happ, Hso⟩
  -- (D22 J1b) the snapshot path's resources to the apply thread, its persistent bundle to `run`
  -- (restart S6, CP2: from the restart point's `srvSnapOwn`, route (C) at the ghost index
  -- `ai₀ + |γn.a0| = g₀`)
  icases srvSnapOwnL_ro lent s ci E γr γ _ $$ Hso with ⟨Hso, #Hsnapb⟩
  ihave #Hsite := srvSnapROM_leaseSite lent s ci E γr $$ Hsnapb
  -- the views `run` needs
  ihave #HkviM := (srvKVInvsM_C (GF := GF) C s E γr).2 $$ Hkvi
  ihave #Hsrv : isServerC C s γ ci TM E { ρ with wait := γw } γr (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls)
      (CIPc γr.raft.raft.cl) HkSp (TMt γr.raft.raft.cl tag0)
      (SrvLent.tmhOpt lent (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0)) $$ []
  · iunfold isServerC
    iframe Hci
    isplitr
    · ipureintro; exact Hρrd
    isplitr
    · iexact Hlp
    isplitr
    · iexists { fv with w := w }
      ihave #Hfv2 := Hfv
      iunfold srvFieldsBuilt at Hfv2
      icases Hfv2 with ⟨#F1, #F2, %F5, %F5o, #F6, #F7, #F8, #F9, #F10, #F11, #F12, #F13,
        #F14, #F15, #F16, #F17, #F18, #F19, #F20⟩
      iunfold srvFieldsAtM
      have hk : ({ ρ with wait := γw } : ReqNames).kv = γr.kv := by subst Hρrd; rfl
      rw [hk]
      iframe F20 F19 F18 F17 F16 F15 F14 F13 F12 F11 F10 F9 F8 F7 F6 F1 Hw
      isplitr
      · iexact F2
      isplitr
      · iunfold waitInvM
        isplitr
        · iexists RD
          have hwr : reqWaitRM (GF := GF) { ρ with wait := γw } E = reqWaitRM ρ E := rfl
          rw [hwr]
          iexact Hwait
        iexact Hwn
      first
        | (ipureintro; exact ⟨F5, by subst Hρrd; exact F5o⟩)
        | (isplitr
           · ipureintro; exact F5
           ipureintro; subst Hρrd; exact F5o)
    isplitr
    · iunfold srvAtomicsC
      iframe Hti Hkvi Hai
    ihave #Hrb := Hreqb
    icases Hrb with ⟨%vq0, #Hvq0⟩
    iunfold srvReqBuiltM at Hvq0
    icases Hvq0 with ⟨#G1, #G2, #G3, -⟩
    isplitr
    · iunfold srvGenAt
      iexists vq0.gen
      iframe G1 G2
    iframe G3 Hsite
    ipureintro; exact ⟨Hbound, by rw [hm]; rfl⟩
  icases Hrunb with ⟨%vr, #Hvr⟩
  iunfold srvRunBuilt at Hvr
  icases Hvr with ⟨#Herf, #Herb, #Hcpf, #Hcpo, #Hstf, #Hssi, #Hltg⟩
  ihave #Hrf : srvRunFieldsAt s γr γg γcx ⟨vr.errorc, stc, dch, cancel, vr.compactor, vr.stats, lcn⟩
      iprop(goHold γg ∗ srvStopReqK (lent.isNone && K) s E ρ cfgk.DataDir' γn.wal.stop) $$ []
  · iunfold srvRunFieldsAt
    iframe Hltg Hstf Hssi Hcpo Hcpf Herb Herf Hgok Hlc Hlcn Hcancel0 Hstop Hdone Hstb Hci' Hlcf
    iunfold context.cancelSpec
    iexact Hcancel
  -- the apply thread's resources
  -- (restart S4) the restart point: `P`, the storage's snapshot at `|P|`, the tokens at `P`, the apply
  -- thread's resources at the backend's ghost log `γn.a0`, Go's index `|P|`
  iunfold applyBuiltR at Happ
  icases Happ with ⟨%st₀, %a, %t, %f, %g₀, %sa₀, Hth, %Hlo, Hbe, %Hbt, Hca, Hrt, Halg, Hbm, Hrdk, Hbo,
    ⟨%ua, Hua, Hres, #Hfor, Hkv⟩, HRA, Hrdat, Hao, #Hlog, Hkr, Hrest, Hap, Hfs, Htok, #Hsup⟩
  -- the read side, from the component's row (`acRes_read`)
  icases acRes_read C s E ua sa₀ hm $$ Hres with ⟨Hres, #HaR⟩
  have hg₀ : ai₀ + W64 γn.a0.length = g₀ := by obtain ⟨-, -, h⟩ := Hlo; word
  rw [hg₀]
  ihave Hstart : srvRestartAtRL lent C s γ ci b E γr k0 ai₀ c₀ x₀ γw γn.a0 (W64 P.length) γn.t0 ρ.lw qo
      (TMt γr.raft.raft.cl tag0) Chan be (TMht γr.raft.raft.cl tag0) $$
      [Hth Hbe Hca Hrt Halg Hbm Hrdk Hbo Hua Hkv HRA Hres Hrdat Hao Hkr Hrest Hap Hfs Htok Hwg1 HRD Hso]
  · iunfold srvRestartAtRL
    iexists st₀, a, t, f, g₀, sa₀
    iframe Hth Hbe Hca Hrt Halg Hbm Hrdk Hao Hso Hfs Hwg1 Hlog Hkr Hrest Hap Htok Hsup
    isplitr
    · ipureintro; exact Hlo
    isplitr
    · ipureintro; exact Hbt
    iunfold srvApplyKVC
    iexists ua
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hfor
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hbo]
    · iexact Hbo
    isplitl [HRA]
    · iexact HRA
    isplitl [Hres]
    · iexact Hres
    isplitr [Hrdat]
    · iexists w, RD
      isplitr
      · iexact Hw
      isplitr
      · iapply isWait_waitOk $$ Hwait
      iexact HRD
    iexact Hrdat
  -- the views (before the compactor's run, whose precondition `NewServer` makes from them)
  icases Hreqb with ⟨%vq, #Hvq⟩
  iunfold srvReqBuiltM at Hvq
  icases Hvq with ⟨#Q1, #Q2, #Q3, #Q4, #Q5, #Q6, #Q7, #Q8, #Q9, #Q10, #Q11, #Q12, #Q13, #Q14,
    #Q15, #Q16, #Q17, #Q18, %Q19⟩
  -- (auth-schema-fix S1 option A) the store's request side, the provider ready
  ihave #Q11' := Q11 $$ Hrdy
  ihave #Hreq : isServerReqM γr.kv.au s E { ρ with wait := γw } $$ []
  · iapply (isServerReqM_split γr.kv.au s E _).2
    isplitl; rotate_left
    · isplitl
      · isplitl
        · iapply acRead_bound (GF := GF) C γa rfl s E $$ [$HaR $Hrdy]
        · ipureintro; rw [hm]; rfl
      · ipureintro; subst Hρrd; exact ⟨rfl, srvEnvOk_mt HenvF⟩
    iexists { vq with w := w, done := dch }
    iunfold srvReqFieldsAtM
    iframe Q18 Q16 Q15 Q14 Q13 Q12 Q11' Q10 Q9 Q8 Q7 Q6 Q5 Q4 Q3 Q2 Q1 Hdone Hw
    isplitr
    · iunfold waitInvM
      isplitr
      · iexists RD
        have hwr : reqWaitRM (GF := GF) { ρ with wait := γw } E = reqWaitRM ρ E := rfl
        rw [hwr]
        iexact Hwait
      iexact Hwn
    isplitr
    · iunfold srvDoneChan
      iexists γd, _
      iexact HdcU
    isplitr
    · iunfold srvIndexInvsM
      iexists γr
      iframe Hci' Hai
    have hmint : srvMintInv (GF := GF) { ρ with wait := γw } = srvMintInv ρ := rfl
    rw [hmint]
    iframe Q17
    -- (M2's apply side, item 19) the certificates' invariant, the apply side's (`srvKVInvsOff`)
    ihave #Hkvt := Hkvi
    iunfold srvKVInvsC at Hkvt
    icases Hkvt with ⟨-, #HkcI, -, -, -, -, -, -, -⟩
    have hkv : ({ ρ with wait := γw } : ReqNames).kv = γr.kv := by subst Hρrd; rfl
    have hrf : ({ ρ with wait := γw } : ReqNames).raft = γr.raft := by subst Hρrd; rfl
    rw [hkv, hrf]
    iframe HkcI
    ipureintro; exact Q19
  icases Hrdb with ⟨%vd, #Hvd⟩
  iunfold srvReadBuilt at Hvd
  icases Hvd with ⟨#R1, #R2, %R3, #R4, #R5, #R6, #R7, #R8, #R9, #R10, #R11, #R12, #R13⟩
  let awi : GoInterface :=
    interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.wait.timeList.ty) #tl
  -- (srvloops2, 2026-11-21) what the leadership check reads: the wrapper's `tickMu` pool and node,
  -- and `s.ctx`
  ihave #Hlck : srvLeadCheckOk s $$ []
  · ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    iapply srvLeadCheckOk_of hSt s Er γn cctx _
    iframe Hpraft Hrn Hctx Hcctx Hcfrom
  -- (d4-status-srv, 2026-12-21) what `Status` reads: the snapshot bundle's configuration rebuild at the two
  -- fields just persisted, its alarm store and cluster
  ihave #Hstro : srvStatusRO s $$ []
  · ihave ⟨%Rm, #Hrol⟩ := srvSnapROM_ex lent s ci E γr $$ Hsnapb
    iunfold srvSnapROL at Hrol
    icases Hrol with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hal, -, -, #Hcla, #Hias, -, -, -, -, -, -, -,
      #Hrcl, -, -, -, -, -, -, #Hrb, -⟩
    iunfold srvStatusRO
    isplitl
    · iexists _
      iapply Hrb $$ Hsc Hscu
    isplitl
    · iexists al
      iframe #
    iexists cl
    iframe #
  ihave #Hrd : isServerReadM γr.kv.au s E γr $$ []
  · iunfold isServerReadM
    iexists ({ vd with read := rd, aw := awi, lc := lcn, stopping := sgc } : ReadFields)
    iunfold srvReadFieldsAtM
    iframe R13 R12 R11 R10 R8 R7 R6 R5 R4 R2 R1 Hwt Hlc Hread Hisrd Hstopping Haw Hci' HkviM Hai
    isplitr
    · ipureintro; exact R3
    isplitr
    · iexact R9
    isplitl
    · iunfold stopChan
      iexists γsg
      iexact HsgU
    isplitr
    · iapply readBound_of_read C s E vd.auth hm $$ [$HaR $R6 $Hrdy]
    isplitr
    · iexact Hlck
    isplitr
    · iexact Hlci
    isplitr
    · iexact Hlcf
    isplitr
    · iexact Hstro
    ipureintro; exact ⟨rfl, γa, hm⟩
  -- (#89 piece F) what the apply thread's alarm goroutine runs, from the request side's and the read side's views
  ihave #Hraise : srvAlarmRaiseOk s $$ []
  · iapply srvAlarmRaiseOk_intro hRR s E { ρ with wait := γw } γr _
    subst Hρrd
    iframe Hpkg Hreq Hrd Hrvkb HNR Hmidf
  ihave #Hsa : isServerApplyAll s γr $$ []
  · iunfold isServerApplyAll
    iunfold srvApplyAllBuilt at Hsab
    icases Hsab with ⟨%msc, #Hmsc, #Hmscb, #Hinfl, #Htrb, %Hkv0⟩
    iexists _, msc, sc1
    iframe #
    isplitr
    · iunfold stopChan
      iexists γsg
      iexact HsgU
    ipureintro; exact ⟨Hscu1, Hkv0⟩
  -- `go s.run()`, with the write budget backed by time receipts (D19b; made by `NewServer` since
  -- M2's item 15, stage B3)
  iunfold srvWTBudget at HWB
  icases HWB with ⟨%γp, #HWB, #HWA0, HWreg⟩
  -- (H2, 2026-11-05) the budget's register set to `GoAttach`'s receipts' name, for good
  iunfold srvWTReg at HWreg
  icases HWreg with ⟨HWreg, HWmon⟩
  imod dghostVar_update (some γg.run) γp.reg none $$ HWreg with HWreg
  imod dghostVar_persist γp.reg 1 _ $$ HWreg with #HWreg
  -- `if s.compactor != nil { s.compactor.Run() }` (the fork's fix: `start()` runs the compactor,
  -- `nonissues/etcd-compactor-started-before-start.md`): its run, once (`compactorRun`; M2, S4)
  icases Hcrun with ⟨%cr, #Hcra, Hcr⟩
  ihave %Hcreq := typedPointsto_agree_wand _ _ _ _ _ $$ Hcra Hcpf
  subst Hcreq
  wp_join iprop(s_ptr ↦ s) at next with [s Hcr] as s
  · iunfold compactorRun at Hcr
    icases Hcr with (%Hcpn | ⟨%T, %P, #Hcp, HT, HP⟩)
    · rw [Hcpn]
      (try wp_auto)
      wp_join_done
    -- the run's precondition, from the views in the environment's auth mode (`compactorRun`'s;
    -- the `cmp` removal's Stage B: until then auth off)
    ihave #Hreq0 : isServerReqM ({ ρ with wait := γw } : ReqNames).kv.au s E { ρ with wait := γw } $$ []
    · subst Hρrd; iexact Hreq
    ihave #Hrd0 : isServerReadM ({ ρ with wait := γw } : ReqNames).kv.au s E γr $$ []
    · subst Hρrd; iexact Hrd
    ihave Hcred0 := HNR
    imod Hcred0 with #Hcred
    imod HP $$ %({ ρ with wait := γw } : ReqNames) [] with HP
    · iframe Hpkg Hreq0 Hcred
      subst Hρrd; iexact Hrd0
    icases v3compactor.compactorOk_Run _ _ _ $$ Hcp with ⟨%ci, %Hci, #HRun⟩
    rw [Hci]
    (try wp_auto)
    wp_apply HRun $$ [HT HP]
    · iframe HT HP
    (try wp_auto)
    wp_join_done
  -- (revoke-open, 2026-11-06) the outer pool's read-loop slots, and the revocation's bundle
  icases replicate_takeN _ srvRevokePoolN _ (by
      unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide)
    $$ Hrslots with ⟨HrdB, Hrslots⟩
  ihave HBp : [∗list] _x ∈ List.replicate srvRevokePoolN (),
      iprop(srvWgReaderAt s γg ∗ srvReadReader s γr) $$ [HwgB HrdB]
  · -- (no bare `iframe` over these `2 ^ 28 - 1`-long lists: a mismatched `[∗list]` unfolds the
    -- `List.replicate`)
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitl [HwgB]
    · iexact HwgB
    · iapply replicate_map _ _ (srvReadAddr s ↦□ rd) $$ [$Hread $HrdB]
      iintro ⟨#Hr, Hslot⟩
      iunfold srvReadReader
      iexists rd
      iframe Hr Hslot
  imod threadPool.initL srvRevokeOuterN 2 iprop(srvWgReaderAt s γg ∗ srvReadReader s γr) ⊤
      srvRevokePoolN (by unfold srvRevokePoolN; omega) $$ HBp with ⟨%γB, #HBp⟩
  ihave #Hrvk : srvRevokeCtx s E { ρ with wait := γw } γr γg $$ []
  · iapply srvRevokeCtx_intro
    iframe Hrvkb
    isplitr
    · iapply srvRevokeOuterPool_intro s γr γg γB $$ HBp
    isplitr
    · isplitr
      · subst Hρrd; iframe Hreq Hrd
      ipureintro; exact ⟨γa, hm⟩
    iframe HNR
    iexists cctx, _
    iframe Hctx Hcctx Hclib Hcspan Hcst Hcfrom Hinner
  -- (R2d'a swap batch 5; restart S4) `run`'s start conjuncts in restart form, at `P` and the backend's
  -- ghost log `γn.a0`, rows 6 and 7 from row 8 in the raft node (Q38 (a), `srvRunRows_of_rn`)
  ihave %Hrows := srvRunRows_of_rn Er γn (srvRAddr s) $$ Hrn
  ihave %Hrmode := isRaftNode_mode Er γn (srvRAddr s) $$ Hrn
  ihave HRr : srvRunRestartRL lent C s γ ci b E { ρ with wait := γw } γr k0 Er γn ai₀ at₀ c₀ x₀ γw qo
      (TMt γr.raft.raft.cl tag0) Chan be (TMht γr.raft.raft.cl tag0)
      $$ [Hsnap Hstart Hloop Happly]
  · iunfold srvRunRestartRL
    iexists γn.a0, P
    iframe Hstart Hloop Happly
    isplitr
    · ipureintro
      obtain ⟨h1, h2, h3⟩ := HEr
      refine ⟨h1, h2, h3, rfl, HPa.1, HPa.2, Hrows.1, ?_, Hrmode⟩
      rw [h3.2.2]; exact Hrows.2
    iexists ms
    iframe Hms Hsnap
  -- (ledger "Amendment D1 run.spec") `run`'s meta-snapshot row at every generation (one family at the defaults) and
  -- its mirror row's seed (`True` at the defaults)
  icases hMS γr.raft.raft.cl γ γn $$ HmetaSnap with ⟨#HmetaSnapT, Hmirs⟩
  -- (#102 item 6, C0, 2026-12-22) the hash monitors' two store readers lent out of the stop's slot, `run`'s to reclaim
  imod srvMonTickets_alloc E γg $$ [Hm1 Hm2] with ⟨Hmt1, Hmt2, Hmown⟩
  · iframe Hm1 Hm2
  -- (#102 item 6, 2026-12-27) and the requests' readers and the storage-version monitor's, collected with them
  imod srvReqRd_lend γg E.γ E.γlv ⊤ hRdS $$ Hreqs with ⟨Htks, Hrown⟩
  icases replicate_takeN _ srvRevokePoolN srvReqRdN (by unfold srvReqRdN; omega) $$ Htks with ⟨Htks, -⟩
  ihave Htks : srvServeTickets s E γg $$ [Htks HwgR]
  · iunfold srvServeTickets
    isplitl [Htks]
    · iexact Htks
    · iexact HwgR
  -- (revoke-open Q8 (a)) `run` forked with the fresh thread token
  wp_apply wp_fork_tok_body $$ [HRr Hsend Hrdone Hcomm Hdc Hclose Hlr Hrunh
      Hwth Hwtl Hskeep Hmown Hrown Hmirs]
  · iintro Htok
    wp_apply hRun K s γ ci TM C E { ρ with wait := γw } γr k0 Er γn γg γcx γd
      ⟨vr.errorc, stc, dch, cancel, vr.compactor, vr.stats, lcn⟩ b ai₀ at₀ c₀ x₀ cfgk.DataDir' cs
      $$ [HRr Hsend Hrdone Hcomm Hdc Hclose Hlr Hrunh Hwth Hwtl Hskeep Hmown Hrown Hmirs Htok]
      as Htok
    · simp only [srvStopReqK_wait, srvStopImgL_wait]
      iframe Htok
      ihave #HexRun : srvExpiryReady s E { ρ with wait := γw } $$ []
      · iExactEq HexReady; rfl
      iframe HexRun
      iunfold isServerRunCL
      iframe
      iframe Hrf Hrvk Hsa Hsrv Hrn Hmid HmetaSnapT Hmirs
      isplitr
      · ipureintro; exact ⟨hm, hRB⟩
      isplitr
      · ipureintro; exact Hdisk
      isplitr
      · ipureintro; exact Hslg
      isplitr
      · iexists vd.kv; iframe R1 R2; ipureintro; exact R3
      iframe Hsnapb
      isplitr
      · iexists γp
        iframe HWB HWreg
        rw [Hai0]; iexact HWA0
      iexists _, _; iframe Hsc Hscu
    iframe Htok
    ipureintro; exact isPanic_intoVal ()
  -- what `Start`'s goroutines and the request path get
  ihave #Hrs := isReadServer_of_serverM γr.kv.au hAW hDone hStop hLC hFC hNRID hRT hAI hLg s E
    { ρ with wait := γw } γr Hρrd $$ [$Hpkg $Hreq $Hrd]
  -- the minted contexts (2026-10-16, stage R7b): from the mint and raft's commit invariant
  ihave #Hmint : readCtxMinted (GF := GF) γr $$ []
  · ihave #Hkvi3 := Hkvi
    iunfold srvKVInvsC at Hkvi3
    icases Hkvi3 with ⟨-, -, #Hli, -⟩
    ihave #Hq17 := Q17
    iunfold srvMintInv at Hq17
    icases Hq17 with ⟨-, #Hrf⟩
    iapply readCtxMinted_of_mint γr ρ.ids
    iframe Hli
    rw [show γr.raft = ρ.raft by subst Hρrd; rfl]
    iexact Hrf
  ihave #Hrr : isReadRaft (interface.mkOk (go.GoType.PointerType raftNode.ty) #(srvRAddr s)) γr
      Er.RQ $$ []
  · rw [← HEr.2.1]
    iapply isReadRaft_of_raftNode hRSt hRI Er γn (srvRAddr s) $$ [$Hpkg $Hrn]
  icases replicate_take1 _ _ (by have := sync.actualMaxReaders_ge_2; omega) $$ Hlcslots with ⟨Hlc1, Hlcslots⟩
  ihave HWBx : iprop(∃ (γp : WTNames) (γg : GoNames), srvWTPool (GF := GF) E γp ∗
      dghostVar γp.reg DFrac.discard (some γg.run) ∗ srvWTMon γp ∗ srvWgReaderAt s γg ∗
      srvMonTicket E γg ∗ srvMonTicket E γg ∗
      srvServeTickets s E γg ∗
      ∃ dd : GoString, srvStopRightG (GF := GF) s γg E ρ dd (srvStopImgL IL lent ρ γn dd)
        (srvStopReqK (lent.isNone && K) s E ρ dd γn.wal.stop)) $$ [HWmon Hwg2 Hmt1 Hmt2 Hright Htks]
  · iexists γp, γg; iframe HWB HWreg HWmon Hwg2 Hmt1 Hmt2
    isplitl [Htks]
    · iexact Htks
    · iexact Hright
  iapply HΦ
  iexists γw
  ihave #HauLb := acRead_lb C s E $$ HaR
  iframe Hreq Hrd HauLb HWBx
  iunfold srvStarted
  iframe Hwgs HNR
  isplitr
  · ipureintro; exact Hρrd
  isplitr
  · iexists rd
    iframe Hread
    iapply Hrlp $$ Hrs Hrr [] Hmint
    iapply readCompose_C C s E γr $$ Hkvi
  isplitl [Hlrl Hlc1 Hfcr]
  · iunfold srvReadLR
    isplitl [Hlrl]
    · iexact Hlrl
    iframe Hfcr
    iexists lcn
    iframe Hlc Hlc1
  -- (lease timing S5 stage B, 2026-12-07) one slot for the lease-primary loop (`srvStarted`'s `Hlrd`)
  have hrsL : 1 ≤ Int.toNat sync.rwmutex.actualMaxReaders - srvRevokePoolN := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; simp only [srvRevokePoolN, backend.rdPoolN]; omega
  icases replicate_take1 _ _ hrsL $$ Hrslots with ⟨HrsL, Hrslots⟩
  -- (#102 item 6, C0, 2026-12-22) and one for `monitorKVHash` (`Hmrd`)
  have hrsM : 1 ≤ Int.toNat sync.rwmutex.actualMaxReaders - srvRevokePoolN - 1 := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; simp only [srvRevokePoolN, backend.rdPoolN]; omega
  icases replicate_take1 _ _ hrsM $$ Hrslots with ⟨HrsM, Hrslots⟩
  isplitl [Hrslots]
  · -- (the count's name, `srvStartReadN`, unfolded in this conjunct's goal only)
    unfold srvStartReadN
    iapply replicate_map _ _ (srvReadAddr s ↦□ rd) $$ [$Hread $Hrslots]
    iintro ⟨#Hr, Hslot⟩
    iunfold srvReadReader
    iexists rd
    iframe Hr Hslot
  isplitl [HrsL]
  · iunfold srvReadReader; iexists rd; iframe Hread HrsL
  isplitl [HrsM]
  · iunfold srvReadReader; iexists rd; iframe Hread HrsM
  iapply replicate_map _ _ (srvLeaderChangedAddr s ↦□ lcn) $$ [$Hlc $Hlcslots]
  iintro ⟨#Hl, Hslot⟩
  iexists lcn
  iframe Hl Hslot

/-- I-L. The original start proof at the default server link. -/
theorem EtcdServer.start.wp_proof {lent : Option (SrvLent GF)} {IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF}
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZU : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWN : wait.New.spec (GF := GF) (hG := hG))
    (hTL : wait.NewTimeList.spec (GF := GF) (hG := hG))
    (hTLW : wait.timeList.Wait.spec (GF := GF) (hG := hG))
    (hTLT : wait.timeList.Trigger.spec (GF := GF) (hG := hG))
    (hNR : read.NewRead.spec (GF := GF) (hG := hG))
    (hNN : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hCl : EtcdServer.Cluster.spec (GF := GF) (hG := hG))
    (hRCID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hVS : semver.Version.String.spec (GF := GF) (hG := hG))
    (hVC : version.Cluster.spec (GF := GF) (hG := hG))
    (hGW : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (hRun : EtcdServer.run.spec (GF := GF) (hG := hG) lent IL)
    (hAW : EtcdServer.ApplyWait.spec (GF := GF) (hG := hG))
    (hDone : EtcdServer.Done.spec (GF := GF) (hG := hG))
    (hStop : EtcdServer.Stopping.spec (GF := GF) (hG := hG))
    (hLC : EtcdServer.LeaderChanged.spec (GF := GF) (hG := hG))
    (hFC : EtcdServer.FirstCommitInTermNotify.spec (GF := GF) (hG := hG))
    (hNRID : EtcdServer.NextRequestID.spec (GF := GF) (hG := hG))
    (hRT : EtcdServer.RequestTimeout.spec (GF := GF) (hG := hG))
    (hAI : EtcdServer.AppliedIndex.spec (GF := GF) (hG := hG))
    (hRSt : raftNode.ReadState.spec (GF := GF) (hG := hG))
    (hRI : raftNode.ReadIndex.spec (GF := GF) (hG := hG))
    -- (#89 piece F, 2026-12-24) the alarm goroutine's request (`srvAlarmRaiseOk`)
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    -- (srvloops2, 2026-11-21) raft's `node.Status`, for the leadership check's view (`srvLeadCheckOk`)
    (hSt : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Status.spec (GF := GF) (hG := hG))
    (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) :
    EtcdServer.start.spec (GF := GF) (hG := hG) lent IL :=
  EtcdServer.start.wp_proofLinkF (lent := lent) (IL := IL) (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) none
    hLg hInfo hZS hZU hWN hTL hTLW hTLT hNR hNN
    hMID hCl hRCID hIDS hVS hVC hGW hRun hAW hDone
    hStop hLC hFC hNRID hRT hAI hRSt hRI hRR hSt hRdS startMSLaw_default

end proof

end EtcdGrove
end Perennial
