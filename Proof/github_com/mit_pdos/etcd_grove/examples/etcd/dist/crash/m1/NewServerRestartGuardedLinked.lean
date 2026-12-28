/- Restart with a guarded writer (#92).

This variant of NewServerRestartCoreSelRt uses bootContractRCQPreH and
keeps the writer selected at bootstrap. The timer and initial ticket
each receive half of a pin. Once the apply thread has registered, the
ticket receives that registration and its half of the pin via hSeedPin.
The public Start proof uses the same backend, tag, saved CI and writer.

The proof is generic in the restart seam and its ticket predicates.
The member instance uses memberRestart_publishMode to publish the recovered backend. Success
returns the live defrag reader, service stocks, WAL and stop resources alongside srvBuiltRCL.
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVChainAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotPoolLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.TokRightsBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseTagBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryForce

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.clusterRestLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerShared
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartLeaseItems
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyKVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootClusterImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthKitPr
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarmsObs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrNoGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStoreM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHook
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterMirror
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublish
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartImg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCensus
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopReadFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageNonEmpty
public import Proof.go_etcd_io.raft.v3.DurableLogView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartCoreSelRtSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalViewKF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWindow
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBootWiredDefsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublishModeLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.AuthRecovery
import Perennial.Golang.Theory.FloatRound

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

def RestartSeam.withBootDf (tickets : ApplyNames → GName → RestartSeam GF) (df : IProp GF)
    (γA : ApplyNames) (ρw : GName) : RestartSeam GF :=
  { tickets γA ρw with Qb := fun B I h σ Hs idx A D =>
    iprop(df ∗ (tickets γA ρw).Qb B I h σ Hs idx A D) }

abbrev NewServer.specRCoreGuarded [HasExt reflectExt] : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    (γl : GName) (γa : auth.AuthNames)
    (R : IProp GF) (K : RestartSeam GF) (tickets : ApplyNames → GName → RestartSeam GF)
    (pinned : ApplyNames → GName → GName → GName → RestartSeam GF) (reg : GName)
    (df : IProp GF) (slot : GName → Loc → GName → GName → GoString → Fs.Ino → IProp GF),
  (∀ γA ρw p s c0 (b : mvcc.KBReal) I J idx γbe γlv (qd : Qp),
    ((¬ ∃ id, γ.cl.leaderIds = GMap.listToSet [id]) → qd = (1 : Qp).half.half) →
    ⊢ ghostVar p (1 : Qp).half ρw ∗ applyRegd γA ∗ (tickets γA ρw).TkS s c0 b.γB I J idx ∗
      df ∗ dghostVar γbe (.own qd) (bkKey b) ∗
      srvBeDf b (config.backendPathOf cfg.DataDir') true ∗
      backend.bPathQ b.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J -∗
      |NC={⊤}=> ∃ key : GName, (pinned γA ρw p key).TkS s c0 b.γB I J idx ∗
        srvDfReady s γbe γlv ∗ slot key s γbe γlv cfg.DataDir' J) →
  (∀ γA ρw s c0 γB I J idx (A : List EntryModel), uint.nat idx = A.length →
    (tickets γA ρw).TkS s c0 γB I J idx ∗ srvRLogLb ρ.rd.raft A ∗
      (⌜ρ.rd.kv.lm = .revocable⌝ -∗ ∃ b f, spLive ρ.rd.raft ρ.rd.kv id b reg f) ⊢ |NC={⊤}=>
    (tickets γA ρw).TkS s c0 γB I J idx ∗ (⌜ρ.rd.kv.lm = .revocable⌝ -∗
      ∃ b f, spLive ρ.rd.raft ρ.rd.kv id b reg f ∗ ⌜f ≤ uint.nat (kvClaim ρ.rd.kv A)⌝)) →
  (∀ γA ρw p key, (pinned γA ρw p key).rowOk = spenderRowOk (GF := GF) reg ∧
    (pinned γA ρw p key).leaseWal = true) →
  Persistent K.Hn →
  (∀ γA ρw γB i0 h σ Hs idx A D,
    (tickets γA ρw).Qb γB i0 h σ Hs idx A D ⊢ (tickets γA ρw).Qb γB i0 h σ Hs idx A D ∗ K.Hn) →
  id ≠ W64 0 →
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
  E₀.Nx = srvApi.kvNx ρ.rd →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  (∀ γA ρw, RestartSeam.bind.law (K.withTickets (tickets γA ρw)) cfg.DataDir') →
  RestartSeam.cb.law K →
  RestartSeam.hn.law K →
  NodeStartSpecRK (GF := GF) (hG := hG) γ id K.Sd K.Pr K.Qo →
  letI : MemStorReg GF := ⟨γ.reg⟩
  let γro : ReadNames := { ρo.rd with raft := ⟨γ, [], W64 0⟩ }
  {{ "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      "#Hboot" ∷ etcd_dist.Skel.bootContractRCQPreH K R cfg U γ id N dir ρo γ.boot.length
        (RestartSeam.withBootDf tickets df) ∗
      "HR" ∷ R ∗ "HPb" ∷ K.Pb ∗
      "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hfacts" ∷ (∀ γA : ApplyNames, ∀ ρw : GName, restartFactsLaw (K.withTickets (tickets γA ρw)) cfg γ id) ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ ∃ b f, spLive ρ.rd.raft ρ.rd.kv id b reg f) ∗
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      "#Hnet" ∷ netHttpOk γn id ∗
      "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (gBoot : GName) (tag : Option Nat) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
          (E : apply.AEnv GF) (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat)
          (γil ρw p key : GName),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl ∧
            γrn.wal.h = h ∧ γrn.id = id ∧
            k0 = min (uint.nat γA.m0.1) γ.boot.length ∧
            γA.rd = true ∧ uint.nat γA.m0.1 = A'.length ∧
            γrn.a0 = A'⌝ ∗
          dghostVar γil DFrac.discard true ∗
          bootSeal gBoot γA.m0.1 ∗
          (∃ c : w64, committedAtTerm γrn.node.cl srvClusterN γrn.t0 c ∗ ⌜(γrn.a0.length : Int) ≤ uint.Z c⌝) ∗
          K.Qo γrn ∗ K.Qs i0 h ∗
          srvServePooled srv E ∗
          srvWatchBuilt srv E ∗ etcd_dist.server.srvLiveDf srv E ∗
          backend.SnapshotPipe.snapshotReady γ E ∗
          srvBuiltRCL (some ((K.withTickets (pinned γA ρw p key)).liveAt srv γrn.commit0 (slot key))) (.on γa) srv γA ci TM E ρ ρ.rd k0
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk) true)
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv))
            (etcd_dist.Skel.crLink ρ.rd ρ.lw γ.boot.length γil)
            (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
            (some (1 : Qp).half.half)
            (TMs := etcd_dist.Skel.rtClaimRow γ.cl tag ρ.lw (fun _ => iprop(True)) (fun _ _ => iprop(True)))
            (HkS := hookWithNames γA (etcd_dist.Skel.crHookAt srvCITriple (1 : Qp).half.half))
            (CIP := ciSavedAt gBoot γ.cl)
            (MS := etcd_dist.Skel.crRestartMSt gBoot ρ.rd ρ.lw γil γ.boot.length
              (etcd_dist.Skel.restartBootSeed gBoot) γ.cl γA γrn)
            (Chan := crRestartChan)
            (be := (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be)
            (TMh := etcd_dist.Skel.heldClaimRow (etcd_dist.Skel.rtMeta γ.cl tag) ρ.lw
              (fun _ => iprop(True)) (fun _ _ => iprop(True))) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          srvServeSlots γn τ ∗
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          □ (⌜m = .revocable⌝ -∗ etcd_dist.server.memberTag E ρ.rd) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗ tokRegistry ρ.rd.raft γa.tok ∗ srvRootAuth srv γa ∗
          srvStop.keepL srv cfg E γrn γk K.RD) }}

/-- **`NewServer` at a restart**, with `Er` of the returned error (`Spec/errors/ErrOf.lean`): `specRCoreGuarded` with the error
arm and the bootstrap contract at `Er`; at `errNe` it gives `specRCoreGuarded` (p2-su-err).
Of the configuration's URLs it takes the member's own only: the initial cluster and its token are free (p2-su-mlaw). -/
abbrev NewServer.specRCoreGuardedErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp GF) [HasExt reflectExt] : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    (γl : GName) (γa : auth.AuthNames)
    (R : IProp GF) (K : RestartSeam GF) (tickets : ApplyNames → GName → RestartSeam GF)
    (pinned : ApplyNames → GName → GName → GName → RestartSeam GF) (reg : GName)
    (df : IProp GF) (slot : GName → Loc → GName → GName → GoString → Fs.Ino → IProp GF),
  (∀ γA ρw p s c0 (b : mvcc.KBReal) I J idx γbe γlv (qd : Qp),
    ((¬ ∃ id, γ.cl.leaderIds = GMap.listToSet [id]) → qd = (1 : Qp).half.half) →
    ⊢ ghostVar p (1 : Qp).half ρw ∗ applyRegd γA ∗ (tickets γA ρw).TkS s c0 b.γB I J idx ∗
      df ∗ dghostVar γbe (.own qd) (bkKey b) ∗
      srvBeDf b (config.backendPathOf cfg.DataDir') true ∗
      backend.bPathQ b.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J -∗
      |NC={⊤}=> ∃ key : GName, (pinned γA ρw p key).TkS s c0 b.γB I J idx ∗
        srvDfReady s γbe γlv ∗ slot key s γbe γlv cfg.DataDir' J) →
  (∀ γA ρw s c0 γB I J idx (A : List EntryModel), uint.nat idx = A.length →
    (tickets γA ρw).TkS s c0 γB I J idx ∗ srvRLogLb ρ.rd.raft A ∗
      (⌜ρ.rd.kv.lm = .revocable⌝ -∗ ∃ b f, spLive ρ.rd.raft ρ.rd.kv id b reg f) ⊢ |NC={⊤}=>
    (tickets γA ρw).TkS s c0 γB I J idx ∗ (⌜ρ.rd.kv.lm = .revocable⌝ -∗
      ∃ b f, spLive ρ.rd.raft ρ.rd.kv id b reg f ∗ ⌜f ≤ uint.nat (kvClaim ρ.rd.kv A)⌝)) →
  (∀ γA ρw p key, (pinned γA ρw p key).rowOk = spenderRowOk (GF := GF) reg ∧
    (pinned γA ρw p key).leaseWal = true) →
  Persistent K.Hn →
  (∀ γA ρw γB i0 h σ Hs idx A D,
    (tickets γA ρw).Qb γB i0 h σ Hs idx A D ⊢ (tickets γA ρw).Qb γB i0 h σ Hs idx A D ∗ K.Hn) →
  id ≠ W64 0 →
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
  E₀.Nx = srvApi.kvNx ρ.rd →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → T cfg.PeerTLSInfo' →
  N + 7 + bootWB ≤ backend.wbInit →
  (∀ γA ρw, RestartSeam.bind.law (K.withTickets (tickets γA ρw)) cfg.DataDir') →
  RestartSeam.cb.law K →
  RestartSeam.hn.law K →
  NodeStartSpecRK (GF := GF) (hG := hG) γ id K.Sd K.Pr K.Qo →
  letI : MemStorReg GF := ⟨γ.reg⟩
  let γro : ReadNames := { ρo.rd with raft := ⟨γ, [], W64 0⟩ }
  {{ "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      "#Hboot" ∷ etcd_dist.Skel.bootContractRCQPreHErr Er K R cfg γ id N dir ρo γ.boot.length
        (RestartSeam.withBootDf tickets df) ∗
      "HR" ∷ R ∗ "HPb" ∷ K.Pb ∗
      "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hfacts" ∷ (∀ γA : ApplyNames, ∀ ρw : GName, restartFactsLaw (K.withTickets (tickets γA ρw)) cfg γ id) ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ (cfg.PeerURLs' ↦*□ U.peer ∗ cfg.ClientURLs' ↦*□ U.client) ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ ∃ b f, spLive ρ.rd.raft ρ.rd.kv id b reg f) ∗
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      "#Hnet" ∷ netHttpOk γn id ∗
      "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null⌝ ∗ Er err ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (gBoot : GName) (tag : Option Nat) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
          (E : apply.AEnv GF) (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat)
          (γil ρw p key : GName),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl ∧
            γrn.wal.h = h ∧ γrn.id = id ∧
            k0 = min (uint.nat γA.m0.1) γ.boot.length ∧
            γA.rd = true ∧ uint.nat γA.m0.1 = A'.length ∧
            γrn.a0 = A'⌝ ∗
          dghostVar γil DFrac.discard true ∗
          bootSeal gBoot γA.m0.1 ∗
          (∃ c : w64, committedAtTerm γrn.node.cl srvClusterN γrn.t0 c ∗ ⌜(γrn.a0.length : Int) ≤ uint.Z c⌝) ∗
          K.Qo γrn ∗ K.Qs i0 h ∗
          srvServePooled srv E ∗
          srvWatchBuilt srv E ∗ etcd_dist.server.srvLiveDf srv E ∗
          backend.SnapshotPipe.snapshotReady γ E ∗
          srvBuiltRCL (some ((K.withTickets (pinned γA ρw p key)).liveAt srv γrn.commit0 (slot key))) (.on γa) srv γA ci TM E ρ ρ.rd k0
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk) true)
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv))
            (etcd_dist.Skel.crLink ρ.rd ρ.lw γ.boot.length γil)
            (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
            (some (1 : Qp).half.half)
            (TMs := etcd_dist.Skel.rtClaimRow γ.cl tag ρ.lw (fun _ => iprop(True)) (fun _ _ => iprop(True)))
            (HkS := hookWithNames γA (etcd_dist.Skel.crHookAt srvCITriple (1 : Qp).half.half))
            (CIP := ciSavedAt gBoot γ.cl)
            (MS := etcd_dist.Skel.crRestartMSt gBoot ρ.rd ρ.lw γil γ.boot.length
              (etcd_dist.Skel.restartBootSeed gBoot) γ.cl γA γrn)
            (Chan := crRestartChan)
            (be := (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be)
            (TMh := etcd_dist.Skel.heldClaimRow (etcd_dist.Skel.rtMeta γ.cl tag) ρ.lw
              (fun _ => iprop(True)) (fun _ _ => iprop(True))) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          srvServeSlots γn τ ∗
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          □ (⌜m = .revocable⌝ -∗ etcd_dist.server.memberTag E ρ.rd) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗ tokRegistry ρ.rd.raft γa.tok ∗ srvRootAuth srv γa ∗
          srvStop.keepL srv cfg E γrn γk K.RD) }}

-- (copied from `NewServer.lean`: private there)
/-- (R2c-2) The compactor's disjunct, its pure part read without consuming it. -/
private theorem newServer_cmp_peek {a b : Prop} {Q : IProp GF} :
    iprop(⌜a⌝ ∨ ⌜b⌝ ∗ Q) ⊢ iprop(⌜a ∨ b⌝ ∗ (⌜a⌝ ∨ ⌜b⌝ ∗ Q)) := by
  iintro (%h | ⟨%h, HQ⟩)
  · isplitr
    · ipureintro; exact Or.inl h
    ileft; ipureintro; exact h
  · isplitr
    · ipureintro; exact Or.inr h
    iright; iframe HQ; ipureintro; exact h

/-- `a` and `b` copies of `P` are `a + b` (R-D1's readers, gathered for one retirement). -/
private theorem rep_join (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ([∗list] _x ∈ List.replicate b (), P) -∗
      [∗list] _x ∈ List.replicate (a + b) (), P := by
  iintro Ha Hb
  rw [← List.replicate_append_replicate]
  iapply BigSepL.bigSepL_append.2
  iframe Ha Hb

/-- `a` copies of `P` and one more are `a + 1`. -/
private theorem rep_cons1 (P : IProp GF) (a : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ P -∗ [∗list] _x ∈ List.replicate (a + 1) (), P := by
  iintro Ha H
  rw [List.replicate_succ]
  iapply BigSepL.bigSepL_cons.2
  iframe H Ha

/-- `a` copies of `P` are `b`, at `a = b` (the premise after the copies, so that `a` is known when
it is proved). -/
private theorem rep_cast (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ⌜a = b⌝ -∗ [∗list] _x ∈ List.replicate b (), P := by
  iintro H %h
  subst h
  iexact H


/-- (2026-11-27) A frame given back to a continuation: the continuation of a post `R ∗ Q` with `R` in hand is a
continuation of `Q` (`NewServer.specRCore`'s frame, after `bootstrap`'s contract returns it). -/
private theorem post_frame {α β : Type} (R : IProp GF) (Q Ψ : α → β → IProp GF) :
    ⊢ R -∗ (∀ a b, R ∗ Q a b -∗ Ψ a b) -∗ ∀ a b, Q a b -∗ Ψ a b := by
  iintro HR HΦ %a %b HQ
  iapply HΦ
  iframe

/-- `bootNewPool_hvV` at the mode tag `t` and installed `(Pr, Hk)`. -/
private theorem bootNewPoolM_hvV [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (γ : backend.BNames)
    (P : backend.BParams) (W Pk K : backend.BNames → IProp GF) (b : Loc) (D : backend.Data) (t : Option Fs.Ino)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootNewPoolM γ P W Pk K b D t Pr Hk ⊢ bootNewPoolM γ P W Pk K b D t Pr Hk ∗ backend.hvV γ (backend.hvWInit P D) := by
  unfold bootNewPoolM
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, Hfk, H13, H14⟩
  icases backend.fkCl_hvV_keep γ P D $$ Hfk with ⟨Hfk, #Hv⟩
  iframe
  iexact Hv

private theorem restImg_restartNames [HasExt reflectExt] {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    restImg { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 = restImg ρ.rd k0 := by
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩, -, -⟩ := hN
  funext A v
  unfold restImg srvImgModelOn kvLeases kvModel kvFold
  simp only [hR, h2, h3, h4, ht]

private theorem srvPr_restartNames [HasExt reflectExt] {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat} {γls : GName}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    srvPr (GF := GF) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γls = srvPr ρ.rd k0 γls := by
  funext v
  unfold srvPr
  rw [restImg_restartNames hR hN, hR]

private theorem ilCert_restartNames [HasExt reflectExt] {γ : SrvRaft} {ρo ρ : ReqNames} {k0 n0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    ilCert (GF := GF) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 n0 = ilCert ρ.rd k0 n0 := by
  funext v m
  unfold ilCert
  rw [restImg_restartNames hR hN, hR]

private theorem ilModel_restartNames [HasExt reflectExt] {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    ilModel { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 = ilModel ρ.rd k0 := by
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, -, -⟩ := hN
  funext A
  unfold ilModel srvImgModelOn kvLeases kvModel kvFold
  simp only [hR, h2, h3, h4]

private theorem writerLink_restartNames [HasExt reflectExt] {γ : SrvRaft} {ρo ρ : ReqNames} {k0 : Nat} {L0 : TLink GF} {γil : GName}
    (hR : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hN : restartNames ρo ρ) :
    etcd_dist.Skel.writerLink (GF := GF) L0 { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γil =
      etcd_dist.Skel.writerLink L0 ρ.rd k0 γil := by
  unfold etcd_dist.Skel.writerLink ilTLink etcd_dist.Skel.restLinkAt ilLk ilRows ilReach
  congr 1
  funext π s
  have h := ilModel_restartNames (k0 := k0) hR hN
  obtain ⟨-, ⟨_, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, -, -⟩ := hN
  simp only [h, etcd_dist.Skel.batchMetaRows, crevOf, kvClaim, hR, h2, h3, h4]

/-- Four credits are `£ 4` (the lend law's). -/
private theorem lc4_of : ⊢ (£ 1 : IProp GF) -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗ £ 4 := by
  iintro H1 H2 H3 H4
  have e : (4 : Nat) = 1 + (1 + (1 + 1)) := rfl
  rw [e]
  iapply lc_split.2
  iframe H1
  iapply lc_split.2
  iframe H2
  iapply lc_split.2
  iframe H3 H4

set_option linter.unusedVariables false in
set_option maxRecDepth 100000 in
set_option pp.maxSteps 200000 in
set_option maxHeartbeats 1000000000 in
/-- `NewServer.wp_proofRCoreGuarded` for any predicate of the error (p2-su-err). -/
theorem NewServer.wp_proofRCoreGuardedErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp GF) [hA : ErrAny Er] [HasExt reflectExt]
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h1 : zap.Error.spec (GF := GF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := GF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := GF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := GF) (hG := hG))
    (h7 : types.ID.String.spec (GF := GF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Ready.spec (GF := GF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Tick.spec (GF := GF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := GF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := GF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := GF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := GF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (h23 : math.Ceil.spec (GF := GF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := GF) (hG := hG))
    (hTP : authSrvTPBuiltHErr Er (GF := GF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := GF) (hG := hG))
    (h26 : mvcc.api.New.spec (GF := GF) (hG := hG))
    -- (R6, 2026-11-07, the `lean` merge) mvcc's API laws the boot uses (the store over its
    -- storage, `BootStore.boot_storage`; the store invariant, `bootStore_holds`; the readers'
    -- census of the error paths, `stop_census`; the compactor's revision getter)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    -- (P-NSR) the backend's open laws at the mode tag (`boot_storageRM`)
    (hopenM : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrestM : mvcc.api.backendRestM_open.law (GF := GF))
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    -- (M6b-1 step 4, 2026-12-10) the store's persistent `Rev` right, which a compactor's calls borrow (`srvCompactR`)
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := GF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hSR : mvcc.api.mvccStorageFor_rest.law (GF := GF))
    (h27 : newCorruptionChecker.spec (GF := GF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe GF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := GF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := GF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.specObs (GF := GF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (h34 : ∀ (gBoot : GName) (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
        (Lk : TLink GF) (γw : GName),
      lkMoveK γ Lk iprop(True) →
      (∀ (st : ApplyState) (i : w64), st.pending = false →
        lendRead γw false ∗ consLk γ Lk st ⊢ |==> (lendRead γw false ∗ consLk γ Lk { st with k := i, pending := true })) →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
          isServerCI s γ ci cl TRow.triv Lk (fun _ _ => ciSaved gBoot cl γ) }}
        (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook")) (Val #()))
      {{ (g : GoFunc), RET #g; ⌜g ≠ func.nil⌝ ∗ savedHookQ (1 : Qp).half.half γ ci cl TM γw #g }})
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (h38 : rafthttp.Transport.Start.specErrT T Er (GF := GF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := GF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := GF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := GF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Step.spec (GF := GF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := GF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := GF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    -- the error paths' `b.Close()` at the backend's crash tag
    (hBSCM : bootstrappedServer.Close.specTag (GF := GF) (hG := hG))
    -- (M6b-1 step 4, 2026-12-10) the compactor's run precondition's `Compact` (`compactableOk_server_mode`)
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specRCoreGuardedErr T Er (GF := GF) (hG := hG) := by
  haveI := Hp.1
  haveI : ∀ e, Persistent (Er e) := hA.pers
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m γl γa R KL tickets pinned reg df slot hSeedPin hSpend hrow hpn hNZ Hidnz HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hcbl
    Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hfnc
    Hdwd HT Hbwb Hbind Hcbw Hhnl hNS
  have Hslg : ∃ m' : lease.Mode, lease.runCfg (GF := GF) ρ.rd.kv.lm m' := ⟨m, lease.bootCfg_run Hlbc⟩
  -- (m5a; #92) the lease premise at the deployment's auth setting, the lessor's grant guard's key
  have HlbcOn : lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au := Hlbc
  replace Hbnd : threadBound GF ≤ 2 ^ 28 := Hbnd
  -- (srvloops2, 2026-11-21) `tickMu`'s pool of reader slots (the installer's)
  have HtickB : threadBound GF ≤ 2 ^ 29 := by omega
  -- the stopped names' raft names the restarted ones (`restartNames`)
  have Hρo : ρo.rd.raft = ⟨γ, [], W64 0⟩ := by rw [← HrN.1]; exact HρRaft
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start
  imod machineClockLb_min with #Hmclk
  iNamed Hpre
  -- (D19r (C)) the raft status's mutex, from the package's facts
  ihave #Hrs : rnRaftStatusOk (GF := GF) $$ []
  · ihave Hsi0 : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    iunfold srvInit at Hsi0
    icases Hsi0 with ⟨⟨-, -, -, -, -, -, -, #HRS⟩, -⟩
    iunfold rnRaftStatusOk
    iexact HRS
  -- (D19r (D)) `closec` closed, from `pkg/wait`'s facts
  ihave #Hwci : waitClosecInit (GF := GF) $$ []
  · iapply waitClosecInit_of_pkg
    iPkgInit
  wp_auto_lc 4
  wp_apply wp_with_defer as %defer defer
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  -- The link and gate each receive half of the unpublished slot. The
  -- installation half stays here through New and the KVS handoff.
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γil, Hil⟩
  ihave ⟨HilB, HilK⟩ := dghostVar_halves γil false $$ Hil
  let LkW : TLink GF := etcd_dist.Skel.crLink ρ.rd ρ.lw γ.boot.length γil
  let IrR := fun _ : backend.BNames => (iprop(True) : IProp GF)
  let QR := fun (_ : backend.BNames) (_ : w64) => (iprop(True) : IProp GF)
  ihave #Hboot' := Hboot
  iunfold etcd_dist.Skel.bootContractRCQPreHErr at Hboot'
  ispecialize Hboot' $$ %ρ %γil %E₀.γs %IrR []
  · ipureintro; exact ⟨HrN, HρRaft⟩
  iunfold srvLateFresh at Hlw
  ihave ⟨HlwB, HlwGate⟩ := dghostVar_halves ρ.lw (none : Option SrvLate) $$ Hlw
  ihave #HtpC : srvTermPos (GF := GF) γ.cl $$ []
  · iapply (srvRaftLogInv_termPos srvTermPos_of_cluster_holds ⟨γ, [], W64 0⟩)
    rw [← HρRaft]; iexact Hsrl
  -- the cluster's bootstrap log the server's (`srvClusterOk`)
  ihave #HsrlG : srvRaftLogInv ⟨γ, [], W64 0⟩ $$ []
  · rw [← HρRaft]; iexact Hsrl
  ihave #HclG := HsrlG
  iunfold srvRaftLogInv at HclG
  icases HclG with ⟨-, #HclG, -⟩
  iunfold srvClusterOk at HclG
  icases HclG with ⟨#HisC, -, -, -, -, -, -, -, %HbLenG, -⟩
  have HbLenA : γ.cl.bootLen = γ.boot.length := HbLenG
  wp_apply Hboot' $$ [HR HPb Htok Hrauth HlwB HilB HlwGate] as %b %err Hpost
  · iframe HR HPb Htok Hrauth Hzlg HtpC
    isplitr
    · iright; iexact Hfg
    isplitr
    · iexact Hvoff
    isplitr; · rw [← HρRaft]; iexact Hkvinv
    isplitl [HlwB HilB]
    · simp only [etcd_dist.Skel.crLink, etcd_dist.Skel.writerLink, writeLink,
        etcd_dist.Skel.revisionLink, ilTLink, srvLink_B]
      iframe HlwB HilB
    iframe HlwGate
    iintro !> %_; itrivial
  -- the frame `bootstrap`'s contract borrowed, back: into the continuation, for every return
  icases Hpost with ⟨HR, Htok, Hb⟩
  ihave HΦ := post_frame R _ _ $$ HR HΦ
  icases Hb with (⟨#HerrE, -⟩ | ⟨%Herr, Hb⟩)
  · -- `bootstrap` failed
    ihave %Herr := hA.ne err $$ HerrE
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    wp_apply h1 as %f -
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply h0
    · iexact Hzlg
    iapply HΦ
    ileft
    iframe Htok HerrE
    ipureintro; rfl
  subst Herr
  -- The ticket's writer is the one carried by the live gate. The MVCC
  -- image uses the stopped model, the opened gate already uses ρ.rd.
  icases Hb with ⟨%γB, %i0, %hw, %σ, %Hs, %i, %A, %D, %mb, %u, %Hk, %γTicket,
    %gBoot, %tag, %ρw, %Hpk, #HA0, #Hmvi, #Hpair, #Hconf, HcrW,
    #HsealI, #Hseal0I, Hb, ⟨%γpreHk, %hHkOk', #HpreHk⟩, Hdf, HQb⟩
  obtain ⟨Hsb, Hsw2, Hit, Hbl, HiA, Himg, Hist, Hpurl, HclD, Hbdir⟩ := Hpk
  -- (claim tie step 4, A3) the claim of the image's log, the apply thread's (no raft prefix)
  have HclD' : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM ρ.rd A := by
    rw [HclD.1, ← restartNames_kvClaim HrN, srvClaimM_pre_nil _ _ (by rw [HρRaft])]
  iNamed Hb
  icases Hpool with ⟨Hpool, %hTicket⟩
  subst γTicket
  rw [HγB.2.2.2.1] at hHkOk'
  subst γB
  let γs := γsm
  let TMr := etcd_dist.Skel.rtClaimRow γ.cl tag ρ.lw IrR QR
  let TMhR := etcd_dist.Skel.heldClaimRow (etcd_dist.Skel.rtMeta γ.cl tag) ρ.lw IrR QR γA
  let PkR := fun γB : backend.BNames =>
    batchLockInv γA (TMr γA.ph γB d.P iprop(True) (fun _ => iprop(True)))
  let PkhR := fun γB : backend.BNames =>
    batchLockInv γA (TMhR γA.ph γB d.P iprop(True) (fun _ => iprop(True)))
  let PrR := etcd_dist.Skel.srvPrI (GF := GF) ρ.rd γ.boot.length γA.ph.ls
  -- (member-start lead 23a, step D) the recovered members are the first `min i bootLen` boot members' (`bootOkRK`'s
  -- `Hmem`, `Hmembers`), inside the bootstrap batch only a prefix: the window's facts (`restart_window`)
  ihave #HsrlW : srvRaftLogInv ⟨γ, [], W64 0⟩ $$ []
  · rw [← HρRaft]; iexact Hsrl
  imod restart_window γ A $$ [$HsrlW $HA0] with %HwinA
  obtain ⟨HwIds, HwPfx, HwBv, -, HwBo, HwNd⟩ := HwinA
  have HkA : min (uint.nat i) γ.boot.length ≤ A.length := by rw [HiA]; exact Nat.min_le_left _ _
  have HwIds' : srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A = GMap.listToSet (γ.vs.take A.length) := by
    rw [HiA]; exact HwIds
  -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1) the cluster's contracts `bootOk` held as trusted
  -- rows until then, proved of its lock (`Hrc`, with the version slot) and its id (`Hcid`)
  ihave #Hpmem0 : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hclok := clusterOk_of hRCV bc.cl' $$ []
  · iframe #
  ihave #Hcvm := clusterVersionMono_ex hRCV bc.cl' Hclnn $$ []
  · iframe #
  -- (premise fixes 5) the Key bucket's size bound, proved
  ihave #Hsz := mvcc.keySized_at (GF := GF) d.P
  -- the restart's indices (probe P6): `σ.b ≤ |A| ≤ σ.commit`, `bootLen ≤ σ.commit` (the contract's, step D)
  have Hba : σ.b ≤ A.length := by rw [← HiA]; exact Hsb
  have Hac : A.length ≤ σ.commit := by rw [← HiA]; exact Hsw2
  have Hblc : γ.cl.bootLen ≤ σ.commit := Hbl
  icases Hwal with ⟨Hwal, Hwarea⟩
  icases (wal.restartOkL_share _ _ _ _ _ _ _).1 $$ Hwal with ⟨Hwalo, Hwpurge, %Hhw, %Hrd, Hwmeta, %HwDir, -, %Hwrf⟩
  have Hl0len : (srvLE ⟨γ, [], W64 0⟩ (A.take σ.b)).length = σ.b := by
    simp [srvLE]; omega
  ihave #Hl0 : isCommittedLogLb γ.cl (srvLE ⟨γ, [], W64 0⟩ (A.take σ.b)) $$ []
  · ihave #HA0' := HA0
    iunfold srvRLogLb at HA0'
    icases HA0' with ⟨#H, -⟩
    iapply isCommittedLogLb_mono _ _ _ ?_ $$ H
    simp only [srvLE, List.nil_append, List.map_take]
    exact List.take_prefix _ _
  iStructNamed Hbc
  wp_auto
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_apply h2
  · iexact Hzlg
  -- (2026-12-28) the cluster's members, for `String`: the directory's, at most `peersMax`
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply h5 $$ [Hmem] as %cls Hmem
  · isplitr
    · iexact Hrc
    isplitr
    · iexact Hcid
    isplitl [Hmem]
    · iexact Hmem
    icases Hmembers with %Hmd5
    ipureintro
    have hl5 := rafthttp.bootCfg_len Hdirs
    rw [Hraft.2.2.2.2.2.2.2.2.1] at hl5
    have hs5 := membersDirOk_size Hmd5
    try rw [List.length_take] at hs5
    unfold peersMax at hl5
    omega
  icombine Hmem Hvt as Hmem
  wp_apply h4 as %sstats ⟨%Hssnn, #HssI⟩
  (try wp_auto)
  wp_apply h7 as %ids -
  wp_apply h6 as %lstats ⟨%Hlsnn, #Hlsi, Hlsf⟩
  (try wp_auto)
  -- the server's literal: `readych`, `lgMu`, `errorc`, the raft wrapper
  wp_apply chan.wp_make1 (V := Unit) as %rdc %γrdc ⟨#Hrdc, %Hrdcap, Hrdo⟩
  (try wp_auto)
  wp_apply chan.wp_make2 (V := GoInterface) (W64 1) as %errc %γec ⟨#Herrc, %Herrcap, Herro⟩
  · ipureintro; word
  -- `errorc`: nothing is sent on it in the runs covered (D19m)
  imod start_bag (V := GoInterface) (fun _ => iprop(False)) _ errc γec (by trivial) $$ Herrc Herro
    with #Herrb
  (try wp_auto)
  -- `b.raft.newRaftNode(b.ss, b.storage.wal.w, b.cluster.cl)`: raft's node restarted, lent (`NodeStartSpecR`, `hNSR`)
  obtain ⟨Hrcfg, Hrhb, Hrlg, Hrid, Hrps, Hrnodup, Hr0, Hrmem, Hrvs, Hrbok⟩ := Hraft
  ihave #Hrzl : zapLoggerOk bv.lg' $$ []
  · rw [Hrlg]; iexact Hzlg
  have Hdirps : (∀ f, dir f ≠ [] ↔ f ∈ ps) ∧ ps.length ≤ 2 ^ 20 :=
    ⟨fun f => by rw [← Hrvs]; exact rafthttp.bootCfg_mem Hdirs f,
      by rw [← Hrvs]; exact Nat.le_trans (rafthttp.bootCfg_len Hdirs) (by decide)⟩
  have Hrpslen : (ps.length : Int) < 2 ^ 62 := by have := Hdirps.2; omega
  imod (srvSendKey_alloc (GF := GF)) with ⟨%γk, Hk⟩
  -- the backend's conf state the voters' (the image's, D4): the membership at `|A|` is the voters'
  icases Hrest with ⟨%cs, %Hcs, Hrest⟩
  ihave #Hsrl0 : srvRaftLogInv ⟨γ, [], W64 0⟩ $$ []
  · rw [← HρRaft]; iexact Hsrl
  ihave #HAc : isCommittedLogLb γ.cl (srvLE ⟨γ, [], W64 0⟩ A) $$ []
  · ihave #HA0' := HA0
    iunfold srvRLogLb at HA0'
    icases HA0' with ⟨#H, -⟩
    iexact H
  ihave #HconfA : confAt γ.cl A.length mb $$ []
  · rw [← HiA]; iexact Hconf
  have Hcfg0 : W64 0 ∉ γ.cfg := fun h0 => Hr0 (by
    unfold SrvRaft.cfg at h0; rw [Hrvs] at h0; exact (GMap.elem_of_list_to_set _ _).1 h0)
  have Hcfgsz : GMap.size γ.cfg < 2 ^ 62 := by
    unfold SrvRaft.cfg; rw [Hrvs, GMap.size_list_to_set ps Hrnodup]; omega
  have Hcfg20 : GMap.size γ.cfg ≤ 2 ^ 20 := by
    unfold SrvRaft.cfg; rw [Hrvs, GMap.size_list_to_set ps Hrnodup]; exact Hdirps.2
  -- (member-start lead 23a, step D) raft's view at `|A|` and the backend's conf state, at the recovered members' ids
  -- (`restart_confView`): the voters past the bootstrap batch (from the members row `confRowW`), the boot prefix
  -- inside it, boot-pending (from the image's members bucket)
  have HDm : memBktOf D = memBktOf (restModel (W64 0) γ.boot A).bk := by
    have h := memBkt_of_bkRest ((restartNames_bkRestAtNAL HrN γ.boot A D).2 Himg.2.2.1)
    rw [Hc0] at h
    exact h
  imod restart_confView γ i A D mb HiA HDm (by rw [Hrvs]; exact Hr0)
    $$ [$Hsrl0 $HA0 $HconfA $HcrW] with ⟨#HcView, %HcvP⟩
  obtain ⟨Hcsm, Hmsub⟩ := HcvP
  have Hcsv := Hcsm cs Hcs
  have Hmsz : GMap.size (srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A) ≤ 2 ^ 20 :=
    Nat.le_trans (GMap.subseteq_size Hmsub) Hcfg20
  have Hmsz62 : GMap.size (srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A) < 2 ^ 62 := by
    have := GMap.subseteq_size Hmsub; omega
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl0
    icases Hsrl0 with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  ihave #Hrf : readyFits γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl0
    icases Hsrl0 with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨-, -, -, #H, -⟩
    iexact H
  ihave #HkvI : kvInv ρ.rd.raft ρ.rd.kv $$ []
  · iexact Hkvinv
  have Hddl : cfg.DataDir'.length < 2 ^ 60 := HrDirs
  -- (P-NSR) what code makes of `bootstrap`'s extra post (`restartFactsLaw`): raft's state facts, the vacancy and the
  -- restart lend, code's path share back, the install's ticket, the snapshot directory, the stop's row `KL.RD`
  ihave Hpath : iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)
    $$ [Hpath]
  · iexact Hpath
  icases Hpath with ⟨%J, Hpath⟩
  ihave Hlc := lc4_of $$ Hlc1 Hlc2 Hlc3 Hlc4
  haveI := hpn
  icases hNZ γA ρw d.γB i0 hw σ Hs i A D $$ HQb with ⟨HQb, #Hfloor⟩
  ispecialize Hfacts $$ %γA %ρw
  iunfold restartFactsLaw at Hfacts
  isimp only [RestartSeam.withTickets] at Hfacts
  imod Hfacts $$ %i0 %hw %σ %Hs %i %A %D %d.γB %J HQb Hpath Hlc with
    ⟨%S, Hwsi, %Hlf, #HcatS, Hpr, Hpath, HTki, ⟨%γd, %Hsloc, #Hsdir⟩, HRD, HQs⟩
  obtain ⟨Hwvok, Hpw, Hplw, Hdag⟩ := Hlf
  icases wal.stopImage_elim _ _ _ _ $$ Hwsi with ⟨%Hsw, #Hcert, -⟩
  ihave #Hctx : peersCtx pv ([] : List (List w8)) $$ []
  · rw [Hrcfg.peersNil]; iunfold peersCtx; iapply BigSepL2.bigSepL2_nil.2; itrivial
  -- (member-start lead 22) raft's node at the seam's snapshot hook `KL.Sd` (`specRCore`'s premise), the server's own
  -- snapshot evidence the same hook (the start mode's `Own`); the hook's evidence is the prover's, in the seam's `KL.Pr`
  wp_apply (hNS (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk)
      (srvTrStopK γk) true) bs.raft' bs.ss' bw.w' bc.cl' (config.snapDirOf cfg.DataDir') (DFrac.own 1) bv cv lok γs hw pv [] ρ.ids.issued
      σ cs S (Membership.simple (srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A)) A
      (min (uint.nat i) γ.boot.length) KL.Sd)
    $$ [Hbv Hc Hrest Hpeers Hpr]
    as %r ⟨%γrn, %rvr, %Hrnames, #Hsws, Hrd1, Hrd2, Hr, Hrtm, #HstepI, Hloop, Happly, Hrunh, Hinst, Hbv, -, #Hminv,
      Hmsmeta, Hmsnone, Hrsc, #Hdur, #Hbcw, Hwapp, HQo⟩
  · iframe Hbv Hc Hrest Hpeers Hpr
    iframe #
    ipureintro
    refine ⟨⟨Hrcfg, by rw [Hrhb]; exact raftNode.bootCfg_heartbeat cfg Hrnc, by rw [Hhw], by omega, Hcfg0,
      Hcfgsz, Hba, Hac, Hblc, Hsw.1, walReadFacts_F3 σ Hwrf, Hcsv,
      restart_cs_bound cs _ Hcsv Hmsz62, Hnsm, by rw [HiA], rfl,
      by first | exact Hrid | (rw [Hrid]; first | exact Hid | exact Hid.symm)⟩, Hγsz, Hwvok⟩
  clear Hrcfg
  (try wp_auto)
  -- the configuration, field by field from here on
  iStructNamed cfg
  -- (prove-ps2-misc, 2026-11-21) the field and the URLs, read-only (`bootCfgRO`)
  ihave #HcU : cfg.ClientURLs' ↦*□ U.client $$ []
  · icases Hcfgro with ⟨-, #H⟩
    iexact H
  wp_apply (h13 cfg.ClientURLs' U.client (fun u hu => ((‹etcdURLsFit U.client›).2 u hu).1)) as %cus ⟨%cuss, Hcus, %Hcuss⟩
  · iframe #
  -- (prove-ps2-srvgoroutines, 2026-11-24) the attributes' URLs, read-only for good (`srvAttrsRO`)
  ipersist Hcus
  (try wp_auto)
  -- the request ids' generator, the notifiers
  ihave #Hipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Hnpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  -- (D21e (A), stage M4) over the cluster's claims, at the member's prefix
  -- (R2c) at the member's key: the claims' facts the server's family at its store's index
  wp_apply (h14 ρ.ids _ now srvFloorFacts E₀.γs.slog (by rw [Hpfx]; congr 1; rw [← Hid]))
    $$ [Hids] as %gen #Hgen0
  · iframe Hidc Hidk Hpfxi; iframe Hids
  ihave #Hgen : idGen ρ.ids gen (srvFloorFact E₀) $$ []
  · rw [show srvFloorFact (GF := GF) E₀ = srvFloorFacts E₀.γs.slog from rfl]
    iexact Hgen0
  (try wp_auto)
  wp_apply h15 as %fcn ⟨#Hfcn, Hfcnr⟩
  wp_apply h15 as %cvn ⟨#Hcvn, Hcvnr⟩
  (try wp_auto)
  -- the server `s`, field by field
  generalize hsrv : «$r0_ptr» = s
  irename «$r0» => Hs
  iStructNamed Hs
  -- (prove-ps2-srvgoroutines, 2026-11-24) `s.attributes`, read-only for good (`srvAttrsRO`: `publishV3`'s)
  iStructNamedSuffix attributes "A"
  ipersist NameA
  ipersist ClientURLsA
  -- the metrics
  ihave Hsi : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold srvInit at Hsi
  icases Hsi with ⟨⟨-, -, -, -, -, ⟨%gvf, #Hgvf, %Hgvfl⟩, ⟨%gvi, #Hgvi, %Hgvil⟩, -⟩, -⟩
  (try wp_auto)
  wp_apply h16 $$ []
  · iframe Hgvf Hfg; ipureintro; exact Hfgp
  ihave #Hppkg : isPkgInitSome (PROP := IProp GF)
      pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply h7 as %ids2 %Hids2
  (try wp_auto)
  wp_apply wp_map_make1 (K := GoString) (V := GoString) as %lbl Hlbl
  wp_apply wp_mapInsert go.string lbl _ _ _ $$ [$Hlbl] as Hlbl
  (try wp_auto)
  wp_apply Hgvil.2 lbl _ _ $$ [Hlbl] as %gsi ⟨%gi, %Hgi, #Hgset, -⟩
  · iframe #; iframe Hlbl; ipureintro
    exact (prometheus.labelMapOk_one _ _ (utf8Valid_of_ascii _ (Hids2 ▸ types.idStr_ascii _)))
  subst Hgi
  (try wp_auto)
  wp_apply Hgset
  (try wp_auto)
  -- (audit B4a) the cluster's `versionChanged` field, owned, then read-only
  wp_apply h18 $$ [Hvcn] as Hvcn
  · iframe Hrc; iframe Hvcn
  ipersist Hvcn
  -- (cluster-writers, 2026-12-08) the cluster's apply contract (`clusterApplyOk`), proved of the writers' specs
  -- (`hClR`) and the field's notifier (until then of `bootOkR`'s trusted `Hisc`)
  ihave #Hpsch0 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hclg0 := Hclg
  icases Hclg0 with ⟨%lgc0, #Hclgf0, #Hlgcz0⟩
  ihave #HiscR := hClR bc.cl' cid lgc0 Hclnn $$ []
  · iframe #
  ihave #Hisc := clusterApplyOk_of hRCV h37 bc.cl' cid _ $$ []
  · iframe #
  (try wp_auto)
  -- `lgMu`'s readers (`Logger()`)
  ipersist lg
  ipersist lgMu
  imod sync.init_RWMutex (fun _ => iprop(True)) (E := ⊤) «$v2_ptr» $$ [] «$v2» with Hlgrs
  · inext; itrivial
  ihave Hlgrs := replicate_map _ (srvLgReader s) (srvLgMuAddr s ↦□ «$v2_ptr») _
    (by iintro ⟨#H, Hm⟩; iunfold srvLgReader; iexists _; iframe Hm; iexact H) $$ [$lgMu $Hlgrs]
  -- `srv.Cfg`, field by field
  ihave ⟨Cfg, %HCfgnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Cfg
  iStructNamedSuffix Cfg "S"
  ipersist ElectionTicksS
  ipersist TickMsS
  ipersist ServerFeatureGateS
  have hMR : 2 ^ 29 + 2 ^ 28 + 100 ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  have hM1 : 1 ≤ Int.toNat sync.rwmutex.actualMaxReaders := by omega
  -- (D21 M2; rafthttp stage 6d) the transport's `lgMu` reader slots, one per concurrent call into
  -- the server's `Raft` (`Process`'s `Logger()`): `httpProcSlots` for the requests the member's raft
  -- handler serves
  have hHP : http.httpProcSlots = 2 ^ 29 := rfl
  icases replicate_takeN _ http.httpProcSlots _ (by omega) $$ Hlgrs with ⟨HlgServe, Hlgrs⟩
  -- (J8a-6, 2026-11-01, the user's decision; until then `2 ^ 23` slots for the peers' goroutines,
  -- eight each, and `2 ^ 22` for the remotes', four each, which the snapshots' `AddPeer`s consumed)
  -- `2 ^ 28` for the transport's pool (`raftPool`, a thread pool: `threadBound GF ≤ 2 ^ 28`), which
  -- the peers' receiving goroutines borrow from with their thread tokens
  icases replicate_takeN _ (2 ^ 28) _ (by omega) $$ Hlgrs with ⟨HlgPool, Hlgrs⟩
  imod raftPool_init (srvLgReader s) ⊤ (2 ^ 28) (by omega) $$ HlgPool with #HrPool
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr1, Hlgrs⟩
  wp_apply h19 $$ [Hlr1] as ⟨-, Hlr1⟩
  · iframe lg; iframe Hlr1; iexact Hzlg
  (try wp_auto)
  ihave #Htmpkg : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hmapkg : isPkgInit (PROP := IProp GF) pkg_id.math $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply h22 as %secs %Hsecs
  wp_apply h23 as %ceil %Hceil
  (try wp_auto)
  -- `int64(math.Ceil(...))`: the truncation, which fits (`wp_float64_to_int64`)
  -- (`Float64Semantics.convert_float64_to_integer`; until 2026-11-10 the repository's own
  -- `Float64ToInt64Semantics`, which contradicted it: premise fixes 1)
  wp_apply wp_float64_to_int64 as %minTTLsecs %Hmts
  -- (2026-12-09, coordinator-E #84 7553499780; r40) the lessor's minimum in `[0, MaxLeaseTTL]`:
  -- `minTTLsecs = ⌈minTTL/1s⌉` (`lease.minTTLCfg`, `ieee754.float64Trunc_ceil_seconds`)
  have Hmtb : 0 ≤ sint.Z minTTLsecs ∧ sint.Z minTTLsecs ≤ 946080000 := lease.minTTLsecs_le cfg Hmtc
    (by obtain ⟨s, m, h0, h1, h2, h3, -⟩ := Hsecs; exact ⟨s, m, h0, h1, h2, h3⟩) Hceil Hmts
  -- (#90 pg58 (3), pg57 (3)) and it is the cluster's `mt` exactly (`lease.minTTLsecs_eq`)
  have Hmteq : minTTLsecs = ρ.rd.kv.lt.mt := lease.minTTLsecs_eq cfg Hmtc Hsecs Hceil Hmts
  (try wp_auto)
  ihave #Hfg' := Hfg
  iunfold isFeatureGate at Hfg'
  icases Hfg' with ⟨%fgi, %K, %Hfgi, ⟨%HKs, -⟩, #Hen, -⟩
  rw [Hfgi]
  (try wp_auto)
  wp_apply +noauto Hen $$ [] as %ckpp -
  · ipureintro; exact HKs _ (by simp [serverFeatures])
  -- (prove-ps2-newlessor3) a time receipt, at the resolution of `srv.Cfg.ReqTimeout()`, for
  -- `NewLessor`'s second write-back token, of the write budget's stock (`wbSupply_of_stock`)
  wp_take_receipt as Hrk0
  wp_apply h20 $$ [] as %reqto -
  · iframe TickMsS ElectionTicksS
  (try wp_auto)
  -- the backend, from `backend.New`'s postcondition (`bootBackend_of_newPost`)
  obtain ⟨Hbe0, HbP, Hci0, HhP, HPwf, HPlim, HlP, HalB, HauB, HauUB, HauRB, HmB, HmrB, HcB⟩ := Hbe
  ihave #Hstpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbkpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hscpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hlspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  -- (R6, 2026-11-07, the `lean` merge) the store's storage over mvcc's API (`BootStore.boot_storage`):
  -- the backend's current-backend variable `γbe` at the store's instance (the API's backend, in
  -- compaction mode: `{ d with cm := true }`, `d`'s names and parameters), half `bemu`'s, a quarter
  -- the apply thread's, a quarter the write budget's; the budget, whose stock backs the storage's
  -- write-back supply; the storage at the empty history; the client's rest
  imod (dghostVar_alloc (GF := GF) (bkKey ({ d with cm := true } : mvcc.KBReal))) with ⟨%γbe, Hγbe⟩
  -- (2026-12-05, `/version`'s item 1) the server's live flag `γlv`, at `false`: the apply thread's (`srvBeOwn`),
  -- which `Cleanup` flips once it closed the backend (`bemuP`'s closed case)
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γlv, Hlv⟩
  icases (dghostVar_fractional (GF := GF) γlv false).fractional (1 : Qp).half (1 : Qp).half |>.1 $$ [Hlv] with ⟨Hlv, HlvS⟩
  · rw [Qp.half_add_half]; iexact Hlv
  icases (dghostVar_split (GF := GF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hγbe] with ⟨Hγbm, Hγbe⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbe
  icases (dghostVar_split (GF := GF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)) $$ [Hγbe] with ⟨HγbA, HγbW⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbe
  -- (restart) the storage over the image (`boot_storageR`), at the restarted names' KV model of `A`
  ihave #Hmvi' : mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u $$ []
  · rw [restartNames_kvModel HrN, restartNames_crevOf HrN]; iexact Hmvi
  -- The storage wand owns the part of the open image left after the
  -- timer took its shares. Keep the idle and held rows distinct.
  let bkR : mvcc.KBReal := { d with cm := true }
  imod (etcd_dist.Skel.boot_storageRMP_of_poolPreH N HrbN bkR HbP.2.1 PkR PkhR D E₀ γbe
      (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u (some i0) PrR Hk)
    $$ [Hpool HpreW Hlate HγbW]
    with ⟨%γp, #HWBp, #HWA0, HWreg, #Hstock, HstoreLater, #HB, #HSC, Hhook, Hrbo, HbkP, HoB, HrdA, Hopen,
      Hwb, HnOk⟩
  · iframe Hmvi'
    isplitl [Hpool]
    · iExactEq Hpool; rfl
    isplitl [HpreW]
    · iExactEq HpreW; rfl
    isplitl [Hlate]
    · iexact Hlate
    isplitr
    · imodintro; iExactEq Hsz; rfl
    iexact HγbW
  ihave #HBS : backend.isBackendS d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB) (PkhR d.γB)
      iprop(True) d.be PrR Hk $$ [HB]
  · iExactEq HB; rfl
  ihave #HB := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be PrR $$ HBS
  ihave #HSC : backend.isStopChansM d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB) d.be
      (some i0) PrR $$ [HSC]
  · iExactEq HSC; rfl
  ihave Hhook : backend.plHook d.γB func.nil $$ [Hhook]
  · iExactEq Hhook; rfl
  ihave Hrbo : backend.rbOwn d.γB (backend.rbData d.P D) $$ [Hrbo]
  · iExactEq Hrbo; rfl
  ihave HbkP : backend.bkRPool d.γB d.P d.be $$ [HbkP]
  · iExactEq HbkP; rfl
  icases bkRPool_rdPool _ _ _ $$ HbkP with ⟨HbkP, #Hrdp⟩
  ihave HoB : backend.bOpen d.γB backend.rdOpen $$ [HoB]
  · iExactEq HoB; rfl
  ihave HrdA : iprop(backend.rdAuth d.γB d.P d.be ∗ backend.rbClaimToks d.γB d.P (fun n => ¬ membership.memberBkts n) ∗
      backend.rbNoClaim d.γB d.P membership.memberBkts) $$ [HrdA]
  · iExactEq HrdA; rfl
  ihave Hopen : backend.bOpen d.γB (1 : Qp).half $$ [Hopen]
  · iExactEq Hopen; rfl
  ihave Hwb : ownToks d.γB.wb 5 $$ [Hwb]
  · iExactEq Hwb; rfl
  icases (ownToks_add 4 1 d.γB.wb).1 $$ Hwb with ⟨Hwl, Hwb⟩
  -- (prove-ps2-newlessor3) `NewLessor`'s second write-back token, from the write budget's stock
  ihave #HpoolA := HWBp $$ %({ E₀ with γbe := γbe } : apply.AEnv GF) []
  · ipureintro; rfl
  ihave #Hsup := wbSupply_of_stock ({ E₀ with γbe := γbe } : apply.AEnv GF) γp
    ({ d with cm := true } : mvcc.KBReal) $$ [$HpoolA $Hstock]
  imod Hsup $$ Hrk0 with Hwk0
  ihave Hwl : ownToks d.γB.wb 2 $$ [Hwl Hwk0]
  · iunfold backend.wbTok at Hwk0
    iapply (ownToks_add 1 1 d.γB.wb).2; iframe Hwl Hwk0
  -- `lease.NewLessor`
  rw [Hbe0]
  -- (restart) `lease.NewLessor` over the image's `lease` bucket: its records (as `applySnapshot`'s
  -- `Recover`, `imageLeasesAt_recs`), the requested TTLs the applied table's (`tableReq`)
  -- (m5a) the merged model's table (`appliedTableM`), the image's rest buckets but the auth ones
  have HbkR : bkRestAtNAL ρ.rd.kv.lt.mt (appliedTableM ρ.rd A) ρ.rd.kv.c0 ρ.rd.raft.raft.boot (ρ.rd.raft.pre ++ A) D := by
    rw [appliedTableM_true, HρRaft]; simp only [List.nil_append]
    rw [restartNames_bkRestAtNAL HrN]; exact Himg.2.2.1
  -- (2026-12-09) and the records' TTLs at most `maxLeaseTTL` (`hrecB`, `Recover`'s premise)
  obtain ⟨recs, hrecs, hperm, hrem0, hge, hrecB, hrecT⟩ :=
    imageLeasesAtT_recs (appliedTableM_nodup ρ.rd A) (imageLeasesAtT_of_NAL d HbkR)
  have hreq := tableReq_le_recs (appliedTableM ρ.rd A) recs (appliedTableM_nodup ρ.rd A) hperm hge
  imod restart_noGrant ρ.rd A (by rw [HρRaft]) $$ HkvI Hsrl [] with %Hng
  · rw [HρRaft]; iexact HA0
  -- (#90 pg65, S8c's (B)) the records' TTLs at the server's TTL pin (`leaseTTLsMt`, `grantTTL_idem`)
  imod restart_ttlPin ρ.rd A (by rw [HρRaft]) minTTLsecs Hmteq recs hperm hrecT $$ HkvI Hsrl [] with #HWt
  · rw [HρRaft]; iexact HA0
  have hGA : ρ.rd.kv.lg = true ∨ recs.map (·.1) = [] := by
    cases hlg : ρ.rd.kv.lg
    · right; exact List.Perm.eq_nil (by rw [← Hng hlg]; exact hperm)
    · left; rfl
  ihave HU0 := srvPrI_rbUpdS_lease (GF := GF) ρ.rd γ.boot.length γA.ph.ls (fun _ => True) (backend.rbData d.P D) trivial
  wp_apply (h24 cfg.Logger' _ _ d (mvcc.api.mvccW d.gx) (PkR d.γB) (1 : Qp).half
      (srvGrantGuard ρ.rd.kv.lg ρ.rd.kv.au) (fun _ => True) (backend.rbData d.P D) (decide (m = .mono))
      recs (tableReq (appliedTableM ρ.rd A)) (appliedTableM ρ.rd A).ids γl
      (srvWl ρ.rd.kv) (srvWlp ρ.rd.kv) (srvWlg ρ.rd.kv) (srvWlt ρ.rd.kv) (srvWls ρ.rd.kv) PrR trivial HlP hrecs hreq
      hperm.symm hrem0 hrecB Hmtb)
    $$ [$HU0 Hopen Hwl Hrbo Hlslot]
    as %l ⟨Hopen, Hrbo, %lp, %Hl, #Hlinv, #Hlmode, #Hlcfg, #Hlmt0, #Hlexp, #Hlgd, Hlrd, HlPA, Hlown, HlWt, HlEv,
      Hlrvk, Hro, HleOn, #Hlbe, Hlstop, #HlReq, ⟨%ls, %Hls, HlAt0⟩, Hleh, #Hlee, #Hlpins, #HltPin, #HlsPin⟩
  · iframe HB Hclok
    iunfold backend.rbOwn at Hrbo
    icases Hlslot with ⟨Hlhalf, Hlsl⟩
    iframe Hopen Hwl Hrbo Hlhalf Hlsl
    isplitr; · iright; iexact Hzlg
    isplitr; · ipureintro; left; simp
    isplitr
    · imodintro
      rcases hGA with hg | hn
      · iapply (BigSepL.bigSepL_intro (P := iprop(emp))
          (fun {_ _} _ => by
            unfold srvGrantGuard
            exact pure_intro hg))
        iempintro
      · rw [hn]; iapply BigSepL.bigSepL_nil.2; itrivial
    isplitr; · iexact HWt
    ipureintro; exact Nat.le_trans Hbnd (by decide)

  -- (restart) the boot's buckets: the image's lease bucket put back (`D`'s)
  ihave Hrbo : backend.rbOwnIn d.γB (fun _ => True)
      ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)) $$ [Hrbo]
  · iExactEq Hrbo
    congr 2
    cases D !! go!"lease" <;> rfl
  -- The lessor has finished creating or restoring the lease bucket.
  -- Keep its client share with the rest of the server's buckets.
  imod srvLeaseProtect d.γB ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅))
      (by simp [mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName]) $$ Hrbo
    with ⟨#Hprotected, HleaseCell, Hrbo⟩
  ihave #HU := mvcc.rbProtected_for d.γB PrR $$ Hprotected
  imod HstoreLater $$ HU with ⟨#HprReg, HstoF, HrtA, HrtX⟩
  -- fkVR records the value used to open the hook. Read it before New
  -- consumes the storage, retaining all of the storage's linear resources.
  have hvPre : mvcc.api.mvccStorageForPre (GF := GF) bkR (PkR d.γB)
        (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u D ⊢
      mvcc.api.mvccStorageForPre bkR (PkR d.γB) (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u D ∗
        backend.hvV d.γB (backend.hvWInit d.P D) := by
    unfold mvcc.api.mvccStorageForPre
    iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, #Hvr, Htail⟩
    isplitl
    · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hvr Htail
    iunfold backend.hvV
    iexists backend.fkWInit d.P D, backend.fkInit D, backend.fkVals D
    iunfold backend.fkVR at Hvr
    iExactEq Hvr; rfl
  icases hvPre $$ HstoF with ⟨HstoF, #Hhv0⟩
  ihave #Hhv : backend.hvV d.γB true $$ [Hhv0]
  · iExactEq Hhv0; rw [backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d Hm0.1 HclD.2)]
  -- (restart) the lessor's live set's ghost variable at the applied table's ids (the lessor's
  -- `leaseOwn γl Lr ∅`): one half to the boot's `leasesLive`, the other to the apply thread's image
  imod (ghostVar_alloc (GF := GF) (appliedTableM ρ.rd A).ids) with ⟨%γlt, Hlt⟩
  -- (restart) the lessor's history starts at the recovered snapshot (`HlAt0`, `NewLessor`'s), not
  -- `lessorAt_empty`'s
  ihave ⟨Hlt1, HltS⟩ := (ghostVar_split_half (GF := GF) γlt 1 (appliedTableM ρ.rd A).ids).1 $$ Hlt
  (try wp_auto)
  -- `auth.NewTokenProvider`
  ihave #Hapkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  -- (auth-schema-fix S1 option A) the token provider's readiness cell, pending (its other half to
  -- `start`, `srvTpPend`, with the variable `srv` read-only once `NewServer` returns): the index
  -- waiter's closure reads `srv.applyWait`, which `start` sets
  -- (no-mode N3 m5a) the cell is the auth names' (`srvAuthNamesFresh γa`, the caller's), as the first start's
  -- with auth on (`srvTpInv_allocA`)
  imod (srvTpInv_allocA (GF := GF) s srv_ptr true γa) $$ [Hγa] with ⟨%γy, %Hγy, Htpp, #Htpinv, Hγa⟩
  · iintro -; iexact Hγa
  wp_func_lits
  wp_apply (hTP _ _ _ _ γy γa) $$ [Hγa] as %tp %terr ⟨%Htp, #HterrE, Hkit⟩
  · iframe Hzlg Hγa
    isplitr
    · ipureintro
      exact fun _ => ⟨Hauthcfg.1, tokenTTL_pos _ Hauthcfg.2.1 Hauthcfg.2.2⟩
    isplitr
    · -- the index waiter `func(index) { return srv.applyWait.Wait(index) }`, once the cell is shot
      iintro !> %_hon %idx %Φw !> #Hshot HΦw
      wp_auto_lc 1
      imod (srvTpInv_read s srv_ptr γy) $$ [$Htpinv $Hshot $Hlc1] with ⟨#Hsrvp, %wt, %Pw, #Hwf, #Hwt⟩
      (try wp_auto)
      iunfold isWaitTime at Hwt
      icases Hwt with ⟨%wi, %Hwi, #HWait, -⟩
      subst Hwi
      (try wp_auto)
      wp_apply HWait as %ch ⟨%Qw, #Hb, -⟩
      (try wp_auto)
      iapply HΦw
      iapply waitBcast_anyRecv $$ Hb
    ipureintro; exact Hγy
  (try wp_auto)
  cases terr with
  | ok ei =>
    -- the token provider failed: the error returned, `b` closed by the deferred function
    ihave #HterrE := errOrNil_ne Er (GoInterface.ok ei) (by simp) $$ HterrE
    wp_auto
    wp_apply h1 as %f -
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto_lc 1
    wp_apply h3
    · iexact Hzlg
    -- (R-D1) `b.Close()` (deferred): the backend's whole open token, from the constructors' half,
    -- the pool's shares and the stock's (R8, 2026-11-07: the storage's, which no store took,
    -- `mvccStorageFor_rest.law`; the apply thread's read token's; the write budget's, no one
    -- registered, `srvWTPool_reclaim`)
    -- (2026-11-29, the meta-read fix) with the meta reader's share, its slot not yet paid
    iunfold apply.bkRT at HrtX
    icases HrtX with ⟨-, HoX⟩
    ihave HbkP := backend.bkRPool_shares _ _ _ $$ [HbkP HoX HoB]
    · iframe HbkP HoX HoB
    icases HbkP with ⟨-, HoPs⟩
    ihave Hst : mvcc.api.storageRest (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal))
        $$ [HstoF]
    · iunfold mvcc.api.mvccStorageForPre at HstoF
      icases HstoF with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, HrestPre⟩
      rw [mvcc.api.etcdStorage_rest]
      iExactEq HrestPre; rfl

    iunfold apply.bkRT at HrtA
    icases HrtA with ⟨-, HoA⟩
    imod srvWTPool_reclaim ({ E₀ with γbe := γbe } : apply.AEnv GF) γp _ _ $$ [Hlc1 HWreg HγbA]
      with HoW
    · iframe Hlc1 HWreg
      isplitr
      · iapply HWBp; ipureintro; rfl
      iexact HγbA
    ihave HoW : backend.bOpen (GF := GF) d.γB backend.rdOpen $$ [HoW]
    · iExactEq HoW; rfl
    have hS := backend.rdStockN_val
    ihave Hshares := rep_cons1 (backend.bOpen (GF := GF) d.γB backend.rdOpen) (backend.rdStockN - 2)
      $$ [Hst] HoA
    · iExactEq Hst; rw [mvcc.api.etcdStorage_rest]
    ihave Hshares := rep_cons1 _ _ $$ Hshares HoW
    ihave Hshares := rep_cast _ _ backend.rdStockN $$ Hshares []
    · ipureintro; omega
    ihave HoO1 : backend.bOpen (GF := GF) d.γB 1 $$ [Hopen HoPs Hshares]
    · iapply (backend.bOpen_one_pool d.γB).2
      iframe Hopen HoPs Hshares
    ipersist Hb
    ipersist Hsto
    ipersist Hbk
    wp_apply (hBSCM b bs sto bk d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB) PrR
      d.be (some i0)) $$ [HoO1]
    · iframe Hb Hsto Hbk HB HSC HoO1
      ipureintro; exact Hbe0
    iapply HΦ
    ileft
    iframe Htok HterrE
    ipureintro; rfl
  | nil => ?_
  have Htpnn := Htp rfl
  -- (the auth plan's E2i) the auth mode and the auth store's construction in it
  ihave Hkit := Hkit $$ []
  · ipureintro; rfl
  -- (the mode's equation kept in the Iris context: `word` would substitute `on` in the Lean one)
  imod Hkit with ⟨%M, #HM, #HtpExact, Hkit⟩
  ihave %HM0 := HM
  -- (m5a) the mode `on` at `γa` (`HM0`); the env's `authOff` vacuous
  have hMoff : apply.offFixed M := fun h => by rw [HM0.1] at h; cases h
  iunfold authStoreKitH at Hkit
  icases Hkit with ⟨%K, HK, #HKt⟩
  wp_auto_lc 3
  -- The three credits pay for handoff, transfer to the KV invariant and publication.
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr2, Hlgrs⟩
  wp_apply h19 $$ [Hlr2] as ⟨-, Hlr2⟩
  · iframe lg; iframe Hlr2; iexact Hzlg
  (try wp_auto)
  subst Hl
  ihave #Hmvpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Hisl := lease.isLessor_of_lessorInv h49 h50 h51 h52 lp γl $$ [$Hlspkg $Hlinv]
  -- the lessor's reader slots: one for the store, one for the apply thread's lease owner (D14i)
  icases replicate_take1 _ _ (by omega) $$ Hlrd with ⟨Hlrd, Hlrds⟩
  icases replicate_take1 _ _ (by omega) $$ Hlrds with ⟨Hlrd2, Hlrds⟩
  -- (the lease-src plan) the rest in the lessor's reader pool, which the lease service's calls
  -- borrow from with their thread tokens (`threadBound GF ≤ 2 ^ 28`)
  imod lease.lessorRdPool_init γl ⊤ _ (by omega) $$ [$HlPA $Hlrds] with #HlPool
  have HstN := backend.rdStockN_val
  have hsv : mvcc.api.storageVal (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) =
      srvBeIface d.be := mvcc.api.etcdStorage_val _
  haveI : ReceiptBoundLe GF (2 ^ 48) := ⟨by omega⟩
  ihave #HAr : srvRLogLb ρ.rd.raft A $$ []
  · rw [HρRaft]; iexact HA0
  imod crevOf_permitOn ρ.rd.raft ρ.rd.kv A $$ HkvI Hsrl HAr with #Hcper
  have Hreach : mvcc.api.MvccReachable (srvApi.stAt (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)) := by
    rw [restartNames_kvModel HrN, restartNames_crevOf HrN]; exact Hist.1
  imod kv_log_plainOn ρ.rd.raft ρ.rd.kv A $$ HkvI Hsrl HAr with %Hpl0
  imod kvInvOn_keysA ρ.rd A $$ HkvI Hsrl HAr with %hkA
  -- (#92 auth-on recovery) the constructor's inputs at the recovered history: the prefix's length bound,
  -- its plain form and the image's auth buckets at `kvAuth ρ.rd.kv A` (codex-1's `restart_authInputs`; the
  -- image's auth buckets at the recovered state, `imageRestAtG`)
  imod restart_authInputs HrN Himg d $$ HkvI Hsrl HAr with %HauIn
  obtain ⟨hlenA, hplA, hbkA⟩ := HauIn
  have h0A : ([[], []] : mvcc.Log) <+: kvModel ρ.rd.kv A := by
    have := kvModel_prefix ρ.rd.kv [] A (List.nil_prefix)
    rwa [show kvModel ρ.rd.kv [] = ρ.rd.kv.log0 from rfl, Hlog0] at this
  let dR := ({ d with cm := true } : mvcc.KBReal)
  let PkMV := PkR d.γB
  iunfold etcd_dist.Skel.restartGateLive at HgateL
  icases HgateL with ⟨%πR, %γpreR, %γgateR, %γstR, %γretR, %hπR, #HgateR,
    #HpreDiscR, #HgateDiscR, #HlendR, HstR, HtokR, Hlw8R, HlastR, HckQ⟩
  ihave HhandoffR := etcd_dist.Skel.restartOpenGateInv_handoff ρ.rd γA πR dR ρw γpreR γgateR
    γstR γretR ρ.lw E₀.γs D A $$ [$HgateR $Hlc1 $HgateDiscR $HstR]
  have hNew := fun c r0 => mvcc.api.mvccApi_New_wp_proofT (GF := GF) (hG := hG)
    cfg.Logger' (lease.lessorIface lp) c ({ d with cm := true } : mvcc.KBReal) D PkMV γl r0
    (srvApi.stAt (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)) u (appliedTableM ρ.rd A).ids
    (DFrac.own (1 : Qp).half) func.nil iprop(True) PkMV iprop(True) iprop(True) iprop(True)
    (⊤ ∖ ↑etcd_dist.Skel.restartPrePubN)
    (fun γm r_t => dghostVar γstR (DFrac.own (1 : Qp).half)
      (some (some (γm, r_t)) : etcd_dist.Skel.PrePubPhase))
  simp only [hsv, srvApi.stAt_log, srvApi.stAt_crev] at hNew
  ihave ⟨Hhk0, Hupre⟩ : iprop((if u then iprop(True) else backend.plHook d.γB func.nil) ∗
      (if u then iprop(mvcc.api.storageHook (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) (DFrac.own (1 : Qp).half) func.nil ∗
        ⌜func.nil = func.nil ∨ DFrac.own (1 : Qp).half = DFrac.discard⌝ ∗ True ∗
        mvcc.api.hookRun PkMV func.nil iprop(True) PkMV
          (mvcc.api.storageBL (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal))) ∗
        (PkMV ={⊤}=∗ PkMV ∗ True) ∗ True ∗
        mvcc.api.storageReq (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) PkMV iprop(True) iprop(True))
       else iprop(True))) $$ [Hhook]
  · cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl [Hhook]
      · iexact Hhook
      itrivial
    · simp only [↓reduceIte]
      rw [mvcc.api.etcdStorage_hook, mvcc.api.etcdStorage_req]
      iframe Hhook
      isplitr; · ipureintro; simp
      isplitr; · itrivial
      isplitr
      · unfold mvcc.api.hookRun
        rw [if_pos rfl]
        iintro ⟨H, -⟩; imodintro; iexact H
      isplitr; · iintro H; imodintro; iframe H
      isplitr; · itrivial
      ileft; iintro !> -; itrivial
  ihave #HbkPkgR : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #HschPkgR : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  icases srvDf_openKeys bkR (PkR d.γB) (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u D
      $$ HstoF with ⟨HstoF, #HdfKeys, #HdfPool⟩
  wp_apply (hNew _ _) $$ [HstoF Hlrd Hro Hlown Hupre HhandoffR]
    as %ws ⟨%γm, %r_t, %g_t, %Hγl, #HisKV, Hopn, HmB, HobsR, HstR, #HretR,
      Hrds, HrevL, Hrdat, Hlown, #HrcA, Hupost⟩
  · iframe #; iframe HstoF Hlrd Hro Hlown HhandoffR
    isplitr
    · iapply zapLoggerOk_orNil; iexact Hzlg
    isplitr
    · ipureintro; exact ⟨Hcbl, Hreach, rfl⟩
    isplitr
    · ipureintro; exact restartLeaseItems ρ.rd A Hlog0 (by rw [HρRaft]) hkA.1
    iExactEq Hupre; simp
  ihave Hhook : backend.plHook d.γB func.nil $$ [Hhk0 Hupost]
  · cases u
    · iExactEq Hhk0; simp
    · simp only [↓reduceIte]
      icases Hupost with ⟨Hh, -, -⟩
      iExactEq Hh; rw [mvcc.api.etcdStorage_hook]
  clear hNew hsv
  haveI : ThreadBoundLe GF mvcc.api.mvccRevN := ⟨Hbnd⟩
  haveI := hRevP γm
  imod (hRevOf γm) $$ HrevL with ⟨#HrevT, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γlk, Hlk⟩
  ihave #Hrlb0 : srvRLogLb ρ.rd.raft [] $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, -, #H, -⟩
    iexact H
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm ρ.rd false E₀.γs) := by
    rw [srvApi.kvStoreInv_eq]; exact srvApi.kvStoreInvG_persistent Hp _ _ _ _ _
  haveI hCpP : ∀ c, Persistent (kvCpAt (GF := GF) ρ.rd c) := fun c => by
    infer_instance
  haveI hCpT : ∀ c, Timeless (kvCpAt (GF := GF) ρ.rd c) := fun c => by
    infer_instance
  haveI := srvApi.kvStoreInvG_persistent Hp (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs
  imod etcd_dist.Skel.restartOpenGateInv_to_kvs Hp ρ.rd γA πR dR ρw γpreR γgateR γstR
      γretR ρ.lw E₀.γs D A
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws)
      γm PkMV r_t g_t h0A hkA
      $$ [$HgateR $Hlc2 $HgateDiscR $HstR $HisKV $Hkvs $HAr $Hcper $HrcA $HretR]
    with ⟨HstR, #HkvS, #HtimerR, Hst4, HcrBoot, HretWR⟩

  -- (R8) the store's reader tokens, split: the stop's (`srvKeepRdN`), (per-type stage B2) the gRPC
  -- run pool's raw stock (`srvRevokePoolN`, `srvServeStock`), the compactor's or the stop's 1, the
  -- apply thread's 1 (until per-type stage B3 also the request slots' 64 and the watch service's 64)
  have hRN : mvcc.api.mvccReaderN = srvKeepRdN + srvRevokePoolN + 1 + 1 := by
    -- (`srvRevokePoolN` an atom: no `Nat.sub` of a large literal is evaluated)
    have hP : srvRevokePoolN = 268435455 := by unfold srvRevokePoolN backend.rdPoolN; omega
    have := backend.rdStockN_val
    rw [mvcc.api.mvccReaderN_eq]
    unfold srvKeepRdN
    omega
  ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN + 1 + 1) $$ [Hrds]
  · rw [← hRN]; iexact Hrds
  icases (hRS γm _ 1).1 $$ Hrds with ⟨Hrds, HrdApp⟩
  icases (hRS γm _ 1).1 $$ Hrds with ⟨Hrds, HrdC⟩
  icases (hRS γm _ srvRevokePoolN).1 $$ Hrds with ⟨HrdKeep, HrdP⟩
  -- `newCorruptionChecker(lg, srv, srv.kv.HashStorage())`
  wp_apply (h28 ⟨by have := Hbnd; omega⟩ ws γm) $$ [] as %hst ⟨#Hans, #Hhs⟩
  · iframe #
  wp_apply h27 as %cc ⟨#Hcc, Hccr⟩
  (try wp_auto)
  ipersist corruptionChecker
  -- `auth.NewAuthStore(srv.Logger(), schema.NewAuthBackend(srv.Logger(), srv.be), tp, …)`
  icases replicate_take2 _ _ (by omega) $$ Hlgrs with ⟨Hlr3, Hlr4, Hlgrs⟩
  wp_apply +noauto h19 $$ [Hlr3] as ⟨-, Hlr3⟩
  · iframe lg; iframe Hlr3; iexact Hzlg
  -- (alarm-noax, 2026-12-05) a time receipt, at the resolution of the second `srv.Logger()`, for
  -- `restoreAlarms`' second write-back token (`restore`'s `ForceCommit`), of the write budget's
  -- stock (`wbSupply_of_stock`)
  wp_take_receipt as Hrk3
  imod Hsup $$ Hrk3 with Hwal2
  wp_apply +noauto h19 $$ [Hlr4] as ⟨-, Hlr4⟩
  · iframe lg; iframe Hlr4; iexact Hzlg
  -- (auth-schema-fix F1) two time receipts, at the resolutions of `schema.NewAuthBackend` and
  -- `auth.NewAuthStore`, for the boot's two write-back tokens beyond the kit's (`authKitIn`'s), of
  -- the write budget's stock (`wbSupply_of_stock`)
  wp_take_receipt as Hrk1
  wp_apply +noauto h29 as %ab ⟨%abl, %Hab, #Hablg, #Habbe⟩
  wp_take_receipt as Hrk2
  imod Hsup $$ Hrk1 with Hwk1
  imod Hsup $$ Hrk2 with Hwk2
  ihave Hwk1 : backend.wbTok d.γB $$ [Hwk1]
  · iExactEq Hwk1; rfl
  ihave Hwk2 : backend.wbTok d.γB $$ [Hwk2]
  · iExactEq Hwk2; rfl
  rw [show (4 : Nat) = 2 + 2 from rfl]
  icases (ownToks_add 2 2 d.γB.wb).1 $$ Hwb with ⟨Hwb, Hwa⟩
  -- (the auth-on snapshot plan's P5) the auth buckets idle to the kit, the others kept; in the mode
  -- `on` a quarter of the open token and the auth share of the reader slots to the kit too
  -- (`authKitIn`), the apply thread keeping `srvOpenQ M`
  icases (rbOwnIn_auth_split_protected (GF := GF) d.γB _).1 $$ Hrbo with ⟨HrbA, Hrbo⟩
  -- (alarm-noax, 2026-12-05) the boot's claim tokens: the auth buckets' to the kit, the alarm
  -- bucket's to `restoreAlarms` (`restore`'s `GetAllAlarms`), the rest dropped
  -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' permanent since `Finalize`
  -- (`rbNoClaim`, for the backend's facts `srvBeRO`)
  icases HrdA with ⟨HrdA, HtokAll, #HnoC⟩
  ihave HtokAll := backend.rbClaimToks_sub d.γB d.P (fun n => ¬ membership.memberBkts n)
    (fun n => authBkts n ∨ n = go!"alarm") (fun n h => by
      simp only [authBkts, auth.authBkts, membership.memberBkts] at h ⊢
      rcases h with (rfl | rfl | rfl) | rfl <;> decide) $$ HtokAll
  icases (backend.rbClaimToks_split (GF := GF) d.γB d.P authBkts (· = go!"alarm")
    (fun n h1 h2 => by subst h2; exact (by simp [authBkts, auth.authBkts] : ¬ authBkts go!"alarm") h1)).1 $$ HtokAll with ⟨HtokA, HtokAl⟩
  icases authKitIn_take M d $$ [Hopen HrdA HtokA Hwk1 Hwk2] with ⟨HkIn, Hopen⟩
  · iframe Hopen Hwk1 Hwk2; iunfold authRdSlots
    iframe HrdA HtokA
  ihave HKt' := HKt $$ %cfg.Logger' %ab %abl %d %(mvcc.api.mvccW d.gx)
    %(batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) %(srvOpenQ M)
    %((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅))
    %_ %(etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) %(srvHist ρ.rd.kv A) %(kvAuth ρ.rd.kv A)
  ihave #HkWin := srvPrI_authKitWin (GF := GF) ρ.rd γ.boot.length γA.ph.ls
  wp_apply HKt'
    $$ [HK Hopen Hhook Hwa HrbA HkIn]
    as %ast ⟨#HstExact, Hopen, Hhook, HkOut, %RD, %astl, %Hastl, HauthOn, HRDs, #HisReq, #HisAuth,
      #HstL, #HstLb, #HstPub, #HbBk, HAres, HcapM, #HAb, #HauR, #HauC, #HauSK, #Hbc⟩
  · iframe Habbe Hablg HB HkWin
    iframe Hapkg HK Hopen Hhook Hwa HrbA HkIn Hzlg
    -- (auth-schema-srv A7) the realization's package initialization
    isplitr
    · iPkgInit
    isplitr
    · iPkgInit
    ipureintro
    -- (#92 auth-on recovery) the mode `on`: the kit reads the image's auth buckets at the recovered state,
    -- recording the recovered history
    exact ⟨by omega, Htpnn, Hab, Or.inr ⟨HM0.1, hbkA, srvHist_restartHist _ _ hlenA hplA⟩, HauB, HauUB, HauRB⟩
  (try wp_auto)
  ihave HleaseCell := rbCell_authBucketsAfter d.γB _ $$ HleaseCell
  ihave Hrbo := authKitOut_join_protected M d _ $$ [Hrbo HkOut]
  · iframe Hrbo HkOut
  -- (E3u) the start's auth state published, for the applied index's invariant
  imod authApplyResPre_publish M astl _ _ RD $$ HstPub HAres with ⟨HAres, #Hpub0⟩
  -- the compactor (`if num := cfg.AutoCompactionRetention; num != 0 { srv.compactor, err =
  -- v3compactor.New(…, srv.kv, srv) … }`): off, none; on (M2), `v3compactor.New`'s (in revision
  -- mode, no error), over the server's KV and itself, the resource its calls borrow `srvCompactR`'s
  -- (at the names here: the environment is built below)
  ipersist Logger
  ipersist AutoCompactionMode
  ipersist num
  ipersist kv
  wp_join iprop(err_ptr ↦ GoInterface.nil ∗ srv_ptr ↦ s ∗ ∃ cpv : GoInterface,
      s.[EtcdServer, go!"compactor"] ↦ cpv ∗ compactorOk cpv ∗
      (⌜cpv = GoInterface.nil⌝ ∨ ⌜cfg.AutoCompactionRetention' ≠ W64 0⌝ ∗
        -- (K1, 2026-11-04) the mode's permit, from the compactor's slot where it is built
        ⌜if cfg.AutoCompactionMode' = go!"revision" then
            0 ≤ sint.Z cfg.AutoCompactionRetention' ∧
              ((ρ.rd.kv.cret : Nat) : Int) ≤ sint.Z cfg.AutoCompactionRetention'
          else ρ.rd.kv.cret = 0⌝ ∗ ∃ (T : IProp GF) (γf : GName),
        v3compactor.compactorOk cpv T (v3compactor.runPre
          ⟨srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF), interface.mkOk (go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws,
            interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s,
            srvCompactR s ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF)⟩
          (v3compactor.modePermit cfg.AutoCompactionMode' (srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF))
            (sint.Z cfg.AutoCompactionRetention') γf)) ∗ T))
    with [err srv compactor] as ⟨err, srv, %cpv, compactor, #Hcpok, Hcpt⟩
  · -- `num == 0`: no compactor
    iframe err srv
    iexists _
    iframe compactor
    isplitr
    · iunfold compactorOk; ileft; ipureintro; rfl
    ileft; ipureintro; rfl
  · -- `num != 0`: by the compactor's slot (`v3compactor.bootCfg_build`), `v3compactor.New` in
    -- revision or periodic mode, and the mode's permit (at any compaction mode since the `cmp`
    -- removal's Stage B; at a restart since M6b-1 step 4, 2026-12-10: until then dead, retention 0)
    obtain ⟨Hmode', hPer, Hcrm⟩ := v3compactor.bootCfg_build Hcb
      (by first | exact Hif | simpa using Hif | (intro h; exact Hif (by simp [h])))
    ihave #Hcppkg : isPkgInit (PROP := IProp GF)
        pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor $$ []
    · iPkgInit
    have hNew := h31 cfg.Logger' cfg.AutoCompactionMode' cfg.AutoCompactionRetention'
        ⟨srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF), interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws,
          interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s,
          srvCompactR s ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF)⟩
        hPer
    simp only at hNew
    wp_apply hNew $$ [] as %cp %cperr Hcp
    · iframe #; iapply zapLoggerOk_orNil; iexact Hzlg
    icases Hcp with (⟨%Hcpe, %T, %γf, #Hcpo, HT⟩ | %Hcpe)
    rotate_left
    · rcases Hmode' with h | h
      · exact absurd h Hcpe.2.2
      · exact absurd h Hcpe.2.1
    subst Hcpe
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe err srv
    iexists cp
    iframe compactor
    isplitr
    · iunfold compactorOk; iright; iexists T, _; iexact Hcpo
    iright
    isplitr
    · ipureintro
      first | exact Hif | simpa using Hif | (intro h; exact Hif (by simp [h]))
    isplitr
    · ipureintro; exact Hcrm
    iexists T, γf
    iframe Hcpo HT
  -- the auth store's reader slots: one for the auth applier (2026-11-01, J8a; since P6.2 the apply
  -- thread's auth row's, what the store's `Recover` reads a snapshot's backend with), one for the
  -- KV's (D14i)
  -- (P1/N4) of the auth store's supply, `authRdN - 1` tickets
  have hAN : backend.authRdN = 2 ^ 28 + 128 := rfl
  iunfold authRdSupply at HRDs
  icases replicate_take1 _ _ (by omega) $$ HRDs with ⟨HRD, HRDs⟩
  icases replicate_take1 _ _ (by omega) $$ HRDs with ⟨HRD2, HRDs⟩
  -- (M2) one for the compactor's calls (`srvCompactR`) (until per-type stage B3 also 64 for request
  -- goroutines: the gRPC runs borrow the revocation's inner pool)
  icases replicate_take1 _ _ (by omega) $$ HRDs with ⟨HRDC, HRDstock⟩
  -- `srv.restoreAlarms()`
  rw [show (2 : Nat) = 1 + 1 from rfl]
  icases (ownToks_add 1 1 d.γB.wb).1 $$ Hwb with ⟨Hwb, Hwal⟩
  ihave Hrbo := backend.rbOwnIn_part (GF := GF) _ _ _ $$ Hrbo
  -- The store exists now. The real alarm commit lends us the writer
  -- under the batch lock, so we can register that store before serving.
  let regPost := iprop(mvcc.api.mvccBackend (GF := GF) γm mvcc.api.TimerSlot.callerShare
    (mvcc.api.etcdStorage bkR) PkMV ∗ □ mvcc.api.mvccRegd bkR)
  wp_apply (h32 s cfg.Logger' d (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) (srvOpenQ M) _
      (DFrac.own 1) (fun n => kitSet M n ∧ n ≠ mvcc.leaseName) (((((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert
        go!"auth" authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅)
      (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) regPost
      (kvAlarms (W64 0) A) ⟨kitSet_of M _ (by simp [authBkts, auth.authBkts]), by decide⟩ HalB (kvAlarms_noSpaceOnlyOn _ Hpl0))
    $$ [Hopen Hwal Hwal2 HtokAl alarmStore be Hrbo HbkP Htok HmB]
    as %aerr ⟨%Haerr, Hopen, HbkP, Htok, Hrbo, HregPost, HtokAl, be, %alst, %Halnn, alarmStore, #HalS, HalOn, #HalA⟩
  · iframe #
    unfold backend.wbTok
    rw [← Hbe0]
    iframe Hopen Hwal alarmStore be Hrbo HbkP Htok HtokAl
    isplitl [Hwal2]
    · iExactEq Hwal2; rfl
    have hal : ((((((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert
        go!"auth" authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).lookup go!"alarm").getD ∅ = alarmBk (kvAlarms (W64 0) A) ∧ ((kvAlarms (W64 0) A) : AlarmSet).Nodup := by
      rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
        GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
        rbData_real_lookup d D _ (by decide)]
      obtain ⟨f, -, hb⟩ := imageRestAtG_rest Himg
      rw [hb go!"alarm" (by decide) (by unfold auth.authBkts; decide), restLeasesWith_lookup_other _ _ _ _ (by decide),
        restModel_alarm, HrN.2.1.2.1, Hc0]
      exact ⟨rfl, kvAlarms_nodup _ _⟩
    isplitr
    · ipureintro; exact hal
    isplitr
    · iapply srvPrI_rbUpdS_alarm ρ.rd γ.boot.length γA.ph.ls _ _
        ⟨kitSet_of M _ (by simp [authBkts, auth.authBkts]), by decide⟩
    iunfold backend.alarmSyncObs
    iintro Hidle
    iunfold backend.batchSyncObs
    iintro %st %tx %db %_ Hphys Hghost HW HPk HPr Ho Hnc
    imod mvcc.api.mvccApi_mvccRegd_open_law_holds
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws)
      γm mvcc.api.TimerSlot.callerShare bkR PkMV $$ [$HisKV $HmB $HW] with ⟨HmB, HW, #Hreg⟩
    imodintro
    unfold regPost
    iframe Hphys Hghost HW HPk HPr Ho Hnc Hidle HmB Hreg
  icases HregPost with ⟨HmB, #HregSnapshot⟩
  ihave HleaseCell := (backend.rbCell_congr true d.γB mvcc.leaseName
      (authBucketsAfter ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)))
      ((authBucketsAfter ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅))).insert go!"alarm" (alarmBk (kvAlarms (W64 0) A)))
      (by symm; exact GMap.lookup_insert_ne _ _ (by decide))).1 $$ HleaseCell
  -- (2026-11-02, the backend-auth-split stage) `NewAlarmStore` returns no error (the alarm bucket
  -- is empty), so `restoreAlarms` does not; the tracked buckets idle, as the rest resource holds
  -- them below
  subst Haerr
  (try wp_auto)
  -- `srv.uberApply = srv.NewUberApplier()`: its contract given once the hook is installed
  ipersist alarmStore
  ipersist authStore
  ipersist lessor
  ipersist cluster
  ipersist consistIndex
  ipersist QuotaBackendBytesS
  ipersist WarningApplyDurationS
  -- (prove-ps2-promote) the bounds `Promote`'s sort needs, from the construction's
  have Hb30 : threadBound GF ≤ 2 ^ 30 - 1 := by omega
  ihave #Hlok : lessorOk ρ.rd.kv ρ.rd.kv.lg ρ.rd.kv.au (lease.lessorIface lp) $$ []
  · iapply lessorOk_of_lessorInv h57 h58 h59 Hb30 Hrb lp γl ρ.rd.kv ρ.rd.kv.lg ρ.rd.kv.au
    iframe Hlexp Hlcfg Hlinv Hlspkg HlPool
  -- (lease timing S5 stage B, 2026-12-06) the claim fields' invariant (`srvLeaseClaimInv`): no claim
  -- applied, the lessor not promoted by one; `LeasePromoteExtension` read-only (`bootCfgOk`'s)
  -- (the claim tie's ghost, ledger 2026-12-07) the claim ghost `γcl` at `0`: half in the invariant, half the
  -- apply thread's (`loadLeaseClaim`'s, then `srvRest`'s)
  imod (dghostVar_alloc (GF := GF) (W64 0)) with ⟨%γcl, Hcl⟩
  icases (dghostVar_split (GF := GF) γcl (W64 0) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hcl]
    with ⟨HclI, HclA⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hcl
  imod (inv_alloc srvLeasePrimaryN ⊤ iprop(∃ (pl : Loc) (m c : w64),
      sync.atomic.ownPointer (T' := leaseClaim) (srvClaimLatestAddr s) (DFrac.own 1) pl ∗ claimPtrAt pl c ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) c ∗
      sync.atomic.ownUint64 (srvClaimMineAddr s) (DFrac.own 1) m ∗ claimMineTie ρ.rd.kv s m)) $$ [leaseClaimLatest leaseClaimMine HclI]
    with #Hlcinv
  · inext; iexists null, W64 0, W64 0
    isplitl [leaseClaimLatest]
    · rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef
      iExactEq leaseClaimLatest; first | rfl | simp
    isplitr
    · iunfold claimPtrAt; ileft; ipureintro; exact ⟨rfl, rfl⟩
    iframe HclI
    isplitl [leaseClaimMine]
    · rw [sync.atomic.ownUint64_unseal]; unfold sync.atomic.ownUint64Def
      iExactEq leaseClaimMine; first | rfl | simp
    -- (#90 r46) the own claim `0`: its tie holds trivially
    iunfold claimMineTie; ileft; ipureintro; rfl
  imod sync.init_Mutex iprop(True) ⊤ _ $$ leasePrimaryMu [] with #Hlpm
  · inext; itrivial
  ipersist LeasePromoteExtensionS
  ihave #Hlci : srvLeaseClaimInv (GF := GF) s γcl ρ.rd.kv $$ []
  · iunfold srvLeaseClaimInv
    iframe Hlcinv Hlpm
    iexists _
    iframe LeasePromoteExtensionS
    -- (pg52, ledger 2026-12-11 pg51 (2)) the extension is the cluster's `D` (`lease.minTTLCfg_D`)
    ipureintro; exact ⟨Hbco.2.2.2.2.2.2.2, lease.minTTLCfg_D cfg Hmtc⟩
  -- `srv.loadLeaseClaim(srv.be)` (the fork's): its read through the backend's shared read transaction
  -- (`bk_metaReadTxAnyX`), on the meta reader's token (`HrtX`, lent and given back)
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  -- (the claim tie's ghost) the claim loaded is the claim of the backend's log `A` (its stored index `i`, `HiA`)
  -- (claim tie step 4, G1(a) part 2) the client's half of the backend's open-value keys' flag at `0`, with the
  -- open's record (`bootOkR`'s `Hnew`, `boot_storageR`'s): lent to the loader's reader with its token
  ihave HnOk : backend.okCl (GF := GF) d.γB d.P D $$ [HnOk]
  · iExactEq HnOk; rfl
  iunfold backend.okCl at HnOk
  icases HnOk with ⟨HokO, #HokP⟩
  wp_apply (hLLC none s ρ.rd.kv γcl ρ.rd.kv.lg ρ.rd.kv.au _ _ iprop(mvcc.bkRTx d.γB d.P d.be ∗ backend.okOwn d.γB 0) (W64 0) ρ.rd A
      (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)
      (by first | exact HclD' | (rw [hMo]; exact HclD') | (subst hMo; exact HclD'))) $$ [HrtX HokO HclA]
      as ⟨⟨HrtX, HokO⟩, HclA⟩
  · dsimp only
    iframe # HclA
    isplitl [HrtX HokO]
    · iframe HokO; iunfold mvcc.bkRTx; iunfold apply.bkRT at HrtX; iExactEq HrtX; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (h61 d.γB d.P _ _ (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) d.be) $$ [$HB] as %rt #Hrtf
    iapply HΦ'
    iapply (bk_claimReadTxV h69 h70 h71 h46 h47 h48 d (by first | exact Hci0 | exact HhP) _ _ d.be rt D (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls))
    iframe Hbkpkg Hschpkg HB Hrtf HokP
  ihave HclA : dghostVar (GF := GF) γcl (DFrac.own (1 : Qp).half) (srvClaimM ρ.rd A) $$ [HclA]
  · iexact HclA
  ihave HrtX : apply.bkRT (GF := GF) ({ d with cm := true } : mvcc.KBReal) $$ [HrtX]
  · iunfold apply.bkRT; iunfold mvcc.bkRTx at HrtX; iExactEq HrtX; rfl
  (try wp_auto)
  -- (2026-11-01, J8a-5) the store at the start's alarm set: `Get` answers of it under the user's half
  ihave #Hv3apkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hget := alarmGetIs_st hAG alst d.be (kvAlarms (W64 0) A) $$ [$Hv3apkg $HalS]
  ihave #HquotaBe := apply.quotaBackend_of_isBackend _ _ _ _ _ (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) $$ HB
  wp_apply (h33 s cfg.Logger' alst bc.cl' _ _ _ _ _ _ cfg.QuotaBackendBytes'
      cfg.WarningApplyDuration' (DFrac.own 1) (alarmSt alst d.be (kvAlarms (W64 0) A)) (kvAlarms (W64 0) A)) $$ [be HalOn]
    as %ua ⟨be, HalOn, %up, %uopts, %Hua, %Huopts, Hulate⟩
  · iframe #; iframe be HalOn
  (try wp_auto)
  -- the checkpointer: none, the `LeaseCheckpoint` feature off (`Hlcp`; stage B3, 2026-11-12)
  wp_apply (h21 _ _ _ (some false)) as %fe %Hfe
  · iframe ServerFeatureGateS Hfg Hlcp; ipureintro; simp [serverFeatures]
  obtain rfl := Hfe false rfl
  (try wp_auto)
  -- the post-lock hook: `srv.be.SetTxPostLockInsideApplyHook(srv.getTxPostLockInsideApplyHook())`
  ihave #HsCI : isServerCI s γA cil γ.cl TRow.triv LkW (ciSavedAt gBoot γ.cl) $$ []
  · iunfold isServerCI
    rw [← Hci]
    iframe consistIndex Hcons HbtEnd
    iExactEq HisCI; rfl
  -- the freeze certificate at the installed `srvPrI` and `Hk` (`srvFreezeCert_of` + `lkCertW_writerI` + `hHkOk'`)
  ihave #HfzC : srvFreezeCert γA d.P (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) Hk $$ []
  · iapply (srvFreezeCert_of (Rw := TRow.triv) γA LkW d.P _
      (etcd_dist.Skel.ilCertI ρ.rd γ.boot.length (uint.nat γA.ph.m0.1)) Hk)
    isplitr
    · iexact Hcons
    isplitr
    · ihave HcertW := etcd_dist.Skel.lkCertW_writerI γA (writeLink (etcd_dist.Skel.revisionLink ρ.rd ρ.lw)) ρ.rd γ.boot.length γil $$ Hsrl
      iExactEq HcertW; rfl
    isplitr
    · iintro !>; iapply hHkOk'.1 $$ HpreHk
    iapply hHkOk'.2
  wp_apply (h34 gBoot s γA cil γ.cl (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))) LkW ρ.lw
      (etcd_dist.Skel.crMoveK γA ρ.lw ρ.rd γ.boot.length γil)
      (etcd_dist.Skel.crStepHook γA ρ.rd ρ.lw γ.boot.length γil)) as %hook ⟨%Hhknn, #Hhks⟩
  · iExactEq HsCI; rfl
  (try wp_auto)
  wp_apply (h35 d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) d.be (srvOpenQ M) func.nil hook)
    $$ [Hopen Hhook Hwb] as ⟨Hopen, Hhook⟩
  · iframe HB
    unfold backend.wbTok
    iframe Hopen Hhook Hwb
  imod (backend.plHook_persist (GF := GF) d.γB hook) $$ Hhook with #Hhook
  -- the backend and its hook at the store's instance (`boot_storage`'s `{ d with cm := true }`,
  -- `d`'s names and parameters; R8: the store over mvcc's API, always compacting)
  ihave #HBs : backend.isBackend ({ d with cm := true } : mvcc.KBReal).γB
      ({ d with cm := true } : mvcc.KBReal).P (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      ({ d with cm := true } : mvcc.KBReal).be (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) $$ []
  · iExactEq HB; rfl
  ihave #Hhooks : backend.plHookRO ({ d with cm := true } : mvcc.KBReal).γB hook $$ []
  · iExactEq Hhook; rfl
  (try wp_auto)
  -- the transport
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hmbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hrhpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ipersist ElectionTicks
  ipersist TickMs
  wp_apply h36 as %pdt -
  · iframe TickMs ElectionTicks
  (try wp_auto)
  wp_apply h37 as -
  · iframe Hcid
  (try wp_auto)
  obtain ⟨Hrn1, Hrn5, Hrn6, Hrn7, Hrn8, Hrnν, Hrnsd, Hrnsdo, Hrnss, Hrna0, Hrnt0, Hrnc0, Hrns0, Hrnk0, Hrn10, Hrn11, Hrn12, Hrn13,
    Hrn14⟩ := Hrnames
  -- (2026-10-27) the cluster's kind, at the wrapper's names
  ihave #Hkind : srvClusterOk γrn.srv $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, #Hcl0, -⟩
    rw [srvClusterOk_congr γrn.srv ρ.rd.raft (by simp [RNNames.srv, Hrn1, HρRaft])]
    iexact Hcl0
  -- (D21 M2) what the transport's calls into the server read (`srvProcOk`): the wrapper's
  -- fixed fields split off its struct (the node's among them), the member id, the stats
  imod rnFixed_split (srvRAddr s) rvr $$ r with ⟨#Hfix, Htrf, HlatestTs, Hreplay⟩
  ihave #HNodeC : rnNodeAddr (srvRAddr s) ↦□ rnNodeIface γrn $$ []
  · rw [← Hrn14]
    iunfold rnFixed at Hfix
    iNamed Hfix
    iexact NodeC
  -- (2026-10-31) the WAL's open token (`bootOk`'s) at the wrapper's storage, split: the raft
  -- loop's half and the apply side's
  ihave Hwt : rnWalTok γrn (srvRAddr s) 1 $$ [Hwalo]
  · iunfold rnFixed at Hfix
    iNamed Hfix
    iunfold rnWalTok
    iexists rvr.raftNodeConfig'.storage'
    iframe storageC
    rw [Hrnν]; iexact Hwalo
  icases rnWalTok_split γrn (srvRAddr s) $$ Hwt with ⟨Hwth, Hwtl⟩
  -- (2026-11-03, R2b-1 stages 5-6) the shares: the apply side's with its token and the
  -- durability invariant, the loop's with the stop's claim, the metadata and the purge's right
  -- (wal-link L3) with the storage's contract and a reader token each (`NewStorage`'s)
  -- (ledger "The restart mode's commit receipt is the generation's WAL bound") the node's WAL commit is the mode's `Cb`
  icases Hcbw i0 hw γrn $$ [HQs HQo] with ⟨HQs, HQo, #Hcbc⟩
  · iframe HQs HQo
  -- (I-W; WAL lead 84) the floor raise's witness from a non-empty handed log: the seam's `hn.law`
  icases Hhnl i0 hw γrn $$ [HQs HQo] with ⟨HQs, HQo, #Hhnw⟩
  · iframe HQs HQo
  -- (2026-12-28) a crash-mode member's directory is kept open for good (`snapDirInvL`)
  ihave #Hkpt := snapDirInvL_kept _ _ _ _ $$ Hsdir
  -- (2026-12-28) the member's snapshot directory, by raft's names for the wrapper
  have HslN : γrn.node.snapLoc γrn.id = some γd := by
    have h : γrn.id = id := by first | rw [Hrn5, Hrid] | rw [Hrn5, Hrid, Hid]
    rw [h, Hrn1]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc)
  -- a crash-mode member's directory is kept open for good: its shares are free
  ihave HshA := rnSnapShrOf_kept γrn.node γrn.id γd HslN $$ Hkpt
  ihave HshT := snapDirKeptD_shr γd (1 : Qp).half.half.half $$ Hkpt
  ihave Hwth : rnWalTokA γrn (srvRAddr s) (1 : Qp).half KL.Sd KL.Cb KL.Hn $$ [Hwth Hwapp Hrd2 HshA]
  · iunfold rnWalTok at Hwth
    icases Hwth with ⟨%st0, #Hst0, Hwo⟩
    iunfold rnWalTokA
    iexists st0
    iframe Hst0 Hwo
    iunfold rnFixed at Hfix
    iNamed Hfix
    icombine storageC Hst0 gives %Hsteq
    have Hsteq' : st0 = rvr.raftNodeConfig'.storage' := by
      first | exact Hsteq.symm | exact Hsteq.2.symm
    rw [Hsteq']
    iframe Hrd2 HshA Hsws
    iframe Hwapp Hdur Hbcw Hhnw
    -- (d6 (3b) step 2; member-start lead 22) the own snapshot's evidence is the WAL's hook, both the seam's `KL.Sd`
    isplitr
    · rw [Hrnsd, Hrnsdo]; iintro !> %j Hj; iexact Hj
    isplitr; · ipureintro; exact Hrnsdo
    iexact Hcbc
  -- (P-NSR) the loop's share without the stop's token (`rnWalTokLK`): the token is the lender's
  ihave Hwtl : rnWalTokLK γrn (srvRAddr s) $$ [Hwtl Hwmeta Hwpurge Hrd1]
  · iunfold rnWalTokLK
    iframe Hwtl Hbcw
    iunfold rnFixed at Hfix
    iNamed Hfix
    iexists rvr.raftNodeConfig'.storage', _
    iframe storageC Hrd1
    rw [Hrnν]
    have hidr : γrn.id = id := by first | rw [Hrn5, Hrid] | rw [Hrn5, Hrid, Hid]
    rw [hidr]
    iframe Hwmeta Hwpurge
  ipersist memberID
  ipersist beHooks
  ipersist stats
  -- (restart) the member's snapshot directory: the image's invariant (its first start's, at raft's
  -- names for the member), the data directory's snapshot directory's (wal-link, 2026-11-19: the
  -- invariant over the directory string, which the snapshotter's `isSnapshotter` names; until then
  -- reused through the paths, `snapDirInv_ss_congr` and `Hssp`), and the member's removal counter, at
  -- most one past the image's index (in place of `snapDir_init` and a fresh counter at `0`)
  ihave #HsdirH := snapDirInvL_H _ _ _ _ $$ Hsdir
  ihave #Hsdir : snapDirInvH (config.snapDirOf cfg.DataDir') γd γn.N.img KL.Rm $$ []
  · rw [Hγn.1]; iExactEq HsdirH; rfl
  ihave #Hprocok : srvProcOk γn s id γd $$ []
  · iunfold srvProcOk
    iexists cfg.Logger', bc.cl', sstats, γrn
    rw [← Hid]
    iframe stats memberID HNodeC cluster lg HstepI Hrc Hkind Hzlg HssI
    ipureintro
    exact ⟨by rw [Hrn5, Hrid, Hid], Hssnn, by rw [Hγn.1, Hrn1],
      by rw [Hrn1]; (first | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc) | exact Hsloc)⟩
  ihave #Hnro := srv_netRaftOk h90 h91 h92 h93 γn γd s id $$ [$Hpkg $Hprocok]
  generalize htr : «$r0_ptr» = t
  -- (rafthttp stage 6d) the member's URLs, read-only; it is a member of the directory (raft's peer)
  ihave #HpU : cfg.PeerURLs' ↦*□ U.peer $$ []
  · icases Hcfgro with ⟨#H, -⟩
    iexact H
  have Hdid : γn.dir id ≠ [] := by
    rw [Hγn.2]; exact (Hdirps.1 id).2 (Hrid ▸ Hrmem)
  -- (D22 J-T, 2026-10-27; D43 M5c until then: no pool, the transport frozen) the transport's pool
  -- of `R`s: four for each other member (`ps.filter (· ≠ id)`), the one remote a handler may add
  -- for it (W8: a member not a peer between the snapshot path's `RemoveAllPeers` and `AddPeer`s)
  have HLnd : (ps.filter (· ≠ id)).Nodup := Hrnodup.filter _
  have HLmem : ∀ f, f ∈ ps.filter (· ≠ id) ↔ f ∈ ps ∧ f ≠ id := by
    intro f; simp [List.mem_filter]
  have Hturls : trURLsOk (netRh γn) id U.peer :=
    trURLsOk_of_dir γn dir Hγn.2 Hdirok ps Hdirps.1 id (Hrid ▸ Hrmem) U.peer HpU HfU
  wp_apply (h38 γn t _ (srvLgReader s) γd KL.Rm (config.snapDirOf cfg.DataDir') U.peer (ps.filter (· ≠ id))
      (1 : Qp).half.half.half)
    $$ [«$r0» Hlsf HshT] as %terr Htres
  · iframe «$r0»
    simp only
    rw [Hid]
    iframe Hnro Hss Hsdir HpU Hnet Hlsi Hlsf HrPool Hzlg HssI HshT
    isplitr
    · ipureintro; refine ⟨Hssnn, Hlsnn, ?_, ?_, Hdid, HLnd, Hturls, Hbco.2.2.2.2.2.1⟩ <;> first | rfl | trivial
    · ipureintro; exact HT
  icases Htres with (#HterrE | ⟨%Hterr, %c, %Hc, Htlive, Htoks, #HtrNet, #Htrr, -⟩)
  · -- the transport could not start: the error returned, the store and `b` closed
    ihave %Hterr := hA.ne terr $$ HterrE
    cases terr with
    | nil => exact absurd rfl Hterr
    | ok ei => ?_
    wp_auto_lc 1
    -- (R8) `kv.Close()` over mvcc's API (`KV.Close.contract`): the open token for the closed store
    wp_apply (h42 ws γm) $$ [Hopn] as Hcld
    · iframe #; iframe Hopn
    (try wp_auto)
    -- (R-D1; R8 over mvcc's API) `b.Close()` (deferred, after `kv.Close()`): the backend's whole
    -- open token, by the census (`stop_census_open`): every reader token of the store back, with
    -- the closed store and its backend share, gives the storage's shares; the apply thread's read
    -- token's share, the write budget's (no one registered, `srvWTPool_reclaim`)
    ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN) $$ [HrdKeep HrdP]
    · iapply (hRS γm _ _).2; iframe HrdKeep HrdP
    ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN + 1) $$ [Hrds HrdC]
    · iapply (hRS γm _ _).2; iframe Hrds HrdC
    ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN + 1 + 1)
        $$ [Hrds HrdApp]
    · iapply (hRS γm _ _).2; iframe Hrds HrdApp
    ihave Hrds : mvcc.api.mvccReaders γm mvcc.api.mvccReaderN $$ [Hrds]
    · rw [hRN]; iexact Hrds
    iunfold apply.bkRT at HrtA
    icases HrtA with ⟨-, HoA⟩
    imod srvWTPool_reclaim ({ E₀ with γbe := γbe } : apply.AEnv GF) γp _ _ $$ [Hlc1 HWreg HγbA]
      with HoW
    · iframe Hlc1 HWreg
      isplitr
      · iapply HWBp; ipureintro; rfl
      iexact HγbA
    -- the auth store abandoned: with every reader's ticket and the apply thread's resources, the
    -- realization's share of the open token back (`authAbandonM`), the constructors' half again
    ihave HRDa := rep_cons1 _ _ $$ HRDstock HRDC
    ihave HRDa := rep_cons1 _ _ $$ HRDa HRD2
    ihave HRDa := rep_cons1 _ _ $$ HRDa HRD
    ihave HRDa := rep_cast _ _ (backend.authRdN - 1) $$ HRDa []
    · ipureintro; rw [hAN]
    ihave HRDa : authRdSupply RD $$ [HRDa]
    · unfold authRdSupply; iexact HRDa
    iunfold authAbandonM at HAb
    imod HAb $$ %(kvAuth ρ.rd.kv A) HRDa HAres with HAo
    ihave Hhalf := authOpenM_join M d $$ [Hopen HAo]
    · iframe Hopen HAo
    -- (2026-11-29, the meta-read fix) with the meta reader's share, its slot not yet paid
    iunfold apply.bkRT at HrtX
    icases HrtX with ⟨-, HoX⟩
    ihave HbkP := backend.bkRPool_shares _ _ _ $$ [HbkP HoX HoB]
    · iframe HbkP HoX HoB
    icases HbkP with ⟨-, HoPs⟩
    ihave Hcen := stop_census_open hCR γm dR mvcc.api.TimerSlot.callerShare PkMV $$ [HoA HoW Hhalf HoPs]

    · iframe HoA Hhalf HoPs
      iExactEq HoW; rfl
    imod Hcen $$ [Hcld Hrds HmB] with ⟨HoO1, -⟩
    · iframe Hcld Hrds HmB
    ipersist Hb
    ipersist Hsto
    ipersist Hbk
    wp_apply (hBSCM b bs sto bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
      d.be (some i0)) $$ [HoO1]
    · iframe Hb Hsto Hbk HB HSC HoO1
      ipureintro; exact Hbe0
    iapply HΦ
    ileft
    iframe Htok HterrE
    ipureintro; rfl
  subst Hterr
  (try wp_auto)
  -- `for _, m := range b.cluster.remotes { if m.ID != b.cluster.nodeID { tr.AddRemote(…) } }`
  ihave %Hrmsl := ownSlice_len _ _ _ $$ Hrms
  ihave IH : iprop(∃ (n : w64) (mm : Loc), "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mm ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z bc.remotes'.len⌝) $$ [i m]
  · iexists W64 0, _
    iframe i m
    ipureintro
    constructor
    · decide
    · have := Hrmsl.2; word
  -- the blank fields' leftovers (`"_" ∷ True`, anonymous) cleared, so `wp_for` can name the context
  rw [named_blank_clear (iprop(True) : IProp GF)]
  iNamed
  wp_for IH
  wp_if_destruct
  all_goals (try rw [if_pos (decide_eq_true Hif)])
  all_goals (try wp_auto)
  all_goals (try (replace Hif : sint.Z n < sint.Z bc.remotes'.len := of_decide_eq_true (go.intoVal_inj Hif)))
  · -- (the partition plan's S1, 2026-10-20) no remotes (`bootOk`'s `Hrms0`: a new cluster's
    -- bootstrap), so the loop's body is dead: `AddRemote` is never called, and the transport's
    -- list of remotes stays `[]` (`transportRemotes t []`, for `srvNetMember`)
    exfalso
    have Hlen : rms.length = 0 := by rw [Hrms0]; rfl
    unfold sint.nat at Hrmsl
    first
      | (have h5 : (BitVec.toInt bc.remotes'.len).toNat = 0 := by rw [← Hrmsl.1, Hlen]
         have h9 : sint.Z bc.remotes'.len ≤ 0 := Int.toNat_eq_zero.mp h5
         have := Hn.1; omega)
      | word
      | (have h4 : n.toInt < BitVec.toInt bc.remotes'.len := (Classical.byContradiction fun hc => by simp [hc] at Hif <;> exact Bool.false_ne_true (go.intoVal_inj Hif)); have := Hrmsl.1; have := Hrmsl.2; have := Hn.1; omega)
  try (rw [if_pos (by simp [Hif])]; wp_auto)
  -- `for _, m := range b.cluster.cl.Members() { … tr.AddPeer(…) }`: (D21 M2) the members'
  -- records, each naming its member's own URLs (`bootOk`'s `Hmembers`, the directory `dir`)
  -- (2026-12-11) of the apply thread's members (`Hmem`), the recovered ones, the directory's (`Hmembers`)
  ihave %HmdB := Hmembers
  ihave #Hmbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply (members_wp_dir hMem bc.cl' _ _ dir HmdB) $$ [Hmem]
    as %msl ⟨%mps, %Hmps, Hmsl, Hmso, Hmem⟩
  · iframe #; iframe Hmem
  icombine Hmem Hvt as Hmem
  ihave %Hmsll := ownSlice_len _ _ _ $$ Hmsl
  simp only [List.length_map] at Hmsll
  have Hpsl : mps.length ≤ 2 ^ 20 := by
    have h := congrArg List.length Hmps
    simp only [List.length_map, List.length_take] at h
    have := Hdirps.2
    omega
  obtain ⟨Hcl, Hcd, HcR, HcL, Hcq⟩ := Hc
  simp only at Hcl
  rw [Hid] at Hcl
  -- (rafthttp stage 6d) the loop's invariant: the ids `AddPeer` was called for (`L`, with the
  -- transport's live state), each other member's so far
  ihave IH2 : iprop(∃ (n : w64) (mm : Loc) (L : List w64), "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mm ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z msl.len ∧ L.length ≤ (sint.Z n).toNat⌝ ∗
      "%Hcov" ∷ ⌜∀ (k : Nat) (p : Loc × w64), k < (sint.Z n).toNat → mps[k]? = some p →
        p.2 ≠ id → p.2 ∈ L⌝) $$ [i m Htlive]
  · iexists W64 0, _, []
    iframe i m Htlive
    ipureintro
    refine ⟨⟨by decide, by have := Hmsll.2; word, by simp⟩, fun k p hk _ _ => ?_⟩
    exact absurd hk (by simp)
  -- the result's ghost state is allocated at the end (`wp_fupd`)
  iapply wp_fupd
  -- the loop gets what it reads only (`wp_for` generalizes the whole context into its invariant,
  -- and `wp_for_post` reframes it at every iteration); the rest waits after it, with the ids added
  wp_join (iprop(∃ (L : List w64),
      "b" ∷ b_ptr ↦ b ∗ "Hb" ∷ b ↦ bs ∗
      "nodeID" ∷ bs.cluster'.[bootstrappedCluster, go!"nodeID"] ↦ bc.nodeID' ∗ "tr" ∷ tr_ptr ↦ t ∗
      "Hmsl" ∷ msl ↦* List.map Prod.fst mps ∗
      "Hmso" ∷ ([∗list] p ∈ mps, memberDirIs dir p.fst p.snd) ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hcov" ∷ ⌜∀ f, f ∈ ps.take (min (uint.nat i) γ.boot.length) → f ≠ id → f ∈ L⌝))
    at (App (App (App (Val doFor) _) _) _) with [b Hb nodeID tr Hmsl Hmso IH2]
    as ⟨%L, b, Hb, nodeID, tr, Hmsl, Hmso, Htlive, %Hcov⟩
  · wp_for IH2
    wp_if_destruct
    all_goals (try rw [if_pos (decide_eq_true Hif)])
    all_goals (try wp_auto)
    all_goals (try (replace Hif : sint.Z n < sint.Z msl.len := of_decide_eq_true (go.intoVal_inj Hif)))
    · obtain ⟨px, Hpx⟩ : ∃ px, mps[(sint.Z n).toNat]? = some px :=
        ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hmsll; word)⟩
      have Hmx : (mps.map Prod.fst)[(sint.Z n).toNat]? = some px.1 := by
        rw [List.getElem?_map, Hpx]; rfl
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z msl.len := ⟨Hn.1, Hif⟩
      have Hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by
        unfold sint.nat at Hmsll; word
      have Hpxps : px.2 ∈ ps := by
        have h : px.2 ∈ ps.take (min (uint.nat i) γ.boot.length) := by
          rw [← Hmps]; exact List.mem_map.2 ⟨px, List.mem_of_getElem? Hpx, rfl⟩
        exact List.mem_of_mem_take h
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ (sint.Z n) _ _ px.1 Hn.1 $$ [Hmsl] as Hmsl
      · iframe Hmsl; ipureintro; exact Hmx
      icases (BigSepL.bigSepL_lookup_acc_impl
          (Φ := fun _ (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2) Hpx)
        $$ Hmso with ⟨Hmo, Hmso⟩
      iunfold memberDirIs at Hmo
      icases Hmo with ⟨%Hmnn, %mpu, %mcu, %mil, %mnm, %mpus, %mcus, Hmid, Hmpu, Hmil, Hmnm, Hmcu, Hmpus, Hmcus, %Hmok⟩
      (try wp_auto)
      wp_if_destruct
      · ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        have Hpid : px.2 = id := by rw [← Hid]; simpa using Hif
        wp_for_post
        iframe
        iexists n + W64 1, _, L
        iframe
        ipureintro
        refine ⟨⟨by word, by word, by omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps id L L _ px Hpx Hcov (fun _ h => h) (fun h => absurd Hpid h)
      · have Hpid : px.2 ≠ id := by rw [← Hid]; simpa using Hif
        obtain ⟨Hne, Hpl, Hown, Hpm⟩ :=
          addPeer_dir γn dir Hγn.2 Hdirok ps Hdirps.1 px.2 Hpxps mpus Hmok
        wp_apply (h41 γn t c L px.2 mpu (DFrac.own 1) mpus Hne Hpl Hown
            (by rw [Hcl]; exact fun h => Hpid h.symm) Hpm) $$ [Htlive Hmpus]
          as ⟨Htlive, Hmpus⟩
        · iframe Htlive Hmpus
        (try wp_auto)
        ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        wp_for_post
        iframe
        iexists n + W64 1, _, L ++ [px.2]
        iframe
        ipureintro
        refine ⟨⟨by word, by word, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps id L (L ++ [px.2]) _ px Hpx Hcov
          (fun x hx => List.mem_append_left _ hx) (fun _ => List.mem_append_right _ (by simp))
    · wp_join_done
      iexists L
      iframe
      ipureintro
      -- (member-start lead 23a) every recovered member other than this one (`Members()`' ids, `ps.take k0`)
      intro f hf hne
      rw [← Hmps] at hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
      obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
      exact Hcov k p (by have h1 : mps.length = (sint.Z msl.len).toNat := Hmsll.1; omega)
        (by rw [List.getElem?_eq_getElem hk, hkp]) hne
  -- `srv.r.transport = tr`; the result
  have hU64 : ∀ u : Loc, u ↦ (zero_val Perennial.sync.atomic.Uint64) ⊢
      sync.atomic.ownUint64 (GF := GF) u (DFrac.own 1) (W64 0) := by
    intro u; rw [sync.atomic.ownUint64_unseal]; unfold sync.atomic.ownUint64Def; exact .rfl
  have hHalves : ∀ (γg : GName) (n : Nat), ghostVar (GF := GF) γg 1 n ⊢
      ghostVar γg (1 : Qp).half n ∗ ghostVar γg (1 : Qp).half n := by
    intro γg n
    have h := ghostVar_split (GF := GF) γg n (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    exact wand_entails h
  -- the transport, started: (rafthttp stage 6d) frozen, every other member a peer; the network's
  -- transport, its `Send` with the raft loop's key (fixed to it now)
  -- (D22 J-T, 2026-10-27: until then frozen here, D41) the transport stays live, the apply
  -- thread's (`srvApRes`). (Until J8a-7, 2026-11-01, opened here and the no-remote tokens
  -- collected, `srvTrTok`'s.)
  ihave #Hst : trState γn t c $$ [Htlive]
  · iunfold trLive at Htlive; icases Htlive with ⟨#H, -⟩; iexact H
  have HcLm : ∀ f, f ∈ c.L ↔ f ∈ ps ∧ f ≠ id := by
    intro f; rw [HcL, List.mem_filter]; simp
  ihave #Htrall0 := HtrNet
  imod (srvSendKey_fix γk s t c) $$ Hk with #Hkx
  ihave #Htrall : netTransport γn id (transportIface t) (srvTrKey γn γk) iprop(False) $$ []
  · rw [← Hcl]
    iapply netTransport_noStop
    iapply (netTransport_of_key γn c.lid (transportIface t) γk s t c HcR) $$ Hkx Htrall0
  -- the transport's reader tokens: the raft loop's key, `CutPeer`'s and `MendPeer`'s, and the
  -- requests' its handler serves
  icases replicate_take1 _ _ (by omega) $$ Htoks with ⟨HtokS, Htoks⟩
  icases replicate_take1 _ _ (by omega) $$ Htoks with ⟨HtokP, Htoks⟩
  icases replicate_takeN _ http.httpProcSlots _ (by omega) $$ Htoks with ⟨HtokServe, HtokRest⟩
  -- (rdslot, 2026-11-22) two more for the server's transport slots (`srvTrReader`): the
  -- compactor's (`srvCompactR`; M6b-1 step 4, 2026-12-10) and `adjustTicks`'s (`srvMonitorRes`); the rest
  -- for the inner pool
  icases replicate_take1 _ _ (by have := hMR; have := hHP; omega) $$ HtokRest with ⟨HtokC, HtokRest⟩
  icases replicate_take1 _ _ (by have := hMR; have := hHP; omega) $$ HtokRest with ⟨HtokA, HtokRest⟩
  ihave Hsend : srvTrKey γn γk $$ [HtokS]
  · iapply srvTrKey_of_trTok γn γk s t c HcR $$ [HtokS]
    iframe #
    iexact HtokS
  ihave HServe : srvServeSlots γn ⟨t, c⟩ $$ [HlgServe HtokServe]
  · unfold srvServeSlots srvServeRes
    simp only
    rw [HcR]
    iapply replicate_sep $$ [HlgServe HtokServe]
    iframe
  -- the read names
  iunfold srvReadNamesFreshNK at Hrd
  icases Hrd with ⟨Hcursor, Hap, Hcm, Hnot, Hlogs, Hpend, Hkhi⟩
  -- (restart) the certificates' bound at the image's KV model
  imod (ghostVar_update (kvModel ρ.rd.kv A).length _ _) $$ Hkhi with Hkhi
  icases hHalves _ _ $$ Hkhi with ⟨Hkhi1, Hkhi2⟩
  ihave #Hrlb := Hrlb0
  ihave #HkvSG : srvApi.kvStoreInvG (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs $$ []
  · iExactEq HkvS; rw [srvApi.kvStoreInv_eq]; cases false <;> rfl
  ihave #Hlrdinv : lease.lessorRdInv (GF := GF) γl $$ []
  · ihave #Hli := Hlinv
    iunfold lease.lessorInv at Hli
    icases Hli with ⟨-, -, -, #H⟩
    iexact H
  icases Hthr with ⟨%kth, Hthr, %Hkth, #HsupT⟩
  have hci : ciEff γA kth = i := by
    unfold ciEff
    rcases Hkth with h | h
    · split <;> (try rw [h]) <;> exact Hm0.2.1
    · rw [if_pos h]; exact Hm0.2.1
  imod (etcd_dist.Skel.crEffRaiseShares γA (1 : Qp).half.half (1 : Qp).half.half.half ρ.lw ρ.rd γ.boot.length γil
      ⟨kth, γA.m0.1, W64 0, false⟩ γA.m0.1 rfl (by simp only; rw [hci, Hm0.2.1]; exact Int.le_refl _))
    $$ [$Hcons $Hlw8R $Hthr] with ⟨Hlw8R, Hthr⟩
  have hzR : ρ.rd.raft.ai0 = W64 0 := by rw [HρRaft]
  imod etcd_dist.Skel.restartOpenGateInv_crPublish Hp ρ.rd γA πR dR ρw γpreR γgateR γstR γretR
      ρ.lw E₀.γs D A (1 : Qp).half.half TRow.triv γ.boot.length γil
      ⟨kth, γA.m0.1, γA.m0.1, false⟩ hzR rfl
      (by simp only; rw [hzR, Hm0.2.1]; have := HiA; word) hπR
      $$ [$HgateR $HlendR $Hlc3 $HgateDiscR $HstR $HtokR $Hcons $Hlw8R $HilK $Hthr
        $HbtEnd $HAr $HlastR $HcrBoot]
    with ⟨#HpublishedR, ⟨%nmR, #HlpR, HglR⟩, HtokR, HubP, #HilInst, Hthr, Hcr0, Hw0, HckSl⟩
  ihave #HpubDetailsR := HpublishedR
  iunfold etcd_dist.Skel.restartPublished at HpubDetailsR
  icases HpubDetailsR with ⟨%lwP, %nmP, %kvP, %γmP, %hnm, #HpubP, -, -⟩
  have hwp : lwP = ρ.lw := Option.some_inj.mp hnm.1.symm
  subst lwP
  have HnmP := hnm.2
  rw [HρRaft] at HnmP
  have hA3 : claimOfP d.P D = kvClaim ρ.rd.kv A := by
    rw [claimOfP_KB d D]; exact HclD'
  ihave Hck := etcd_dist.Skel.ckHalf_of_quarter_and_lpQ γA.ph.ck (claimOfP d.P D) $$ [HckQ HckSl]
  · isplitl [HckQ]; · iExactEq HckQ; rfl
    rw [hA3]; iexact HckSl
  imod srvApi.compactFloor_of_share Hp _ γm (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) E₀.γs
    (1 : Qp).half.half.half (crevOf ρ.rd.kv A) $$ HkvSG Hcr0 with ⟨Hcr0, #Hfloor0⟩
  imod srvApi.writer_facts (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) Hp Hr _ γm E₀.γs (kvModel ρ.rd.kv A)
    (crevOf ρ.rd.kv A) $$ HkvSG Hw0 with ⟨Hw0, #Hlb0, #Hnx0, -, -⟩
  ihave #HsupT2 := ciLoadSup_eff _ γA _ γA.m0.1 $$ HsupT

  ihave Hlown := (lease.leaseOwn_eq (restartLeaseItems_eq ρ.rd A)) $$ Hlown
  imod (srvApi.tie_alloc (srvApi.kvNx ρ.rd)
      (clusterNoSnap ρ.rd.raft.raft.cl → decide (ρ.rd.kv.lm ≠ lease.Mode.none) = false) γl E₀.γs _
      (kvModel ρ.rd.kv A) (kvModel ρ.rd.kv A) none _ (List.prefix_refl _) rfl)
    $$ [HlWt Hlown Hst4] with ⟨%γwt, %s0, #HwTie, Hlown, HWt⟩
  · iframe Hlrdinv HlWt Hlown Hst4
    isplitr
    · imodintro; iexact Hnx0
    imodintro; iexact Hnx0
  ihave Hwb : |={⊤}=> ∃ wb : Option lease.LWin, ⌜ρ.rd.kv.lg = false → wb = none⌝ ∗
      lease.leaseOwnW γl (appliedTableM ρ.rd A).ids (srvApi.itemsOfLog (kvModel ρ.rd.kv A)) wb ∗ srvApi.winTok γwt wb $$ [Hlown HWt]
  · cases hlg : ρ.rd.kv.lg
    · imod (srvApi.tie_free (srvApi.kvNx ρ.rd) _ (fun _ => hlg) γl E₀.γs γwt _ _ _)
        $$ [$HwTie $Hlrdinv $Hlown $HWt] with ⟨Hlown, HWt⟩
      imodintro
      iexists none
      iframe Hlown HWt
      ipureintro; intro _; rfl
    · imodintro
      iexists _
      iframe Hlown HWt
      ipureintro; intro h; cases h
  imod Hwb with ⟨%wb, %Hwb, Hlown, HWt⟩
  let row := if ρ.rd.kv.lm = .revocable then some (liveRow (GF := GF) ρ.rd.raft reg ρ.rd.kv) else none
  let Eactive := ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF)
  have hγs : envAgree (GF := GF)
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) E₀ :=
    -- (R8) the stand-in's witness the server's (`specG`'s premise `E₀.Nx = kvNxM ρ.rd`)
    ⟨rfl, HNx0.symm, rfl⟩
  -- the indices
  -- (#90 S7b, pg34) T3′'s floor's `¼` of `γcl`, split off the apply thread's half (`loadLeaseClaim`'s), for the
  -- applied index's invariant (`appliedFloor`)
  icases (dghostVar_quarters _ _).2 $$ HclA with ⟨HclA, HclF⟩
  -- the indices (restart: the apply thread's ghost applied index at the image's `i`)
  imod (srvIndices_allocR s
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) ρ.rd ⊤ A i
      (by rw [HρRaft]) (by have := HiA; word) (srvClaimM ρ.rd A) (by unfold srvClaimM; exact Int.le_refl _))
    $$ [appliedIndex] [committedIndex] [term] Hap Hcm Hlogs Hpend [] HAr [] HclF
    with ⟨#Hai, Haown, #Hal0, #Hcmi, Hcmown, #Hti⟩
  · iapply hU64; iexact appliedIndex
  · iapply hU64; iexact committedIndex
  · iapply hU64; iexact term
  · iexact Hlb0
  · -- (m5a) the published start state at the image's index (`au = false`: the image's auth state the
    -- start's, `kvAuth_st0_of_lb`)
    -- (#92) at the recovered state (`appliedPubM_restartAt`, codex-1's)
    iapply (appliedPubM_restartAt _ ρ.rd A i (by rw [HρRaft]) (by have := HiA; word))
    · iexact HAr
    · iExactEq Hpub0; rfl
    · iExactEq Hfloor0; rfl
  -- the KV invariants (restart: the certificates at the image's KV model)
  have hlenA : (kvModel ρ.rd.kv A).length < 2 ^ 63 := by
    rw [restartNames_kvModel HrN]; have := Hist.2; omega
  imod (kvCertInv_allocR ρ.rd.raft ρ.rd.kv ⊤ A (by rw [Hlog0]; simp) hlenA) $$ [Hcok] Hkhi1 HAr
    with ⟨#Hkci, #HkcA⟩
  · iexact Hcok
  -- (m5a, the stop design (c)) the auth store's invariant out of the cap's resource, before the tie takes
  -- it: the stop's closer (`srvCleanupOn`)
  -- (#92) the cap at the recovered history, tied to the image's committed prefix (`authHistTie_alloc_restart`)
  ihave HcapM2 : iprop(auth.capAuth γa (srvHist ρ.rd.kv A) ∗ ∃ R : IProp GF, auth.authInv astl R (.on γa))
    $$ [HcapM]
  · have hM := HM0.2.1 trivial
    subst hM
    iunfold authCapM at HcapM
    icases HcapM with ⟨Hcap, %R, #Hinv⟩
    iframe Hcap
    iexists R; iexact Hinv
  icases HcapM2 with ⟨Hcap, %Rau, #HauInv⟩
  imod authHistTie_alloc_restart (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) ρ.rd γa astl A ⊤ (HM0.2.1 trivial) $$ Hcap [] HAr
    with #Htie
  · iexists Rau; iexact HauInv
  -- the mints
  have hργ : ρ.raft.raft = γ := by simp only [ReqNames.raft, HρRaft]
  imod (srvMintInv_alloc ρ ⊤) $$ [] [] with #Hmint
  · iexact Hpmint
  · iexact Hrdctx
  -- `lead`, `leadTimeMu`, `bemu`
  imod leadCell_alloc (srvLeadAddr s) γ.cl bc.nodeID' $$ [lead] with #HleadCell
  · iapply hU64; iexact lead
  ihave #Hlead := leadCell_read s _ _ $$ HleadCell
  ihave #Hsyncpkg : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  imod sync.init_RWMutex (leadTimeP s) (E := ⊤) (srvLeadTimeMuAddr s) $$ [leadElectedTime] leadTimeMu
    with Hltslots
  · inext; iunfold leadTimeP; iexists _; iexact leadElectedTime
  icases sync.ownRWMutex_slots_guard _ _ $$ Hltslots with ⟨Hltslots, #Hltg⟩
  -- (M2) one for the compactor's calls (`srvCompactR`)
  icases replicate_take1 _ _ (by omega) $$ Hltslots with ⟨HltC, HltRest⟩
  -- (D22 receiver epochs, S7b) half of `s.be` the apply thread's (`srvBeOwn`); until then (D19i
  -- part 2) kept out of `bemu` for good, the storage version monitor's
  icases (typedPointsto_dfractional (GF := GF) (srvBeAddr s) (srvBeIface d.be)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) |>.1 $$ [be] with ⟨be, beA⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact be
  -- (#92 row 6b-1) `bemu`'s half of `γbe`: a quarter `bemuP`'s, a quarter the defragmentation cell's (closed)
  icases (dghostVar_split (GF := GF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)) $$ [Hγbm] with ⟨Hγbm, HγbD⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbm
  imod sync.init_RWMutex (bemuP s γbe γlv) (E := ⊤) (srvBemuAddr s) $$ [be Hγbm HoB] bemu with Hbmslots
  · inext; iunfold bemuP; iexists ({ d with cm := true } : mvcc.KBReal)
    iframe be Hγbm
    isplitr [HoB]
    · iunfold srvBeRO
      iexists d.gx, batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
      isplitr
      · iexact HBs
      isplitr
      · iexact Hhv
      isplitr
      · iExactEq Hrdp; rfl
      isplitr
      · iExactEq HnoC; rfl
      isplitr
      · ipureintro; exact ⟨HmB, HmrB⟩
      ipureintro; exact Hci0
    -- (2026-12-05, `/version`'s item 1) `bemu`'s open share, the pool's freed one (`boot_storage`'s)
    ileft; iExactEq HoB; rw [bemuP_QpMul_one]
  let Eguard := { E₀ with γ := γm, γbe := γbe, γlv := γlv, γl := γlk, BkTie := srvBkTie dR }
  ihave #HroR : srvBeRO (GF := GF) dR $$ []
  · iunfold srvBeRO
    iexists d.gx, PkMV, etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls
    isplitr; · iexact HBs
    isplitr; · iexact Hhv
    isplitr; · iExactEq Hrdp; rfl
    isplitr; · iExactEq HnoC; rfl
    isplitr
    · ipureintro; exact ⟨HmB, HmrB⟩
    ipureintro; exact Hci0
  imod SnapshotRow.newPin (GF := GF) ρw with ⟨%p, HpinR, HpinTicket⟩
  ihave HbkPR : backend.bkRPool dR.γB dR.P dR.be $$ [HbkP]
  · iExactEq HbkP; rfl
  ihave HrtAR : apply.bkRT dR $$ [HrtA]
  · iExactEq HrtA; rfl
  imod etcd_dist.Skel.bootStorage_to_guardedRow Hp backend.backend.wp_Snapshot s Eguard γA p ρ.lw ρw γretR g_t dR PkMV nmR rfl
    $$ [$HmB $HobsR $HretWR $HlendR $HtokR $HlpR $HglR $HubP $HpinR $beA $HγbA $HroR $HbkPR $HrtAR $Hlv]
    with ⟨HmB, #HshS, HbeGuard⟩

  ihave HbeStart := etcd_dist.Skel.guardedRow_to_crRestartRow backend.backend.wp_Snapshot s Eguard p ρ.lw $$ HbeGuard
  icases replicate_take1 _ _ hM1 $$ Hbmslots with ⟨Hbmr, Hbmslots⟩
  -- (D19g (b)) `v3rpc.Server`'s reader slot of `bemu`
  icases replicate_take1 _ _ (by omega) $$ Hbmslots with ⟨Hbmr2, Hbmslots⟩
  -- (per-type stage B2, r5 §3.2's row `bemu`) the gRPC run pool's raw stock (`srvServeStock`)
  have hPv : srvRevokePoolN = 268435455 := by unfold srvRevokePoolN backend.rdPoolN; omega
  icases replicate_takeN _ srvRevokePoolN _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmP, Hbmslots⟩
  icases replicate_takeN _ srvRevokePoolN _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmV, Hbmslots⟩
  -- (D19i part 2) the storage version monitor's
  icases replicate_take1 _ _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmSV, Hbmslots⟩
  -- (#99 boot5) `monitorKVHash`'s (`srvCorruptRaw`)
  icases replicate_take1 _ _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmK, -⟩
  -- the raft node, its transport installed
  ihave #Henv : rnEnvOk (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk) true) γrn $$ []
  · iapply (rnEnvOk_of_clusterM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) γrn
      (by rw [Hrn1, hργ]) (by rw [Hrn6]; simp only [ReqNames.raft, HρRaft])
      (by rw [Hrn6]; simp [ReqNames.raft, HρRaft]) (by simp only [ReqNames.raft, HρRaft])
      (by rw [Hrn1, Hrule, Hc0]) id (srvTrKey γn γk) (srvTrStopK γk)
      (by rw [Hrn5, Hrid]))
    iframe Hkvinv Hsrl
    iapply clusterWorkloadOkM_of ρ E₀
    iframe Hkvinv Hsrl HNZ0
  -- (R2b-3d stage 5c) the `transport` field read-only before the install: the environment's
  -- `Stop` names it (`srvTrStop`)
  ipersist Htrf
  imod Hinst $$ %(srvRAddr s) %s %(interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
    [Henv] [Hcmi] [] [] [] [HlatestTs] [Hreplay] [] [Hrtm] %HtickB with ⟨#Hrn, Hrdone, #Hnodef, #Hprop, -⟩
  · iexact Henv
  · iexact Hcmi
  · simp only [srvErM]; iexact Hrdctx
  · iexact Hfix
  · iexact Htrf
  · iexact HlatestTs
  · iexact Hreplay
  · -- (D21 M2) the raft wrapper's messages carry their bundle into the network
    ihave #Htrall' : netTransport γn id (transportIface t)
        (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk) true).S
        (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk) true).ST
        (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk) true).SB $$ []
    · rw [show (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk) true).S = srvTrKey γn γk
        from rfl,
        show (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk) true).ST = srvTrStopK γk
        from rfl]
      -- (R2b-3d stage 5c) its `Stop` at the server's stop right (`srvTrStop`), the apply thread's
      -- live transport (until then `False`, `Htrall`'s)
      iapply (netTransport_srvTrStop hPeerStop hRemoteStop γn id γk (s, t, c.lid, c.γd, c.γs, c.γr, c.γv) s t
        rfl rfl)
      iframe Hrhpkg Hkx Htrf Htrall
      -- (2026-12-28) giving back the directory's share
      iintro !> Hsh
      simp only [srvErM]
      iunfold rnSnapShrOf
      iexists c.γd
      iframe Hsh
      ipureintro; simp only [ReqNames.raft, HρRaft]; rw [Hcd]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc)
    iapply isRNTransport_of_net γn id $$ [] Htrall'
    iintro !> %m HM
    simp only [srvErM]
    rw [Hγn.1, ← hργ]
    iapply (srvMsgNet_bundle _ id m) $$ [HM]
    iexact HM
  · iexact Hrtm
  -- (restart, P3) `run`'s snapshot contract at the restart point: the storage's snapshot at
  -- `|A.take σ.b| = σ.b`, the base's term (`restart_snapOnceR`, `restart_lastTerm`)
  ihave %HlastT := restart_lastTerm γ A σ (by omega) (walReadFacts_F3 σ Hwrf) $$ [HA0 Hcert]
  · iframe HA0 Hcert
  -- (I-N; member-start lead 23a, step D) the records' conf state the applied members' at `A` from the node's recovered
  -- `k0 = min i bootLen` (`restart_confView`: the voters past the bootstrap batch, the boot prefix inside it)
  ihave ⟨%msR, #HmsR, HsnapR⟩ := restart_snapOnceR h85 _ γrn (srvRAddr s) bv.storage' γs σ cs
      ρ.rd.raft A Hrn7 Hrns0 (by omega) (by rw [HρRaft, Hrnk0]; simp only [List.nil_append]; exact Hcsv)
      (by rw [HρRaft, Hrnk0]; simp only [List.nil_append]; exact Hmsz)
      $$ Hpkg Hrn [] Hmsnone [Hcursor]
  · rw [Hrn1]; iExactEq Hminv; rfl
  · iExactEq Hcursor; rfl
  ihave #Hrn' := Hrn
  iunfold isRaftNode at Hrn'
  iNamedPrefix Hrn' "N"
  -- the lessor
  -- (the lease-expiry plan's X4) at the environment's grant flag and the deployment's auth setting
  -- (no-mode N3 m5a)
  -- (R8) the lessor's and the auth store's apply contracts at the store's backend and the frozen
  -- hook (`snap_isApplyLessor`, `snap_isAuthStore`, as the snapshot walk's)
  ihave #HlinvM : lease.lessorInv lp (mvcc.api.mvccLeases γm) $$ []
  · rw [Hγl]; iexact Hlinv
  -- (#90 pg57 (3)) the lessor's minimum TTL cell (`NewLessor`'s), at the cluster's `mt` (`Hmteq`)
  ihave #Hlmt : lease.lF go!"minLeaseTTL" lp ↦□ ρ.rd.kv.lt.mt $$ []
  · rw [← Hmteq]
    first | iexact Hlmt0 | (iExactEq Hlmt0 <;> rfl)
  ihave %hprLive := etcd_dist.Skel.srvPrI_ne_trivial (GF := GF) ρ.rd γ.boot.length γA.ph.ls d
  have hrowMode : row ≠ none ↔ m = .revocable := by
    simp [row, lease.bootCfg_lm Hlbc]
  imod srvTag_boot Eactive ρ.rd A m γl (appliedTableM ρ.rd A).ids (srvApi.itemsOfLog (kvModel ρ.rd.kv A)) wb
    Hγl (by rw [HρRaft]) hrowMode hprLive (by intro _ id; rw [appliedTableM_true, HρRaft]; rfl)
    $$ [$Hlown $Hlrvk $Hlrdinv $HAr] with
      ⟨Hlown, Hlhandles, HdomGate, Htag, #HmemberTag⟩
  ihave #Hjournal : srvJournal Eactive ρ.rd $$ []
  · iunfold srvJournal; iintro !> %hm
    ihave Hmt := HmemberTag $$ %(show m = .revocable by rwa [← lease.bootCfg_lm Hlbc])
    iunfold etcd_dist.server.memberTag at Hmt
    icases Hmt with ⟨%hp,#Hmon⟩
    iframe Hmon; ipureintro; exact Or.inl hp.1
  ihave #Hapl := snap_isApplyLessorLegacy Eactive (U := membership.memUrls (memBoot γ.boot)) h49 h50 h51 h52 h53 h54 h55 h56 h95 M alst astl lp bc.cl'
      ({ d with cm := true } : mvcc.KBReal) γm (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) hook Hhknn HlP (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
    (fun h => False.elim (hprLive h)) $$ [$Hpkg $Hlbe $Hlcfg $Hlmt $HlinvM $HBs $Hhooks]
  ihave #Hast0 := snap_isAuthStoreNoRW M astl RD ({ d with cm := true } : mvcc.KBReal)
      (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) hook Hhknn
      (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) $$ [$HisAuth $HBs $Hhooks]
  ihave #Hast : apply.isAuthStore ast (fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) hook
      (srvBkTie ({ d with cm := true } : mvcc.KBReal)) RD M
      iprop(False) $$ []
  · rw [Hastl]; iexact Hast0
  -- the persistent fields
  ipersist reqIDGen
  ipersist firstCommitInTerm
  ipersist clusterVersionChanged
  ipersist errorc
  ipersist compactor
  ipersist MaxRequestBytesS
  ipersist ClientCertAuthEnabledS
  -- (D22 S-h) `s.inflightSnapshots`'s invariant, from the field's zero value
  ihave Hinfl0 : sync.atomic.ownInt64 (GF := GF) (srvInflightAddr s) (DFrac.own 1) (W64 0)
    $$ [inflightSnapshots]
  · rw [sync.atomic.ownInt64_unseal]
    unfold sync.atomic.ownInt64Def
    rw [show ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : sync.atomic.Int64) =
      zero_val _ from rfl]
    iexact inflightSnapshots
  imod inv_alloc srvInflightN ⊤
    iprop(∃ n : w64, sync.atomic.ownInt64 (GF := GF) (srvInflightAddr s) (DFrac.own 1) n)
    $$ [Hinfl0] with #HinflI
  · inext; iexists _; iexact Hinfl0
  ihave #Hinfl : srvInflight s $$ []
  · iunfold srvInflight; iexact HinflI
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr5, Hlgrs⟩
  icases replicate_take1 _ _ hM1 $$ Hfcnr with ⟨Hfcr, Hfcnr⟩
  -- (#102 item 11) `monitorClusterVersions`'s slot of the notifier
  icases replicate_take1 _ _ (by omega) $$ Hfcnr with ⟨HfcrM, -⟩
  -- (D19i part 2) the storage version monitor's `lgMu` reader slot
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgSV, Hlgrs⟩
  -- (audit B4a) `monitorDowngrade`'s `lgMu` reader slot, and the monitors' configuration fields
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgMon, Hlgrs⟩
  -- (M2) one for the compactor's calls (`srvCompactR`)
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgC, Hlgrs⟩
  -- (per-type stage B2, r5 §3.2's row `lgMu`) `Start`'s counted stock of two (`srvServeBuilt`)
  icases replicate_take2 _ _ (by omega) $$ Hlgrs with ⟨HlgS1, HlgS2, Hlgrs⟩
  -- (#99 boot5) the corruption checks' five (`srvCorruptRaw`)
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK1, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK2, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK3, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK4, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK5, Hlgrs⟩
  -- (lease timing S5 stage B, 2026-12-07) `leasePrimaryLoop`'s (`srvLeaseLoopRes`)
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgL, -⟩
  ipersist CorruptCheckTimeS
  ipersist DowngradeCheckTimeS
  ipersist MaxWALFilesS
  ipersist InitialElectionTickAdvanceS
  ipersist peerRt
  ihave #HpeerRt : srvPeerRt s $$ []
  · iunfold srvPeerRt
    iexists _
    iframe peerRt
    iexact Hprt
  ihave HMon : srvMonitorCfg s cfg $$ [HlgMon HtokA HfcrM]
  · iunfold srvMonitorCfg; rw [Hfgi]; iframe DowngradeCheckTimeS CorruptCheckTimeS ServerFeatureGateS MaxWALFilesS
    -- (rdslot) `monitorDowngrade`'s `lgMu` slot, `adjustTicks`'s transport slot and switch
    iunfold srvMonitorRes
    iframe HlgMon
    isplitl [HtokA]
    · iapply srvTrReader_of s (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
        (transportTok γn t c) $$ [HtokA]
      isplitr; · iExactEq Htrf; rfl
      iframe Htrr HtokA
    isplitr
    · iexists _; iexact InitialElectionTickAdvanceS
    iunfold srvVersionMonitorRes
    iframe HpeerRt
    iexists _; iframe firstCommitInTerm HfcrM
  ipersist LoggerS
  ipersist MaxTxnOpsS
  ipersist WarningUnaryRequestDurationS
  ipersist MetricsS
  ipersist EnableDistributedTracingS
  ipersist TracerOptionsS
  ipersist MaxConcurrentStreamsS
  -- (J8a-3, 2026-11-01) the configuration read-only but for the two fields `start` writes
  -- (`SnapshotCount`, `SnapshotCatchUpEntries`): the rest persisted, and the whole struct back
  -- read-only from those two once `start` has persisted them (`srvSnapRO`'s rebuild)
  ipersist NameS
  ipersist DiscoveryCfgS
  ipersist ClientURLsS
  ipersist PeerURLsS
  ipersist DataDirS
  ipersist DedicatedWALDirS
  ipersist BackendBatchIntervalS
  ipersist BackendBatchLimitS
  ipersist BackendFreelistTypeS
  ipersist InitialPeerURLsMapS
  ipersist InitialClusterTokenS
  ipersist NewClusterS
  ipersist PeerTLSInfoS
  ipersist CORSS
  ipersist HostWhitelistS
  ipersist BootstrapTimeoutS
  ipersist AutoCompactionRetentionS
  ipersist AutoCompactionModeS
  ipersist CompactionBatchLimitS
  ipersist CompactionSleepIntervalS
  ipersist StrictReconfigCheckS
  ipersist AuthTokenS
  ipersist BcryptCostS
  ipersist TokenTTLS
  ipersist InitialCorruptCheckS
  ipersist CompactHashCheckTimeS
  ipersist PreVoteS
  ipersist SocketOptsS
  ipersist ForceNewClusterS
  ipersist LeaseCheckpointIntervalS
  ipersist EnableGRPCGatewayS
  ipersist WatchProgressNotifyIntervalS
  ipersist UnsafeNoFsyncS
  ipersist MemoryMlockS
  ipersist BootstrapDefragThresholdMegabytesS
  ipersist MaxLearnersS
  ipersist LocalAddressS
  ihave #HcfgRb : iprop(□ (∀ (sc scu : w64),
      srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc -∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu -∗
      srvCfgAddr s ↦□ ({ cfg with SnapshotCount' := sc, SnapshotCatchUpEntries' := scu } :
        go_etcd_io.etcd.server.v3.config.ServerConfig))) $$ []
  · iintro !> %sc %scu #Hsc #Hscu
    iapply typedPointsto_combine _ _ _ HCfgnn
    simp only [TypedPointsto.typedPointstoDef]
    rw [Hfgi]
    iframe #
  -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`srvSnapBoot`,
  -- `SnapRO.lean`): its persistent bundle, the snapshot-taken counter's authority (J8a-6: no stock
  -- of `lgMu`'s reader slots any more, the snapshots' `AddPeer`s borrowing from the transport's pool)
  ipersist DataDirS
  ipersist snapshotter
  ipersist beHooks
  ihave %Hstpe := isWalStorage_ptr _ _ _ $$ Hsws
  obtain ⟨stp, Hstp⟩ := Hstpe
  -- (restart, route (C)) at the ghost index `0 + |A|`, the image's counter `c ≤ i + 1`
  -- (ledger 2026-12-12 (a) change 1) the facts law's ticket bound to the server and raft's restart commit
  ihave HTki : |==> (tickets γA ρw).TkS s γrn.commit0 d.γB i0 J i $$ [HTki]
  · have bind := Hbind γA ρw s γrn.commit0 d.γB i0 J i
    simp only [RestartSeam.withTickets] at bind
    iapply bind; iframe DataDirS HTki
  imod HTki
  imod applyRegd_of_threadQ (Rw := TRow.triv) γA (1 : Qp).half.half
    ⟨kth, γA.m0.1, γA.m0.1, false⟩ (etcd_dist.Skel.crLink ρ.rd ρ.lw γ.boot.length γil)
    $$ Hcons Hthr with ⟨Hthr, #HregPin⟩
  icases srvDf_openMode bkR (config.backendPathOf cfg.DataDir') i0 d.gx (PkR d.γB) (PkhR d.γB)
      iprop(True) PrR Hk $$ [] with ⟨%mdDf, %hmdDf, #HbeDf⟩
  · isplitr; · iExactEq HBS; rfl
    isplitr; · iExactEq HSC; rfl
    isplitr; · iExactEq HdfKeys; rfl
    isplitr; · iExactEq Hbfile; rfl
    iExactEq HdfPool; rfl
  ihave #HbdDf : srvBeDf bkR (config.backendPathOf cfg.DataDir') true $$ []
  · simp only [srvBeDf, ↓reduceIte]
    iexists mdDf; iframe HbeDf
    ipureintro; rw [hmdDf]; rfl
  -- This restart builds the serving pools. Keep one quarter for /version and
  -- persist the other so snapshots can rule out a closed backend.
  icases (dghostVar_fractional (GF := GF) γlv false).fractional
      (1 : Qp).half.half (1 : Qp).half.half |>.1 $$ [HlvS] with ⟨HlvS, HlvSnap⟩
  · rw [Qp.half_add_half]; iexact HlvS
  imod dghostVar_persist γlv (1 : Qp).half.half false $$ HlvSnap with #HliveSnap
  imod backend.SnapshotPipe.reserve γ Eguard bkR (srvOpenQ M) Hbnd
    $$ [$HγbD $Hopen $HliveSnap $HroR Hsnapshot] with ⟨%qd, %hqd, HγbD, Hopen, #HreadySnap⟩
  · iintro %hok
    iapply Hsnapshot $$ %hok HregSnapshot
  iapply wp_notCrashed_acc _ _ rfl
  imodintro
  iintro Hnc
  imod hSpend γA ρw s γrn.commit0 d.γB i0 J i A HiA $$ [$HTki $HAr $Hsp] Hnc
    with ⟨Hnc, HTki, Hspw⟩
  imod hSeedPin γA ρw p s γrn.commit0 bkR i0 J i γbe γlv qd hqd
      $$ [$HpinTicket $HregPin $HTki $Hdf $HγbD $HbdDf $Hpath] Hnc with
      ⟨Hnc, %key, HTki, #HreadyDf, HslotDf⟩
  imodintro; iframe Hnc
  iapply fupd_wp
  let ThR := etcd_dist.Skel.heldClaimRow (etcd_dist.Skel.rtMeta γ.cl tag) ρ.lw IrR QR
  -- The hook and the stop channels expose the same frozen lock.
  ihave #HheldR : srvHeldConv γA (PkR d.γB) (PkhR d.γB) $$ []
  · ihave #HcvR := etcd_dist.Skel.freezeHeld false γ.cl tag γA ρ.rd ρ.lw γ.boot.length γil IrR QR d.γB d.P $$ Hcons
    iunfold srvHeldConv; iintro !>; iExactEq HcvR; rfl
  ihave HsnapB : srvSnapOwnL (some ((KL.withTickets (pinned γA ρw p key)).liveAt s γrn.commit0 (slot key))) s cil
      (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF)
      ρ.rd γA (W64 0 + W64 A.length) TMr ThR $$ [Hopen HslotDf HTki]
  · simp only [srvSnapOwnL, RestartSeam.liveAt, RestartSeam.modeAt, RestartSeam.withTickets]
    isplitr [Hopen HslotDf HTki]
    · icases Hbh with ⟨%lgh, #Hbh'⟩
      ihave #Hfix' := Hfix
      iunfold rnFixed at Hfix'
      iNamed Hfix'
      iunfold srvSnapROL
      imodintro
      iexists cfg, bs.ss', bk.beHooks', lgh, stp, γd, bc.nodeID', alst, astl, lp, bc.cl', ps, dir, ({ d with cm := true } : mvcc.KBReal)
      simp only
      ihave #HszS := keySized_withCm d true $$ Hsz
      rw [← Hstp, ← Hastl, Hfgi]
      -- (premise-fixes-6) the cluster's logger (`bootOk`'s `Hclg`), framed first: `Hzlg` would
      -- instantiate its existential
      iframe Hclg
      iframe LoggerS Hzlg DataDirS ServerFeatureGateS Hfg Hvoff QuotaBackendBytesS WarningApplyDurationS
      iframe snapshotter Hss beHooks Hbh' storageC memberID alarmStore authStore lessor cluster
      iframe HalS HalA HisAuth HauR HauSK Hlbe Hlcfg Hlmt Hrc Hisc HszS
      isplitr
      · ipureintro
        refine ⟨trivial, Hdisk.1, Hmmap, ?_, Hdirps.1, Hdisk.2, HbP,
          Hci0, HhP, HPwf, HPlim, HlP, ⟨HalB, HauB, HauUB, HauRB⟩, ⟨HmB, HmrB, HcB⟩, by rw [HρRaft]; exact ⟨true, rfl, fun h => (hprLive h).elim⟩, by omega, Hddl,
          Hbco.2.2.2.2.2.2.1⟩
        rw [HρRaft, Hid]; exact Hsloc
      isplitr
      · iExactEq Hsdir
        rw [Hγn.1, HρRaft]; rfl
      isplitr
      · iexists _; iexact Hvcn
      isplitr
      · iexact HlinvM
      isplitr
      · -- (the lease-expiry plan's X2) the lessor's mode at the lease mode `m`
        isplitr
        · first | itrivial | (ipureintro; rfl)
        · rw [Hγl, show (decide (ρ.rd.kv.lm = .mono)) = decide (m = .mono) by
            rw [lease.bootCfg_lm Hlbc]]
          iframe Hlmode Hlgd
      isplitr
      · iframe kv HisKV
      -- (J8a-3) the configuration's rebuild
      iframe HcfgRb
      isplitr
      · iintro !> _
        iunfold srvRevokeReg
        iright
        isplitr; · iExactEq HprReg; rfl
        isplitr; · iExactEq HBs; rfl
        ipureintro; exact HbP
      -- (wal-link L3) the storage over the snapshotter, the WAL contract's (`NodeStart`'s)
      iexists γrn.wal.h
      rw [← Hrnss]
      iexact Hsws
    -- (D22 J1b) the backend's stop channels and the constructors' half of its open token, the
    -- alarm store's field; (2026-11-01) the KV's closer, the backend file's directory entry
    -- (P-NSR) the lent rows: the stop channels at the inode `i0`, code's share of the path, the install's ticket
    isplitr
    · ipureintro; intro _
      rw [(hrow γA ρw p key).1]
      exact ⟨by rw [HρRaft], rfl⟩
    simp only [srvSnapResL]
    iexists i0, J, ({ d with cm := true } : mvcc.KBReal), alst, cfg.DataDir'
    ihave #HSCE : srvStopChansM (some i0) γ.cl γA ({ d with cm := true } : mvcc.KBReal) TMr ThR $$ []
    · iunfold srvStopChansM
      iexists (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls), Hk
      isplitr
      · iExactEq HBS; rfl
      isplitr
      · iExactEq HfzC; rfl
      isplitr
      · iExactEq HSC; rfl
      iExactEq HheldR; rfl
    ihave HTki : (pinned γA ρw p key).TkS s γrn.commit0 d.γB i0 J (W64 0 + W64 A.length) $$ [HTki]
    · rw [show (W64 0 + W64 A.length : w64) = i by have := HiA; word]; iExactEq HTki; rfl
    iframe alarmStore DataDirS HTki
    isplitr
    · ipureintro; rfl
    isplitr
    · rw [HρRaft]; iexact HSCE
    isplitl [Hopen]
    · rw [HρRaft]; iExactEq Hopen; rfl
    -- (R2b-3d) the backend's file at the backend path (`bootOk`'s)
    isplitl [HslotDf]; · iExactEq HslotDf; rfl
    isplitr; · simp only [SrvLent.offAt]; itrivial
    iexact Hbfile
  -- (S7b) the request path's `bemu` reader slots, at some current backend's ghost variable
  ihave Hbmr2 : srvBemuReader (GF := GF) s $$ [Hbmr2]
  · iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact Hbmr2
  ihave Hserve : srvServeBuilt s
      (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF)
      cfg $$ [Hbmr2 HlgS1 HlgS2]
  · unfold srvServeBuilt srvServeFacts srvServeCfg
    isplitr
    · isplitr
      · iexists ws
        iframe kv HisKV
        ipureintro; rfl
      · iframe MaxConcurrentStreamsS TracerOptionsS EnableDistributedTracingS MetricsS WarningUnaryRequestDurationS MaxTxnOpsS LoggerS QuotaBackendBytesS WatchProgressNotifyIntervalS EnableGRPCGatewayS
        try (ipureintro; exact Hmto)
    iframe Hbmr2 HlgS1 HlgS2
  -- (per-type stage B2, r5 §3.2) the gRPC run pool's raw stock: `srvRevokePoolN` store tokens, each
  -- with a `bemu` slot (at `srvBemuReader` first, then paired at those forms: no bare `iframe` over
  -- these lists)
  ihave HbmP := replicate_mono _ (srvBemuReader (GF := GF) s) srvRevokePoolN
    (by iintro H; iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact H) $$ HbmP
  ihave HrdP := mvccReaders_rep hRS γm srvRevokePoolN $$ HrdP
  ihave HstkP := replicate_pair (mvcc.api.mvccReaders γm 1) (srvBemuReader (GF := GF) s)
    srvRevokePoolN $$ [HrdP HbmP]
  · isplitl [HrdP]
    · iexact HrdP
    · iexact HbmP
  ihave HbmV := replicate_mono _ (srvBemuReaderAt (GF := GF) s γbe γlv) srvRevokePoolN
    (by iintro H; iunfold srvBemuReaderAt; iexact H) $$ HbmV
  ihave HstkV := replicate_pair iprop(mvcc.api.mvccReaders γm 1 ∗ srvBemuReader (GF := GF) s)
    (srvBemuReaderAt s γbe γlv) srvRevokePoolN $$ [HstkP HbmV]
  · isplitl [HstkP]
    · iexact HstkP
    · iexact HbmV
  -- (D19i part 2) the storage version monitor's read token, with an open share
  -- (D19i part 2) the storage version monitor's backend access
  -- (#99 boot5) what the corruption checks take: the checker, its hasher's storage, five `lgMu` slots,
  -- a `bemu` slot, the compaction check's period
  ihave HCR : srvCorruptRaw s
      (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) dir
      $$ [HlgK1 HlgK2 HlgK3 HlgK4 HlgK5 HbmK Hccr]
  · iunfold srvCorruptRaw
    isplitl [HlgK1 HlgK2 HlgK3 HlgK4 HlgK5 HbmK Hccr]
    · iexists cc, hst
      iframe Hccr Hans Hhs HlgK1 HlgK2 HlgK3 HlgK4 HlgK5
      isplitr
      · iexact corruptionChecker
      isplitr
      · imodintro; iapply Hcc; iexact Hzlg
      isplitl [HbmK]
      · unfold srvBemuReaderAt; iexact HbmK
      iexists _; iexact CompactHashCheckTimeS
    -- (#99 boot5) the server's persistent facts: cluster (directory, id), logger, member id, ticks
    isplitr
    · iexists _, _
      isplitr; · iexact cluster
      isplitr; · iexact Hrcd
      iexact Hcid
    isplitr
    · iexists _; isplitr; · iexact lg
      iexact Hzlg
    isplitr; · iexists _; iexact memberID
    isplitr; · iexists _; iexact ElectionTicksS
    iexists _; iexact TickMsS
  icases replicate_take1 _ _ hM1 $$ Hcvnr with ⟨HcvSV, -⟩
  ihave HSV : srvSVRes s
      (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF)
      $$ [HbmSV HlgSV HcvSV]
  · unfold srvSVRes srvBemuReaderAt
    iframe HbmSV HlgSV
    isplitl [HcvSV]
    · iexists _; iframe HcvSV; iexact clusterVersionChanged
    iexists _; iexact NHst
  -- (D21 M5) the server is member `id` of the network: `RaftHandler`'s premise
  ihave #Hnm : srvNetMember γn s id ⟨t, c⟩ $$ []
  · iunfold srvNetMember
    isplitr
    · iexists γd; iexact Hprocok
    simp only
    iframe Htrf
    isplitr
    · ipureintro; exact Hcl
    iframe Hst
    ipureintro
    intro f hf hne
    rw [HcLm]
    refine ⟨?_, hne⟩
    rw [netRh_member, Hγn.2] at hf
    exact (Hdirps.1 f).1 hf
  ihave HtokP : srvTrTok γn ⟨t, c⟩ $$ [HtokP]
  · iunfold srvTrTok; iframe
  -- (2026-10-23) `readych`, as a broadcast channel not yet closed: `publishV3`'s to close
  ipersist readych
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γrdc rdc $$ Hrdc Hrdo with Hrdb
  ihave HrcCh : srvReadyCh s $$ [Hrdb]
  · unfold srvReadyCh
    iexists rdc, γrdc
    iframe readych
    iframe Hrdb
  -- (E3n) the construction's resource at the server's frozen hook, and (C1's A1) the token rights'
  -- empty authority
  ihave HABfi := authApplyResB_noAdmin M astl (kvAuth ρ.rd.kv A) d
      (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) RD hook False (fun h => h) _ _ _ $$ [HAres HRD]
  · isplitl [HAres]
    · iExactEq HAres
      rfl
    -- (P6.2) the auth store's first reader ticket, the apply thread's (`Recover`'s at an install)
    isplitl [HRD]
    · iapply authRdM_of $$ HRD
    -- I-A, I-L. Authenticate reads through the actual restart backend at srvPr.
    iexact HB
  icases HABfi with ⟨HAresB, HFI⟩
  imod guardedTok_install ρ.rd.raft Eactive γa
      (ciEff γA (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState).k) (HM0.2.1 trivial)
    $$ [HFI] with ⟨HTR, #HtokReg, #HrootSource⟩
  · iExactEq HFI; rfl
  ihave #Hroot := srvRootAuth_pack s γa M tp ast (HM0.2.1 trivial)
    $$ [$authStore $HtpExact $HstExact $HrootSource]
  -- (the auth plan's E2k) the auth store's resources for the apply thread
  ihave HAR : srvAuthApplyResB s
      (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) (kvAuth ρ.rd.kv A) $$ [HAresB]
  · unfold srvAuthApplyResB
    iexists astl, ({ d with cm := true } : mvcc.KBReal), batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    rw [← Hastl]
    iframe authStore
    isplitl [HAresB]
    · rw [authApplyResB_kb_congr _ _ _ d ({ d with cm := true } : mvcc.KBReal)
        _ _ _ rfl rfl rfl False]
      iexact HAresB
    -- (E3l) the equation of the backend names: the write right lends the store's half on `d.be`
    isplitr
    · iapply rwLens_false
    -- (E3n) and so does the rest resource, at the same rest value
    iapply roLends_authBeOnAt true (U := membership.memUrls (memBoot γ.boot))
  -- (authkv's Main) with auth on, the store's cost field; (C1's A4) and its `Authenticate` side
  -- (R2b-3d stage 5b, 2026-11-05) with auth off, the store's `Close` (`srvCleanupOwn`, for the stop)
  -- (K7) the lease service's server facts: the peers' round tripper, the lessor's reader side
  ihave #HlessRd : srvLessorRd s (mvcc.api.mvccLeases γm) $$ []
  · iunfold srvLessorRd
    iexists lp
    iframe lessor
    rw [Hγl]; iexact Hlinv
  ihave #HlPool' : lease.lessorRdPool (GF := GF) (mvcc.api.mvccLeases γm) $$ []
  · rw [Hγl]; iexact HlPool
  -- (2026-11-04, the lease-expiry plan's Part C) the lease subsystem's slot
  -- (restart) at the snapshot `NewLessor` recovered of the image's `lease` bucket
  ihave HLsrv : lease.srvInvAt s (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) m
      (lease.recMap (recs.zip ls), ∅, lease.recTTLs minTTLsecs recs) $$ [HpeerRt HlessRd HlPool' HlAt0]
  · iapply lease.srvInvAt_intro
    iframe HpeerRt HlessRd HlPool'
    simp only
    rw [Hγl]
    iframe Hlmode HlAt0
  -- (2026-11-04, R2b-3d) what the stop needs of the construction (the stop's slot, `srvStop.keep`): the raft loop's
  -- stop claim, the registry's authority, the lessor's stop right, the WAL's directory
  -- (2026-11-05, R2b-3d gap 4) the apply thread's reader of the store (`apply.kvOwn`'s, below), and
  -- the rest of the store's readers kept for the stop (until then dropped)
  -- the compactor's reader token, kept for the stop at any retention (M6b-1, 2026-12-10: a compactor
  -- holds the store's `Rev` right instead, `mvccRevTok`; until then kept only when there was no compactor)
  ihave HrdKeep : mvcc.api.mvccReaders γm (srvKeepRdN + 1) $$ [HrdKeep HrdC]
  · iapply (hRS γm _ _).2; iframe HrdKeep HrdC
  -- (no-mode N3 m5a) the store's cost field and its `Authenticate` side, as a first start's
  ihave #HBF : iprop(□ srvAuthStoreOn s M RD) $$ []
  · iintro !>
    ihave ⟨⟨%c, #Hc⟩, #Hau⟩ := Hbc $$ %(by rw [HM0.1])
    iunfold srvAuthStoreOn
    iexists astl, c
    rw [← Hastl]
    iframe authStore Hc Hau
  ihave HStopK : srvStop.keepL (GF := GF) s cfg
      (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF)
      γrn γk KL.RD $$ [Hrsc Hrauth Hmsmeta Hlstop HrdKeep Hwarea HRD]
  · iunfold srvStop.keepL
    iframe Hrsc
    isplitr
    · iunfold srvTrKeyOf; iexists _; iframe Hkx; ipureintro; exact ⟨rfl, by simp only [Hcd]; exact HslN⟩
    isplitl [Hlstop]
    · iexists lp
      iframe lessor Hlstop
    isplitr
    · -- (m5a, the stop design (c)) the closer's store invariant at `.on γa`
      iunfold srvCleanupOn
      iintro !> %γa' %hγ
      have hγe : γa = γa' := by
        have h := (HM0.2.1 trivial).symm.trans hγ
        cases h; rfl
      subst hγe
      iexists astl, Rau
      rw [← Hastl]
      iframe authStore HauInv
    ihave #HfixS := Hfix
    iunfold rnFixed at HfixS
    iNamed HfixS
    isplitl [HrdKeep]
    · iexact HrdKeep
    -- (the `cmp` removal's Stage A) the configuration's retention, for the stop's scope
    isplitr
    · iexact AutoCompactionRetentionS
    isplitr
    · iexists cpv
      iframe compactor
    isplitl [Hrauth Hmsmeta]
    · rw [show γrn.node.reg = MemStorReg.memStorRegName (GF := GF) by rw [Hrn1]; rfl]
      iexists _
      iframe Hrauth
      -- (AR-10 graceful, 2026-12-03) the image's cells and the restarted storage's, out of its
      -- `memStorMeta` (until then dropped here), absent from the image's registry (`bootOkR`'s `HMn`)
      icases memStorMeta_cell _ _ _ $$ Hmsmeta with ⟨%n, Hcell⟩
      iapply memStorCells_insert _ _ _ n (by simp) $$ [Hcell]
      iframe Hcell
      iapply memStorCells_empty
    iframe DataDirS DedicatedWALDirS
    isplitr [Hwarea HRD]
    · iexists rvr.raftNodeConfig'.storage'
      iframe storageC
      ipureintro
      rw [Hrnν]; exact HwDir
    -- (AR-10 graceful rows, 2026-12-03) the WAL area's share at the reopened WAL (`wal.restartOk_startRK`'s,
    -- option A)
    isplitl [Hwarea]
    · rw [Hrnν]; iexact Hwarea
    -- (AR-10 graceful rows, 2026-12-03) the data and member directories (`bootOkR`'s `HrDirs`)
    -- (P-NSR) the stop image's directory row, the lend law's
    iexact HRD
  -- (revoke-open, 2026-11-06) the revocation's inner pool: `srvRevokePoolN` of `leadTimeMu`'s rest
  -- and of the auth store's stock of tickets (`authRdN`'s `2 ^ 28`), paired, at level 1
  icases replicate_takeN _ srvRevokePoolN _ (by
      unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide)
    $$ HltRest with ⟨HltI, HltRest⟩
  icases replicate_takeN _ srvRevokePoolN _ (by unfold srvRevokePoolN backend.rdPoolN; omega)
    $$ HRDstock with ⟨HRDI, HRDrest⟩
  -- (rdslot, 2026-11-22) and of the transport's reader tokens, as the server's transport slots
  -- (`srvTrReader`, which `srvLeadTimeReader` now holds with `leadTimeMu`'s)
  ihave HtrRs := (BigSepL.bigSepL_impl (Ψ := fun _ _ => srvTrReader (GF := GF) s)) $$ HtokRest
  ihave HtrRs := HtrRs $$ []
  · imodintro
    iintro %_ %_ %_ Htk
    iapply srvTrReader_of s (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
      (transportTok γn t c) $$ [Htk]
    isplitr; · iExactEq Htrf; rfl
    iframe Htrr Htk
  icases replicate_takeN _ srvRevokePoolN _ (by unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega)
    $$ HtrRs with ⟨HtrI, HtrRest⟩
  -- (2026-11-06) the lists are paired at their elements' own forms (`leadTimeMu`'s slot, not
  -- `srvLeadTimeReader`): no tactic rewrites the goal, no bare `iframe` compares the lists (a
  -- mismatched `[∗list]` unfolds the `List.replicate`; this step reached 80 GB before)
  ihave HIt := replicate_sep (sync.ownRWMutex (srvLeadTimeMuAddr s) (leadTimeP s)) (srvTrReader s)
    srvRevokePoolN $$ [HltI HtrI]
  · isplitl [HltI]
    · iexact HltI
    · iexact HtrI
  ihave HIp := replicate_sep iprop(sync.ownRWMutex (srvLeadTimeMuAddr s) (leadTimeP s) ∗ srvTrReader s) RD
    srvRevokePoolN $$ [HIt HRDI]
  · isplitl [HIt]
    · iexact HIt
    · iexact HRDI
  imod srvRevokeInnerPools_alloc s RD _ (by unfold srvRevokePoolN backend.rdPoolN; omega) $$ HIp with #HIp
  -- (revoke-open, 2026-11-06) the revocation's built part: the inner pool from `leadTimeMu`'s rest
  -- and the auth store's stock of tickets (`authRdN`'s `2 ^ 28`), `raftPool`, the store's pointer
  -- (prove-ps2-srvgoroutines, 2026-11-24) `publishV3`'s resources: the channel, the attributes, and one
  -- more of `leadTimeMu`'s, the transport's and the auth store's slots past the revocation's pool
  icases replicate_take1 _ _ (by unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega)
    $$ HltRest with ⟨HltP, HltRest⟩
  icases replicate_take1 _ _ (by unfold srvRevokePoolN backend.rdPoolN; omega) $$ HRDrest with ⟨HRDP, HRDrest⟩
  icases replicate_take1 _ _ (by unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega)
    $$ HtrRest with ⟨HtrP, HtrRest⟩
  -- (lease timing S5 stage B, 2026-12-07) one more of each for `leasePrimaryLoop` (`srvLeaseLoopRes`)
  icases replicate_take1 _ _ (by first | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega) | (unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega) | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; rw [sync.rwmutex.actualMaxReaders_unseal] at *; omega)) $$ HltRest with ⟨HltL, -⟩
  icases replicate_take1 _ _ (by first | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega) | (unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega) | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; rw [sync.rwmutex.actualMaxReaders_unseal] at *; omega)) $$ HRDrest with ⟨HRDL, -⟩
  icases replicate_take1 _ _ (by first | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega) | (unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega) | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; rw [sync.rwmutex.actualMaxReaders_unseal] at *; omega)) $$ HtrRest with ⟨HtrL, -⟩
  ihave Hrc : srvReadyCloser s (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) $$ [HrcCh HltP HtrP HRDP HltL HtrL HRDL HlgL]
  · unfold srvReadyCloser srvLeaseLoopRes srvLeadTimeReader
    iframe HrcCh HltP HtrP HRDP HltL HtrL HRDL HlgL
    iunfold srvAttrsRO
    iexists _, _, _
    iframe NameA ClientURLsA Hcus
    ipureintro; exact ⟨HnmF, HfC.strings Hcuss.1 Hcuss.2⟩
  ihave #Hrvkb : srvRevokeBuilt s (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) $$ []
  · iapply srvRevokeBuilt_intro s _ astl
    isplitr
    · iapply srvRevokeInnerPool_intro s _
      iexact HIp
    iframe HrPool
    rw [← Hastl]
    iframe authStore
    ipureintro; unfold backend.rdPoolN; omega
  -- (per-type stage B2, r5 §4.2) the raw serving stocks (`srvServeStock`): the revocation's built
  -- part, the run pool's store tokens with `bemu` slots (`HstkP`)
  ihave HsvStk : srvServePooled s (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) $$ [HstkV HlvS]
  · iunfold srvServePooled
    iunfold srvServeStock
    isplitr
    · iexact Hrvkb
    isplitl [HstkV]
    · iexact HstkV
    iexact HlvS
  -- (auth-schema-fix S1 option A) `srv` read-only from here on (it holds `s`): the readiness's
  ipersist srv
  imodintro
  wp_auto
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iframe Htok
  iexists gBoot, tag, γA, cil, TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)),
    (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF),
    γrn, (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be : GoInterface), γk,
    (⟨t, c⟩ : SrvTr GF), σ.base.term', A, D, i0, hw, min (uint.nat i) γ.boot.length, γil, ρw, p, key
  isplitr
  · icases HM with %HM; ipureintro
    exact ⟨hγs, HM.2.1 trivial, Hγl, Hrnν, by rw [Hrn5, Hrid], by rw [Hm0.2.1],
      HγB.2.2.2.2, by rw [Hm0.2.1]; exact HiA, Hrna0⟩
  iframe HilInst HQo HQs
  isplitr
  · iexact Hseal
  isplitr
  · iexists S.commit
    isplitr
    · rw [Hrn1, Hrnt0, Hsw.1.2.2.2.1]; iexact HcatS
    · ipureintro; rw [Hrna0]; have := Hsw.1.2.2.2.2.2.2.1; have := uint_nat_eq S.commit; omega
  isplitl [HsvStk]
  · iexact HsvStk
  iframe Hserve HSV HMon HCR Hrc Hnm HtokP HServe
  iframe HmemberTag ClientCertAuthEnabledS HStopK HBF HtokReg Hroot
  isplitr
  · unfold srvWatchBuilt
    iexists ws
    iframe kv HisKV
    ipureintro; rfl
  isplitr
  · iunfold etcd_dist.server.srvLiveDf
    isplitr; · iExactEq HreadyDf; rfl
    iexists γp; iapply HWBp; ipureintro; rfl
  isplitr
  · iExactEq HreadySnap; rfl
  -- (D22 S-g, S-j2) the KV's closer and the backend file's directory entry: in the built part
  -- since D22 J1b (`srvSnapBoot`)
  -- (2026-11-02, branch `snap-window`) the server's backend with its hooks (`srvBeHooked`):
  -- `bootOk`'s hooks and `hooksAt`, the backend at the protocol's batch-lock resource
  ihave #HhksR := etcd_dist.Skel.savedHook_to_crHookWithNames (1 : Qp).half.half γA cil γ.cl tag
    ρ.lw (fun _ => IrR) (fun _ => QR) d.γB d.P #hook $$ Hhks
  ihave #HbeHk : srvBeHooked s γA cil γ.cl (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) (PrW := etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) (TMs := TMr) (TMh := ThR) $$ []
  · icases Hbh with ⟨%lgh0, #Hbh0⟩
    iunfold srvBeHooked
    iexists ({ d with cm := true } : mvcc.KBReal), bk.beHooks', lgh0, d.gx
    iframe Hbh0 HhkAt beHooks
    isplitr
    · ipureintro; exact ⟨rfl, Hci0, HhP, rfl, HγB.1, HγB.2.1, rfl, rfl, HγB.2.2.1, HγB.2.2.2.1, rfl⟩
    isplitl
    · iunfold srvHookLock
      iexists Hk
      isplitr; · iExactEq HBS; rfl
      isplitr; · iExactEq HfzC; rfl
      iExactEq HheldR; rfl
    · iintro !> %D -
      inext
      itrivial
  -- (auth-schema-fix S1 option A) the right to fire the readiness, at the mode's auth names
  ihave Htpp' : srvTpPend s M $$ [Htpp]
  · icases HM with %HM0
    iunfold srvTpPend; iexists γy, srv_ptr; iframe Htpp Htpinv srv
    ipureintro; exact HM0.2.2.1
  -- (restart) the post: `srvBuiltR` (= `srvBuiltRC .off`), `wp_proofG`'s assembly of `srvBuiltG`
  -- retargeted at `srvBuiltRC`'s rows (handoff, "B2 proof in progress"), and the lessor's records
  isplitr [HLsrv]
  rotate_left
  · iexists recs, ls, minTTLsecs
    iframe HLsrv
    ipureintro
    rw [rbData_real_lookup d D _ (by decide)] at hrecs
    exact ⟨hrecs, Hls⟩
  have hργ : ρ.rd.raft.raft = γ := by rw [HρRaft]
  have hpre : ρ.rd.raft.pre = [] := by simp [HρRaft]
  have hidr : γrn.id = id := by rw [Hrn5, Hrid]
  unfold srvBuiltRCL
  ihave Hwth : srvWalAt (some ((KL.withTickets (pinned γA ρw p key)).liveAt s γrn.commit0 (slot key))) γrn s (1 : Qp).half ρ.rd $$ [Hwth]
  · simp only [srvWalAt]
    isplitl [Hwth]
    · iExactEq Hwth; rfl
    iintro !> _
    simp only [srvLeaseWal, show ((KL.withTickets (pinned γA ρw p key)).liveAt s γrn.commit0 (slot key)).leaseWal = true from (hrow γA ρw p key).2, ↓reduceIte]
    isplitr
    · rw [hidr, ← Hid]; iexact memberID
    isplitr
    · ipureintro; rw [hidr]; exact Hidnz
    iintro !> %q ⟨Hw, -, -⟩ Hnc
    imodintro; iframe Hnc Hw; iExactEq Hfloor; rfl
  simp only [AuthC.isOn]
  ihave #HsCIρ : isServerCI (GF := GF) s γA cil ρ.rd.raft.raft.cl TRow.triv LkW (ciSavedAt gBoot γ.cl) $$ []
  · rw [HρRaft]; iexact HsCI
  iframe Htpp' HsCIρ Hrdone Hcci Hwci Hai Hti Hcmi Hrn Hrvkb Hwth Hwtl
  isplitr
  · -- `#Hlp` (d6 round (B) B2, part 1): published above (`srvLink_publish_at`)
    iunfold srvLatePub
    iexists nmP
    iframe HpubP
    ipureintro; rw [HρRaft]; exact HnmP
  isplitr
  · -- `#Hfb`
    iexists ⟨cfg.Logger', GoInterface.nil, lease.lessorIface lp, #hook, fcn, alst, bc.cl',
      cfg.QuotaBackendBytes', «$v2_ptr», bc.nodeID', cfg.ElectionTicks', cfg.TickMs'⟩
    unfold srvFieldsBuilt
    try simp only [SrvLent.tmhOpt]
    rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]
    iframe #
    -- (#92) the per-write gate is off (`adminGate := False`); the lent read stays on, its handler not trivial
    ihave %hne := etcd_dist.Skel.srvPrI_ne_trivial (GF := GF) ρ.rd γ.boot.length γA.ph.ls d
    ipureintro; exact ⟨⟨True.intro, True.intro, Hhknn⟩, rfl, rfl, ⟨rfl, rfl, rfl, ⟨⟨fun he => (hne he).elim, fun h => show row = none from if_neg h⟩, False.elim⟩⟩, d.γB, _, ⟨true, rfl, fun he => (hne he).elim⟩, rfl,
      ({ d with cm := true } : mvcc.KBReal), alst, astl, lp, rfl, rfl, rfl, HmB, rfl⟩
  isplitr
  · -- `#Hreqb`
    iexists ⟨gen, GoInterface.nil, cfg.MaxRequestBytes', cfg.ServerFeatureGate',
      cfg.ClientCertAuthEnabled', cfg.ElectionTicks', cfg.TickMs', ast, null, bc.nodeID', bc.cl',
      interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t, cid⟩
    -- (rdslot) the transport's contract at some reader's resource (its lock's tokens)
    ihave #HtrrE : iprop(∃ Rd : IProp GF, rafthttp.isTransporter
        (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t) Rd) $$ []
    · iexists _; iexact Htrr
    -- (lease 7(b) Phase B, as `NewServerR`; ledger `f2734fea3d`) the members' peer URLs the server's raft network's:
    -- `bootOkRK`'s `#Hrcd`, the pre's `#Hpao`, `%Hγn` and the directory's `netDirOk`
    ihave #Hpup : srvPeerUrlsOk (GF := GF) ρ.rd.raft.raft bc.cl' $$ []
    · iapply (srvPeerUrlsOk_intro ρ.rd.raft.raft bc.cl' γn dir Hγn.2 Hdirok
        (by rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; exact Hγn.1))
      iframe Hrcd Hpao
    unfold srvReqBuiltM srvAtomicU64 srvPeersOk
    iunfold srvLeadInv at Hlead
    dsimp only
    rw [Hfgi]
    iframe ClientCertAuthEnabledS MaxRequestBytesS reqIDGen Htrf Hlead Hmint HtrrE memberID cluster authStore HisReq ServerFeatureGateS TickMsS ElectionTicksS Hcid Hrc Hpup Hkvinv Hfg
    isplitr
    · have hff : srvFloorFact (GF := GF)
          ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) =
          srvFloorFact E₀ := by
        rfl
      rw [hff]; iexact Hgen
    isplitr
    · iunfold srvRaftNode
      iexists rnNodeIface γrn
      iframe Hnodef Hprop
    ipureintro; exact ⟨HCfgnn, Hmrb⟩
  isplitr
  · -- `#Hrdb`: with the KV's rows (`srvReadBuilt`, not `NK`), the store's log at the image's
    iexists { (⟨null, GoInterface.nil, lease.lessorIface lp, ast, cfg.Logger',
      cfg.WarningApplyDuration', GoInterface.nil, null, fcn, null⟩ : ReadFields) with
      kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws }
    unfold srvReadBuilt
    dsimp only
    iframe kv HisKV firstCommitInTerm Hast Hapl Hti WarningApplyDurationS lessor authStore lg
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hzlg
    iexists kvModel ρ.rd.kv A
    iframe Hlb0
    ipureintro; exact ⟨by have := h0A.length_le; simpa using this, hkA.1⟩
  isplitr
  · -- `#Hrunb`
    iexists ⟨errc, null, null, func.nil, cpv, sstats, null⟩
    unfold srvRunBuilt
    iframe compactor errorc Hltg stats HssI Herrb Hcpok
  isplitl [Hcpt HltC HtokC HlgC HRDC]
  · -- `Hcrun` (M2, S4): the compactor off, nothing to run; on, its run token and the run's
    -- precondition from the views `start` builds (`compactorRun`)
    iexists cpv
    iframe compactor
    iunfold compactorRun
    icases Hcpt with (%Hn | ⟨%Hcm2, %Hcrm, %T, %γf, #Hcpo, HT⟩)
    · ileft; ipureintro; exact Hn
    iright
    -- (K1) the mode's permit carried from where the compactor is built (the `cmp` removal's
    -- Stage B, 2026-12-06: in either auth mode; until then auth off in compaction mode)
    iexists T, _
    iframe Hcpo HT
    iintro %ρ' ⟨#Hpk', #Hreq', #Hrd', #Hcred'⟩
    unfold v3compactor.runPre
    simp only
    imodintro
    isplitr
    · ihave #Hrg := revGetterOk_server Hp Hr hsh s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) ρ'.rd _ $$ [$Hmvpkg $kv $Hrd']
      iExactEq Hrg; rfl
    isplitr
    · ihave #Hcb := compactableOk_server_mode hCmpS Hp Hr s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) ρ' cfg.AutoCompactionMode'
          (sint.Z cfg.AutoCompactionRetention') γf Hcrm
        $$ [$Hpk' $Hreq' $Hrd' $Hcred']
      iExactEq Hcb; rfl
    isplitl [HltC HtokC HlgC HRDC]
    · unfold srvCompactR srvLeadTimeReader
      iframe HltC HlgC HRDC HrevT
      -- (rdslot) the compactor's transport slot
      iapply srvTrReader_of s (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
        (transportTok γn t c) $$ [HtokC]
      isplitr; · iExactEq Htrf; rfl
      iframe Htrr HtokC
    imodintro
    -- (M6b-1 step 4) the store's log at the image's (`writer_facts`'s floor), at least `[[], []]` (`h0A`)
    iunfold srvRevLb
    iexists kvModel ρ.rd.kv A
    iframe Hlb0
    isplitr
    · imodintro; iexact Hnx0
    ipureintro; have := h0A.length_le; simp only [List.length_cons, List.length_nil] at this ⊢; omega
  isplitr
  · -- `#Hsab`
    unfold srvApplyAllBuilt
    iexists _
    iframe NHmsc Hinfl
    isplitr
    · iexists γrn
      iframe NHmsci HNodeC HstepI
      isplitr
      · ipureintro; simp [Hrn1, HρRaft]
      rw [hidr, ← Hid]; iexact memberID
    isplitr
    · iexists (transportIface t), γn, id, srvTrKey γn γk, iprop(False)
      iframe Htrf Htrall
      ipureintro; rw [Hγn.1, ← hργ]
    ipureintro; exact ⟨Hc0, Hlog0⟩
  isplitr
  · -- `#Hkvi` (`srvKVInvsU`'s, as the component's; m5a: at `.on γa`, as `NewServer`'s on arm)
    iapply (srvKVInvsM_C (GF := GF) (.on γa) s _ ρ.rd).1
    simp only [srvKVInvsU, srvKVInvs, kvInv, kvCertInv]
    iframe Hjournal
    isplit
    · iframe Hkci Hsrl Hkvinv Htie
      isplitr
      · iexact HkvSG
      isplitr
      · ipureintro
        refine ⟨⟨fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
          fun _ => inferInstance⟩, ?_⟩ <;> first | exact True.intro | rfl
      isplitr
      · ipureintro; first | exact True.intro | rfl
      isplitr
      · ipureintro
        refine ⟨by first | trivial | rfl, by simp [HρRaft], by first | trivial | rfl⟩
      -- (D11 (β′), ledger amendment 2) the admin gate's tie (I-L)
      isplitr
      rotate_left
      · ipureintro; first | rfl | simp [HρRaft]
      iunfold srvApi.winTieRes
      iexists γwt
      isplitr
      · ipureintro; rfl
      simp only
      rw [Hγl]
      isplitr
      · iexact HwTie
      iexact Hlrdinv
    · iapply srvUberOn_of_kit hKit
      iPkgInit
  isplitr
  · ipureintro
    refine ⟨?_, rfl, ?_⟩
    rotate_left
    · simp [Hrn6]
    unfold srvErM
    simp only
    exact (srvCM_agree ρ _ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) hγs).symm
  isplitl [Hrunh]
  · iunfold named; iExactEq Hrunh; rfl
  isplitr
  · ipureintro; exact Hdisk
  isplitr
  · ipureintro; exact Hslg
  isplitr
  · rw [hidr, ← Hid]; iexact memberID
  isplitr
  · ipureintro
    rw [hidr]
    try rw [hργ]
    unfold SrvRaft.cfg
    rw [Hrvs, GMap.elem_of_list_to_set, ← Hrid]
    exact Hrmem
  isplitr
  · iunfold etcd_dist.Skel.crRestartMSt
    isplitr; · ipureintro; exact HγB.2.2.2.2
    isplitr; · iexact Hpkg
    isplitr; · iexact Hcons
    iapply (etcd_dist.Skel.restartBootSeed_of_hit gBoot γA γrn
      (by rw [Hm0.2.1, Hrna0]; exact HiA) (by rw [Hm0.2.1, Hrnt0]; exact Hit))
    iframe Hseal0 Hseal
    iexists S.commit
    isplitr
    · rw [Hrn1, Hrnt0, Hsw.1.2.2.2.1]; iexact HcatS
    ipureintro; rw [Hrna0]; have := Hsw.1.2.2.2.2.2.2.1; have := uint_nat_eq S.commit; omega
  isplitr [Hsend w applyWait done stop stopping ctx cancel read leaderChanged leasePrimaryKickC leaseConf SnapshotCountS SnapshotCatchUpEntriesS wg wgMu Hcmown Hnot Hlr3 Hlr4 Hfcr HWreg Hwtok]
  · -- `HBr`: the restart point (`srvBuiltRestartR .off` at `P := A.take σ.b`)
    iunfold srvBuiltRestartRL
    iexists List.take σ.b A
    rw [Hrna0]
    iframe Hloop Happly
    isplitr
    · ipureintro; exact ⟨List.take_prefix _ _, HlastT⟩
    isplitl [HsnapR]
    · iexists msR
      iframe HmsR
      iExactEq HsnapR
      rw [Hrn1, Hrn8]
      rfl
    isplitr [HsnapB]
    rotate_left
    · iExactEq HsnapB; rfl
    -- the apply thread's resources at the image's log `A` (`applyBuiltR .off`, P3's table)
    iunfold applyBuiltR
    -- (AR-9) the state loaded or not, with its load supply
    ihave #HsupT' : ciLoadSup ρ.rd.raft.raft.cl γA ⟨kth, γA.m0.1, γA.m0.1, false⟩ $$ []
    · rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; iexact HsupT2
    have hci : ciEff γA kth = i := by
      unfold ciEff
      rcases Hkth with h | h
      · split <;> (try rw [h]) <;> exact Hm0.2.1
      · rw [if_pos h]; exact Hm0.2.1
    iexists ⟨kth, γA.m0.1, γA.m0.1, false⟩, W64 0, W64 0, false, i, kvAuth ρ.rd.kv A
    -- (keepfix (c)) the apply thread's mirror, `bootOkR`'s seed
    ihave Hrt' : ciRaftTerm (GF := GF) γA.ci γrn.t0 $$ [Hrt]
    · rw [Hrnt0]; iexact Hrt
    iframe Hthr Happ Hrt' Hlr5 HrdApp Haown forceDiskSnapshot HsupT'
    isplitr
    · ipureintro
      have hlt := List.length_take_le σ.b A
      unfold loopOk
      refine ⟨⟨rfl, ?_⟩, hci.symm, ?_⟩
      · dsimp only
        rw [hci, Hm0.2.1]
        word
      · have := HiA; simp; word
    isplitl [Hown HmetaB HrtX]
    · unfold applyBackend
      iframe Hown
      -- (2026-11-29, the meta-read fix) the meta reads at the slot `boot_storage` gave
      iapply HmetaB
      iunfold apply.bkRT at HrtX
      iunfold metaSlot
      iExactEq HrtX; rfl
    isplitr
    · -- (I-L; D67 lead 10) `ci.be = s.be`: both the boot's `d.be`
      ipureintro; exact srvBeTie_mk ({ d with cm := true } : mvcc.KBReal) rfl
    isplitl [Hbmr]
    · unfold srvBemuReaderAt; iexact Hbmr
    isplitl [HbeStart]
    · iExactEq HbeStart; rfl
    isplitl [uberApply Hulate HAR Hw0 HmB Hlk Hopn Hcr0 HRD2 Hlrd2 Hlhandles HdomGate Hlown Hlt1 HWt]
    · -- the uber-applier (`wp_proofG`'s `Hua`, at the restart's KV state)
      ihave #Haus : apply.envAus ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) (crRestartChan γA ρ.lw) $$ []
      · iapply (etcd_dist.Skel.envAus_crRestartChan Hp Hr _
          (clusterNoSnap ρ.rd.raft.raft.cl → decide (ρ.rd.kv.lm ≠ lease.Mode.none) = false) rfl
          γA TRow.triv ρ.rd ρ.lw γ.boot.length γil nmP (HnmP.1.trans (by rfl))
          (by rw [HρRaft] <;> rfl))
        iframe Hcons HpubP
        isplitr
        · iexact HkvSG
        iunfold srvApi.winTieRes
        iexists γwt
        isplitr
        · ipureintro; rfl
        simp only
        rw [Hγl]
        isplitr
        · iexact HwTie
        iexact Hlrdinv
      ihave #Hbo : apply.backendOptsOk ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) (crRestartChan γA ρ.lw) uopts $$ []
      · obtain ⟨Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9, Hu10, Hu11, Hu12⟩ := Huopts
        iunfold apply.backendOptsOk
        simp only
        rw [Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu11, Hu12]
        isplitr
        · iexact Hzlg
        isplitr
        · iunfold apply.isApplyKV; iexact HisKV
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Haus
        isplitr
        · iexact Hapl
        isplitr
        · iexact Hast
        isplitr
        · iapply snap_isAlarmStore true M alst astl lp bc.cl' ({ d with cm := true } : mvcc.KBReal)
            (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) hook Hhknn HalB
            (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
          iframe HalA HBs Hhooks
        isplitr
        · iapply snap_isClusterP (secured := true) (U := membership.memUrls (memBoot γ.boot)) M alst astl lp bc.cl' ({ d with cm := true } : mvcc.KBReal)
            (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
            (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls) hook Hhknn ⟨HmB, HcB⟩
          iframe Hisc HBs Hhooks
          iexists _; iexact Hvcn
        isplitr
        · iunfold apply.isRaftStatus
          iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
          isplitr
          · ipureintro; rfl
          isplitr
          · iintro !> !> %Φ' - HΦ'
            iapply (h79 s bc.nodeID') $$ [] [HΦ']
            · iframe Hpkg memberID
            inext; iintro -; iapply HΦ'; itrivial
          isplitr
          · iintro !> !> %Φ' - HΦ'
            iapply (h80 s) $$ [] [HΦ']
            · iframe Hpkg
              iexact Hlead
            inext; iintro %l -; iapply HΦ'; itrivial
          · iintro !> !> %Φ' - HΦ'
            iapply (h81 s) $$ [] [HΦ']
            · iframe Hti Hpkg
            inext; iintro %t' -; iapply HΦ'; itrivial
        isplitr
        · iunfold apply.isSnapshotServer
          iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
          isplitr
          · ipureintro; rfl
          iintro !> !> %Φ' Hfs HΦ'
          iapply (h82 s) $$ [Hfs] [HΦ']
          · iframe Hpkg; iframe Hfs
          inext; iintro Hfs; iapply HΦ'; iexact Hfs
        isplitr; rotate_left
        · -- (lease stage B, ruling 1 (b)) `E.LE`'s lending, the server's (`srvLeLend`)
          iunfold apply.leLend; (try simp only); iapply (srvLeLendAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm)); rw [Hγl]
          isplitr
          · iexact HltPin
          · iapply kvInv_clockTieX; iexact Hkvinv
        · iunfold apply.isConsistentIndexer
          rw [Hci]
          iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
          isplitr
          · ipureintro; rfl
          iintro !> %C %x %HC
          obtain ⟨cq, cst, cb, crt, hC, hcp, hld, hx⟩ := HC
          subst hC hx
          iintro %Φ' !> Hpre HΦ'
          iapply (wp_wand (Φ := fun w => iprop((
              iprop(applyThreadQ γA cq cst ∗ applyBackend γA cil cb ∗ ciRaftTerm γA.ci crt) -∗
                Φ' #(ciEff γA cst.k)) ∗
              (⌜w = #(ciEff γA cst.k)⌝ ∗ applyThreadQ γA cq cst ∗ applyBackend γA cil cb ∗ ciRaftTerm γA.ci crt))))
            $$ [Hpre HΦ']
          · iapply (wp_frame_step_l' (by rfl) Std.LawfulSet.subset_refl)
            iframe HΦ'
            icases Hpre with ⟨Hcst, Hcb, Hcrt⟩
            iapply (wp_ci_getQ (Rw := TRow.triv) (Lk := LkW)
                (hM := etcd_dist.Skel.crMoveK γA ρ.lw ρ.rd γ.boot.length γil) h83 _ γA cq cil cb crt cst hcp) $$ [Hcst Hcb Hcrt]
            · iframe Hcipkg Hcons HisCI; iframe Hcst Hcb Hcrt
              ileft; ipureintro; exact stLoaded_self_k0 γA cst hld
            iintro ⟨Hcst, Hcb, Hcrt⟩
            rw [hld]
            iframe Hcst Hcb Hcrt
            ipureintro; rfl
          · iintro %w ⟨HΦ', %Hw, HP⟩
            subst Hw
            iapply HΦ' $$ HP

      ihave Hul := Hulate $$ %(({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls } : apply.AEnv GF) : apply.AEnv GF) %(crRestartChan γA ρ.lw) %ρ.rd.kv %γA %cil %γ.cl Hbo []
      · -- (the claim tie's ghost) the server's backend and its lease-primary resource (`srvLpCtx`)
        iunfold srvLpCtx
        ihave #HbeHkA : srvBeHookedAny s γA cil γ.cl _ $$ []
        · iapply (srvBeHookedAny_ofTM (TMh := ThR)
            (etcd_dist.Skel.rtClaimRow_claimLaw γ.cl tag ρ.lw IrR QR))
          iExactEq HbeHk; rfl
        iframe HbeHkA
        isplitl []
        · first | iexact Hpkg | iPkgInit
        isplitr
        · ipureintro; exact ⟨Hhknn, rfl⟩
        -- (#90 S7b, pg34) the applied index's invariant, allocated above (`srvIndices_allocR`)
        iexists ρ.rd; iexact Hai
      icases Hul with ⟨#Hui, Huo⟩
      iexists ua
      iframe uberApply
      isplitl [HAR]
      · -- (m5a) the row at `.on γa` (`acRes_any`): the base applier's auth layer (as `NewServer`'s, E3k) and
        -- the auth apply resource
        iapply (acRes_any (.on γa) s _ ua (kvAuth ρ.rd.kv A)).2
        iframe HAR
        iunfold srvUberBase
        iexists _, _
        iframe authStore lessor
        iunfold apply.uberBaseAuth
        isplitr
        · iexists up, uopts
          iframe Hui
          ipureintro; exact ⟨Hua, Huopts.2.2.2.1, Huopts.2.2.2.2.1⟩
        isplitr
        · iexact HstLb
        iexists astl
        isplitr
        · ipureintro; exact Hastl
        isplitr
        · iexact HstPub
        iframe HstL
        iexact HbBk
      isplitr
      · iunfold apply.applierFor
        iexists up, uopts
        iframe Hui
        ipureintro; exact Hua
      -- (auth-lease S4 item 7b F4) at the apply thread's window `wb` (none when no lease is granted)
      iunfold srvApplyKVW
      iexists wb
      isplitr
      · ipureintro; exact Hwb
      iunfold apply.applyKV
      simp only [restartKV]
      iexists up
      isplitr
      · ipureintro; exact Hua
      isplitl [Huo]
      · icases HM with %HM'
        have hchR := kvChainAt_restored (on := true) ρ.rd.kv A Hc0 Hch0 (kvAlarms_noSpaceOnlyOn (W64 0) Hpl0)
        iExactEq Huo
        rw [← hchR]
        simp only [apply.AEnv.authOn, HM'.1]
        first | done | rfl
      isplitr [Hopn Hcr0]; rotate_left
      · iunfold apply.cmpOwn
        iframe Hopn
        iExactEq Hcr0
        unfold apply.cmpRight apply.cmpShare
        rfl
      iunfold apply.kvOwn
      isplitl [Hw0]
      · iexists _; iexact Hw0
      isplitl [HmB Hlk]
      · iunfold apply.kvBk
        iexists ({ d with cm := true } : mvcc.KBReal)
        iframe HmB Hlk
        isplitr
        · rw [mvcc.api.etcdStorage_hookIs]; iexact Hhooks
        iunfold srvBkTie; ipureintro; rfl
      iframe HRD2
      iunfold apply.leasesLive
      iexists (appliedTableM ρ.rd A).ids
      isplitr
      · iapply leasesKnown_of_items _ _ (fun key id hit =>
          (restartLeaseItems ρ.rd A Hlog0 (by rw [HρRaft]) hkA.1 ⟨key⟩ id
            (by rw [mvcc.api.pendItems_nil]; exact hit)).1)
      iunfold lease.lessorUserW
      simp only
      rw [Hγl]
      iframe Hlrd2 Hlhandles
      isplitl [Hlown]
      · iexact Hlown
      isplitr [HWt]; rotate_left
      · iexact HWt
      iunfold apply.liveHalf
      isplitr [HdomGate]; rotate_left
      · iExactEq HdomGate
        unfold apply.domainGate apply.rawDomain
        rfl
      iunfold apply.ltHalf
      simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
      cases ρ.rd.kv.lg
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]; iframe Hlt1
    isplitl [Hrev]
    · unfold revAuth
      iexists ∅
      iframe Hrev
      ipureintro; intro k hk; simp at hk
    isplitl [Hrdat]
    · iExactEq Hrdat; simp [Hγl]
    isplitr
    · iExactEq Hal0; rfl
    isplitl [Hkhi2]
    · -- (m5a; #92) the merged model's state at the image's log, its auth state the recovered one
      simp only [AuthC.isOn, kvRunM]
      unfold kvRunAtOn kvAppliedOn kvAppliedLOn
      simp only [restartKV]
      iframe HAr HkcA Hkhi2
      ipureintro
      have e : kvFold ρ.rd.kv A =
          (kvAuth ρ.rd.kv A, kvModel ρ.rd.kv A, kvLeases ρ.rd.kv A) := rfl
      simp only [e]
      -- (#89 piece E) the restart's chain is `kvChainAt` of the image's log
      simp [Hc0, HρRaft]
    isplitl [Hrbo HleaseCell Hmem HalOn HauthOn HleOn HclBe HltS HlEv HclA Hck HokO Hleh Hspw Htag]
    · -- the rest buckets at the image's log (`srvRest_restart`)
      -- (the claim tie's ghost) the rows, and the apply thread's half of the claim ghost at the image's log's
      -- claim (`loadLeaseClaim`'s)
      iunfold srvRestM
      isplitr [HclA Hck HokO Hleh Hspw Htag]
      rotate_left
      · isplitr [Htag]; rotate_left
        · iExactEq Htag; rfl
        iapply (apply.claimHalf_split _ _).2
        isplitl [HclA]
        · iExactEq HclA
          first | rfl | simp [srvClaimM, hpre]
        -- (claim tie step 4) the backend's claim-key ghost's half (`bootOkR`'s `Hck`), at the image's claim
        · have hA3 : claimOfP d.P D = srvClaimM ρ.rd A := by
            rw [claimOfP_KB d D]; exact HclD'
          isplitl [Hck]
          · iExactEq Hck
            rw [hA3]
          -- (G1(a) part 2) the open-value keys' flag's half, back from the loader at `0`
          isplitl [HokO]
          · iexists 0; iunfold backend.okOwn at HokO; first | iexact HokO | (iExactEq HokO; rfl)
          -- (ruling 1) the apply thread's half of the lessor's epoch, `NewLessor`'s at `0`
          · ihave #HlpinsW : srvWPins (GF := GF) ρ.rd.kv γl $$ []
            · isplitl []
              · iexact Hlpins
              · iframe HltPin HlsPin
            iapply (srvLessorEpoch_introAt (srvRowOf row) s lp ρ.rd.kv (mvcc.api.mvccLeases γm) 0 _ (Nat.zero_le _)); rw [Hγl]
            iframe lessor Hlinv Hleh HlpinsW HlPool Hlee
            iintro %hlm
            ihave ⟨%γa, %f, Hr, %hf⟩ := Hspw $$ %hlm
            iexists id, γa, f
            isplitl []
            · first | iexact memberID | (rw [← Hid]; iexact memberID) | (rw [Hid]; iexact memberID)
            isplitl [Hr]
            · iExactEq Hr
              simp only [row, hlm, ↓reduceIte, srvRowOf, liveRow]
            ipureintro; rw [srvClaimM_pre_nil _ _ hpre]; exact hf
      -- (member-start lead 23a) at the recovered prefix (`srvRestM_restartAt`): past the bootstrap batch, or inside it
      -- with the log the boot log's prefix (conf entries only, `bootTake_typ`)
      iapply (srvRestM_restartAtFor true (k0 := min (uint.nat i) γ.boot.length) _ ρ.rd A D d M bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot)))
        (W64 0) γ.boot rfl hpre Hc0 (by rw [HρRaft])
        (by
          by_cases hlt : A.length < γ.boot.length
          · right; rw [HwPfx hlt]; exact bootTake_typ _ _ HwBo _
          · left; exact Nat.le_of_eq (Nat.min_eq_right (by rw [HiA]; omega)).symm)
        HbkR
        (fun h => Hng h))
      isplitl [Hrbo HleaseCell]
      · iunfold restartKit; simp only [↓reduceIte]; iframe Hrbo HleaseCell
      iframe Hmem
      isplitl [HalOn HauthOn HleOn HclBe]
      · iapply srvObjsOn_intro alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot)) (kvAlarms (W64 0) A)
          (kvAlarms_noSpaceOnlyOn (W64 0) Hpl0) $$ [$HalOn $HauthOn $HleOn $HclBe]
      isplitl [HltS]
      · iunfold apply.ltHalf
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        cases ρ.rd.kv.lg
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]; iexact HltS
      isplitr
      · unfold srvGrantIf srvGrantable
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        by_cases hlg : ρ.rd.kv.lg = true
        · simp only [hlg, ↓reduceIte]
          rw [Hγl]
          isplitl []
          · iintro !> %lid
            iunfold lease.leaseGranted
            iexists _
            iframe Hlgd
            iintro !>
            iunfold srvGrantGuard
            ipureintro
            rfl
          rw [show (decide (ρ.rd.kv.lm = .mono)) = decide (m = .mono) by
            rw [lease.bootCfg_lm Hlbc]]
          iexact Hlmode
        · simp only [hlg, Bool.false_eq_true, ↓reduceIte]; itrivial
      isplitr
      · unfold srvReqsIf; split
        · iapply (srvReqs_of_recs _ _ recs (appliedTableM_nodup ρ.rd A) hperm)
          rw [Hγl]
          iexact HlReq
        · itrivial
      iexists recs.map (·.1)
      isplitl [HlEv]
      · iunfold apply.everOwn
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        cases ρ.rd.kv.lg
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]; rw [Hγl]; iexact HlEv
      ipureintro
      refine ⟨fun h => ?_, fun _ u hu => appliedTableM_ids_granted ρ.rd hpre A u (hperm.subset hu)⟩
      rcases hGA with h' | h'
      · have h2 : ρ.rd.kv.lg = false := h
        rw [h2] at h'; cases h'
      · exact h'
    isplitl [Htlive]
    · -- the apply thread's membership resource at `A` (`srvMemOk` from the peer URLs, P5)
      iunfold srvApRes
      icases Hbh with ⟨%lgh, #Hbhi⟩
      icases Hclg with ⟨%lgc, #Hclgf, #Hlgcz⟩
      iunfold membership.clusterCid at Hcid
      iexists bk.beHooks',
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩,
        lgh, t, id, bc.cl', lgc, cid, L
      rw [← Hid]
      iframe beHooks Hbhi Htrf memberID cluster Hclgf Hcid
      isplitr
      · iexact Hlgcz
      unfold ccMembRes srvDynLog
      rw [hργ]
      iframe Hrc
      isplitl [Htlive]
      · iexists γn, c, ps.take (min (uint.nat i) γ.boot.length)
        rw [Hγn.2]
        ihave Htlive : iprop(trLive γn t c L ∗ srvTrBack c) $$ [Htlive]
        · iframe Htlive; iunfold srvTrBack; ipureintro; exact Hcq
        iframe Htlive
        isplitr
        · ipureintro; refine ⟨by rw [Hcl, Hid], ?_⟩; rw [Hcd]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [HρRaft]; exact Hsloc) | (rw [HρRaft, Hid]; exact Hsloc)
        isplitr
        · -- (2026-12-11) the apply thread's members at the start: the recovered ones (member-start lead 23a: the
          -- first `min i bootLen` boot members')
          ipureintro
          rw [Hc0, hpre, List.nil_append]; first | exact HmdB | (rw [hργ]; exact HmdB)
        ipureintro
        -- (2026-12-12, ledger d8152dcf9a/4d3ef33b1ec) the directory at the boot members' URLs (`ccDirOk`, the
        -- contract's `Hbdir`), at the recovered members' ids (member-start lead 23a: all of them once past the batch)
        refine ccDirOk_window _ _ _ _ ps _ Hdirok Hdirps.1 ?_ ?_ ?_
        · intro f hf
          try rw [hργ] at hf
          unfold SrvRaft.cfg at hf
          rwa [Hrvs, GMap.elem_of_list_to_set] at hf
        · intro f hf
          first | (rw [hργ]; exact Hbdir f (by rw [Hrvs]; exact hf)) | exact Hbdir f (by rw [Hrvs]; exact hf)
        · intro hb
          unfold srvBootPast at hb
          rw [hpre, List.nil_append] at hb
          try rw [hργ] at hb
          rw [Nat.max_eq_right HkA] at hb
          rw [Nat.min_eq_right (by rw [HiA]; exact hb)]
          exact List.take_of_length_le (Nat.le_of_eq Hrbok.1.symm)
      ipureintro
      -- (member-start lead 23a) the cover over the recovered members (`Members()`' ids, `HmdB`), and their bounds
      -- (`srvMemOk_window`)
      refine ⟨⟨fun f hf hne => ?_, ?_⟩, ?_⟩
      · apply Hcov f _ (by rw [Hid] at hne; exact hne)
        rw [Hc0, hpre, List.nil_append] at hf
        try rw [hργ] at hf
        exact (HmdB.2.1 f).2 hf
      · apply srvMemOk_window _ _ _ A Hc0 hpre HkA
        · first | (rw [hργ]; exact HwIds') | exact HwIds'
        · first | (rw [hργ]; exact HwBo.1) | exact HwBo.1
        · first | (rw [hργ]; exact Hcfg20) | exact Hcfg20
      · unfold SrvRaft.cfg
        rw [Hrvs, GMap.elem_of_list_to_set, Hid, ← Hrid]
        exact Hrmem
    -- (m5a) the token rights (`HTR`), at the image's index: `ciEff γA 0 = γA.m0.1 = i` (`Hm0`, `hci`)
    have hk : uint.Z (ciEff γA (W64 0)) ≤ uint.Z (ciEff γA kth) := by
      rw [hci]; unfold ciEff; rw [if_pos rfl, Hm0.2.1]; exact Int.le_refl _
    iapply (acTok_mono ρ.rd.raft (.on γa) (ciEff γA (W64 0)) (ciEff γA kth) hk)
    iexact HTR
  isplitl [Hsend]
  · simp only [srvErM]; iexact Hsend
  isplitr
  · iapply (idCred_supply ρ.ids Hrb)
  isplitr
  · iunfold clusterVersionOk
    iexists bc.cl'
    isplitr
    · iexact cluster
    isplitr
    · iexact Hcvm
    iintro !> %h %Φ' !> Hk HΦ'
    iapply (h84 s bc.cl' h) $$ [Hk] [HΦ']
    · iframe Hcvm Hpkg cluster; iframe Hk
    inext; iintro %v Hv; iapply HΦ' $$ Hv
  isplitr
  · ipureintro; (try unfold backend.rdPoolN); omega
  isplitl [w]
  · iexists _; iexact w
  isplitl [applyWait]
  · iexists _; iexact applyWait
  isplitl [done]
  · iexists _; iexact done
  isplitl [stop]
  · iexists _; iexact stop
  isplitl [stopping]
  · iexists _; iexact stopping
  isplitl [ctx]
  · iexists _; iexact ctx
  isplitl [cancel]
  · iexists _; iexact cancel
  isplitl [read]
  · iexists _; iexact read
  isplitl [leaderChanged leasePrimaryKickC leaseConf]
  · isplitl [leaderChanged]
    · iexists _; iexact leaderChanged
    -- (lease timing S5 stage B, 2026-12-06) the lease-primary fields `start` sets
    iunfold srvLeaseStartOwn
    isplitl [leasePrimaryKickC]
    · iexists _; iexact leasePrimaryKickC
    iexists null
    rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef
    iExactEq leaseConf; first | rfl | simp
  isplitl [SnapshotCountS]
  · iexists _; iexact SnapshotCountS
  isplitl [SnapshotCatchUpEntriesS]
  · iexists _; iframe SnapshotCatchUpEntriesS
    ipureintro; intro hm; exact absurd (by rw [HρRaft] at hm; exact hm) Hnsm
  isplitl [wg]
  · iexact wg
  isplitl [wgMu]
  · iexact wgMu
  isplitl [Hcmown]
  · iexists _; iexact Hcmown
  isplitl [Hnot]
  · iexact Hnot
  isplitl [Hlr3]
  · iexact Hlr3
  isplitl [Hlr4]
  · iexact Hlr4
  isplitl [Hfcr]
  · iexists fcn
    iframe firstCommitInTerm Hfcr
  isplitl [HWreg]
  · iunfold srvWTBudget; iexists γp
    iframe HWA0 HWreg
    iapply HWBp; ipureintro; rfl
  iexact Hwtok

/-- `specRCoreGuarded` from `specRCoreGuardedErr` at `errNe`: the contract of `bootstrap` takes the URLs from the configuration's
rows. -/
theorem NewServer.specRCoreGuarded_of_err [HasExt reflectExt] (H : NewServer.specRCoreGuardedErr (GF := GF) (hG := hG) (fun _ => True) errNe) :
    NewServer.specRCoreGuarded (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m γl γa R KL tickets pinned reg df slot hSeedPin hSpend hrow hpn hNZ Hidnz HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hcbl
    Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hfnc
    Hdwd Hbwb Hbind Hcbw Hhnl hNS
  letI : MemStorReg GF := ⟨γ.reg⟩
  have h := H
    cfg U γ id ρ ρo E₀ N Φs γn dir m γl γa R KL tickets pinned reg df slot hSeedPin hSpend hrow hpn hNZ Hidnz HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hcbl
    Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hfnc
    Hdwd trivial Hbwb Hbind Hcbw Hhnl hNS
  iintro %Φ Hpre HΦ
  iNamed Hpre
  ihave #HbE := etcd_dist.Skel.bootContractRCQPreHErr_of $$ [$Hcfgro $Hboot]
  ihave #HroN : iprop(cfg.PeerURLs' ↦*□ U.peer ∗ cfg.ClientURLs' ↦*□ U.client) $$ []
  · iunfold bootCfgRO at Hcfgro
    icases Hcfgro with ⟨#HroP, #HroC, -⟩
    iframe HroP HroC
  iapply h $$ [-HΦ]
  · iframe HbE HroN
    iframe
    iframe #
    ipureintro
    exact ⟨Hγn, Hdisk, Hmmap⟩
  iintro !> %srv %err ⟨HR, H⟩
  iapply HΦ
  iframe HR
  icases H with (⟨%h1, %h2, Htok⟩ | H)
  · ileft; iframe Htok; ipureintro; exact ⟨h1, h2⟩
  · iright; iexact H

/-- **Guarded `NewServer(cfg)` at restart** (`NewServer.specRCoreGuarded`). -/
theorem NewServer.wp_proofRCoreGuarded [HasExt reflectExt]
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h1 : zap.Error.spec (GF := GF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := GF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := GF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := GF) (hG := hG))
    (h7 : types.ID.String.spec (GF := GF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Ready.spec (GF := GF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Tick.spec (GF := GF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := GF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := GF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := GF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := GF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (h23 : math.Ceil.spec (GF := GF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := GF) (hG := hG))
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := GF) (hG := hG))
    (h26 : mvcc.api.New.spec (GF := GF) (hG := hG))
    -- (R6, 2026-11-07, the `lean` merge) mvcc's API laws the boot uses (the store over its
    -- storage, `BootStore.boot_storage`; the store invariant, `bootStore_holds`; the readers'
    -- census of the error paths, `stop_census`; the compactor's revision getter)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    -- (P-NSR) the backend's open laws at the mode tag (`boot_storageRM`)
    (hopenM : mvcc.api.etcdStorage_openM.law (GF := GF))
    (hrestM : mvcc.api.backendRestM_open.law (GF := GF))
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    -- (M6b-1 step 4, 2026-12-10) the store's persistent `Rev` right, which a compactor's calls borrow (`srvCompactR`)
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := GF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hSR : mvcc.api.mvccStorageFor_rest.law (GF := GF))
    (h27 : newCorruptionChecker.spec (GF := GF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe GF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := GF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := GF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.specObs (GF := GF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (h34 : ∀ (gBoot : GName) (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
        (Lk : TLink GF) (γw : GName),
      lkMoveK γ Lk iprop(True) →
      (∀ (st : ApplyState) (i : w64), st.pending = false →
        lendRead γw false ∗ consLk γ Lk st ⊢ |==> (lendRead γw false ∗ consLk γ Lk { st with k := i, pending := true })) →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
          isServerCI s γ ci cl TRow.triv Lk (fun _ _ => ciSaved gBoot cl γ) }}
        (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook")) (Val #()))
      {{ (g : GoFunc), RET #g; ⌜g ≠ func.nil⌝ ∗ savedHookQ (1 : Qp).half.half γ ci cl TM γw #g }})
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (h38 : rafthttp.Transport.Start.spec (GF := GF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := GF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := GF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := GF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Step.spec (GF := GF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := GF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := GF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    -- the error paths' `b.Close()` at the backend's crash tag
    (hBSCM : bootstrappedServer.Close.specTag (GF := GF) (hG := hG))
    -- (M6b-1 step 4, 2026-12-10) the compactor's run precondition's `Compact` (`compactableOk_server_mode`)
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specRCoreGuarded (GF := GF) (hG := hG) :=
  NewServer.specRCoreGuarded_of_err (
    NewServer.wp_proofRCoreGuardedErr (fun _ => True) errNe h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 (authSrvTPAtHErr_errNe true hTP) hKit h26 Hp Hr hsh hfresh hopenM hrestM hRS hRevOf hRevP hCR hSR h27 h28 h29 h31 h32 h33 h34 hLLC h35 h36 h37 hRCV (rafthttp.Transport.Start.specErrT_of_specErr errNe _ h38) h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90 h91 h92 h93 h94 h95 hAG hBSCM hCmpS hClR hMem)

end proof

end EtcdGrove
end Perennial
