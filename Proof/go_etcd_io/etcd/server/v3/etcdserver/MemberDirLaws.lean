/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple's bundles: persistence and introduction** (the one-spec plan's M3 step 2,
`notes/etcd-one-spec-plan.md` §2, §3): the three persistent conjuncts of `NewServer.specCase`'s precondition
(`#Henv`, `#Hcfg`, `#Hboot`: `MemberDir.envOk`, `MemberDir.cfgOk`, `MemberDir.bootContract`) are `Persistent`, and
`envOk`, `cfgOk`, `kvMember` are introduced from today's premises (the `NewServer` arms' explicit premises and rows),
as `srvReqIds_intro`, `rafthttp.memberNet_intro`, `lease.lessorFresh_intro` (and, until no-mode N3 m5a, `auth.namesFresh_off`) are for the
sealed bundles. Beside `MemberDir.lean`, so that its importers do not rebuild.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

namespace MemberDir

instance envOk_persistent : Persistent (envOk (GF := GF)) := by
  unfold envOk; infer_instance

instance cfgOk_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (dir : w64 → List GoString) (ρ : ReqNames) (m : lease.Mode) (N : Nat)
    {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    Persistent (cfgOk (GF := GF) cfg U γ id dir ρ m N Fr) := by
  unfold cfgOk; infer_instance

instance bootContract_persistent (κ : SrvCustody GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat)
    (dir : w64 → List GoString) (ds : DirState) {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    Persistent (bootContract (GF := GF) κ R cfg U γ id N dir ds Fr) := by
  unfold bootContract
  cases κ <;> cases ds <;> infer_instance

/-- **`envOk`'s introduction** from today's premises (`Hpkg`, `Hcci` and the pure ones). -/
theorem envOk_intro (hvoff : EtcdVerifyOff (GF := GF)) (htb : threadBound GF ≤ backend.rdPoolN)
    (hrb : receiptBound GF ≤ 2 ^ 48) (hdisk : storage.diskOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ⊢
      envOk (GF := GF) := by
  unfold envOk
  iintro ⟨#Hpkg, #Hcci⟩
  iframe Hpkg Hcci
  ipureintro
  exact ⟨hvoff, htb, hrb, hdisk⟩

/-- **`cfgOk`'s introduction** at the start condition `Fr`, from today's premises (the `NewServer` arms' premises on the configuration, the modes,
the names' ties and the write budget, and the read-only cells `Hfg`, `Hlcp`, `Hzlg`, `Hcfgro`). -/
theorem cfgOk_introAt (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (dir : w64 → List GoString) (ρ : ReqNames) (m : lease.Mode) (N : Nat)
    -- the configuration's own fields
    (hbco : bootCfgOk cfg) (hbcf : Fr cfg U) (hbl : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hmrb : v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes'))
    (hmto : v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps')) (hrn : raftNode.bootCfg cfg)
    (hmtc : lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg)
    (hmmap : storage.openMmapOk cfg) (hfnc : cfg.ForceNewCluster' = false)
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hsce : clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries')
    (hfg : ∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p)
    -- the modes
    (hcmpc : v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret)
    (hauth : cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32)
    (hlease : lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au)
    -- the deployment's and the names' ties
    (hraft : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hrule : γ.rule = srvRule (W64 0) γ.boot)
    (hbootl : γ.boot.length ≤ 2 ^ 60) (hpd : peerURLsDir dir id U.peer) (hpf : etcdURLsFit U.peer)
    (hcf : etcdURLsFit U.client) (hnm : cfg.Name'.length < 2 ^ 20)
    -- the write budget
    (hrbN : receiptBound GF ≤ N + 1) (hwb : N + 7 + bootWB ≤ backend.wbInit) :
    isFeatureGate cfg.ServerFeatureGate' ∗ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ⊢
      cfgOk (GF := GF) cfg U γ id dir ρ m N Fr := by
  unfold cfgOk
  iintro ⟨#Hfg, #Hlcp, #Hzlg, #Hro⟩
  isplitr
  · ipureintro
    exact ⟨hbco, hbcf, hbl, hmrb, hmto, hrn, hmtc, hmmap, hfnc, hwd, hsce, hfg⟩
  isplitr
  · ipureintro
    exact ⟨hcmpc, hauth, hlease⟩
  isplitr
  · ipureintro
    exact ⟨hraft, hrule, hbootl, hpd, hpf, hcf, hnm⟩
  isplitr
  · ipureintro
    exact ⟨hrbN, hwb⟩
  iframe Hfg Hlcp Hzlg Hro

/-- `cfgOk_introAt` with no discovery. -/
theorem cfgOk_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (dir : w64 → List GoString) (ρ : ReqNames) (m : lease.Mode) (N : Nat)
    -- the configuration's own fields
    (hbco : bootCfgOk cfg) (hbcf : bootCfgFresh cfg U) (hbl : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hmrb : v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes'))
    (hmto : v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps')) (hrn : raftNode.bootCfg cfg)
    (hmtc : lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg)
    (hmmap : storage.openMmapOk cfg) (hfnc : cfg.ForceNewCluster' = false)
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hsce : clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries')
    (hfg : ∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p)
    -- the modes
    (hcmpc : v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret)
    (hauth : cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32)
    (hlease : lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au)
    -- the deployment's and the names' ties
    (hraft : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hrule : γ.rule = srvRule (W64 0) γ.boot)
    (hbootl : γ.boot.length ≤ 2 ^ 60) (hpd : peerURLsDir dir id U.peer) (hpf : etcdURLsFit U.peer)
    (hcf : etcdURLsFit U.client) (hnm : cfg.Name'.length < 2 ^ 20)
    -- the write budget
    (hrbN : receiptBound GF ≤ N + 1) (hwb : N + 7 + bootWB ≤ backend.wbInit) :
    isFeatureGate cfg.ServerFeatureGate' ∗ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ⊢
      cfgOk (GF := GF) cfg U γ id dir ρ m N :=
  cfgOk_introAt bootCfgFresh cfg U γ id dir ρ m N hbco hbcf hbl hmrb hmto hrn hmtc hmmap hfnc hwd hsce hfg hcmpc hauth hlease hraft hrule hbootl hpd hpf hcf hnm hrbN hwb

/-- **`kvMember`'s introduction** from today's premises (the KV names' start values, the stand-in's mode and witness)
and rows (`Hkvinv`, `Hkvs`, `Hcok`, `Hrev`, `Hrd`). -/
theorem kvMember_intro (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (hc0 : ρ.rd.kv.c0 = W64 0) (hch : ρ.rd.kv.ch0 = apply.alarmChain true false false)
    (hlog : ρ.rd.kv.log0 = [[], []]) (hNx : E₀.Nx = srvApi.kvNx ρ.rd) :
    kvInv ρ.rd.raft ρ.rd.kv ∗ srvApi.newServerStoreFreshA E₀.γs ∗
        ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        srvReadNamesFreshNK ρ.rd ∗ srvLateFresh ρ ⊢
      kvMember (GF := GF) ρ E₀ := by
  unfold kvMember kvFresh
  iintro ⟨#Hinv, Hkvs, Hcok, Hrev, Hrd, Hlw⟩
  isplitr
  · ipureintro
    exact ⟨hc0, hch, hlog, hNx⟩
  iframe Hinv
  iframe

end MemberDir

end laws

end EtcdGrove
end Perennial

end
