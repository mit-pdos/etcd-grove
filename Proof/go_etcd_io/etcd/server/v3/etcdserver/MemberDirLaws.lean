/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple's bundles: persistence and introduction** (the one-spec plan's M3 step 2,
`notes/etcd-one-spec-plan.md` §2, §3): the three persistent conjuncts of `NewServer.specCase`'s precondition
(`#Henv`, `#Hcfg`, `#Hboot`: `MemberDir.envOk`, `MemberDir.cfgOk`, `MemberDir.bootContract`) are `Persistent`, and
`envOk`, `cfgOk`, `kvMember` are introduced from today's premises (the `NewServer` arms' explicit premises and rows),
as `srvReqIds_intro`, `rafthttp.memberNet_intro`, `lease.lessorFresh_intro` and `auth.namesFresh_off` are for the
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
    (id : w64) (dir : w64 → List GoString) (ρ : ReqNames) (on cmp : Bool) (m : lease.Mode) (N : Nat) :
    Persistent (cfgOk (GF := GF) cfg U γ id dir ρ on cmp m N) := by
  unfold cfgOk; infer_instance

instance bootContract_persistent (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ds : DirState) :
    Persistent (bootContract (GF := GF) R cfg U γ id N dir ds) := by
  unfold bootContract
  cases ds <;> infer_instance

/-- **`envOk`'s introduction** from today's premises (`Hpkg`, `Hcci` and the pure ones). -/
theorem envOk_intro (hvoff : EtcdVerifyOff (GF := GF)) (htb : threadBound GF ≤ backend.rdPoolN)
    (hrb : receiptBound GF ≤ 2 ^ 48) (hbuq : apply.backendUnderQuota) (hdisk : storage.diskOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ⊢
      envOk (GF := GF) := by
  unfold envOk
  iintro ⟨#Hpkg, #Hcci⟩
  iframe Hpkg Hcci
  ipureintro
  exact ⟨hvoff, htb, hrb, hbuq, hdisk⟩

/-- **`cfgOk`'s introduction** from today's premises (the `NewServer` arms' premises on the configuration, the modes,
the names' ties and the write budget, and the read-only cells `Hfg`, `Hlcp`, `Hzlg`, `Hcfgro`). -/
theorem cfgOk_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (dir : w64 → List GoString) (ρ : ReqNames) (on cmp : Bool) (m : lease.Mode) (N : Nat)
    -- the configuration's own fields
    (hbco : bootCfgOk cfg) (hbcf : bootCfgFresh cfg U) (hbl : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hmrb : v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes'))
    (hmto : v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps')) (hrn : raftNode.bootCfg cfg)
    (hmmap : storage.openMmapOk cfg) (hfnc : cfg.ForceNewCluster' = false)
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hsce : clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries')
    (hfg : ∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p)
    -- the modes
    (hcmpc : v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' cmp ρ.rd.kv.cret)
    (hcrc : cfg.AutoCompactionRetention' ≠ W64 0 → cmp = true)
    (hcmpon : cmp = true → on = false) (hkcmp : ρ.rd.kv.cmp = cmp)
    (hauth : on = true → cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32)
    (hlease : lease.bootCfg (GF := GF) ρ.rd.kv.lm m on)
    -- the deployment's and the names' ties
    (hraft : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hrule : γ.rule = srvRule (W64 0) γ.boot)
    (hbootl : γ.boot.length ≤ 2 ^ 60) (hpd : peerURLsDir dir id U.peer) (hpf : etcdURLsFit U.peer)
    (hcf : etcdURLsFit U.client)
    -- the write budget
    (hrbN : receiptBound GF ≤ N + 1) (hwb : N + 7 + bootWB ≤ backend.wbInit) :
    isFeatureGate cfg.ServerFeatureGate' ∗ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ⊢
      cfgOk (GF := GF) cfg U γ id dir ρ on cmp m N := by
  unfold cfgOk
  iintro ⟨#Hfg, #Hlcp, #Hzlg, #Hro⟩
  isplitr
  · ipureintro
    exact ⟨hbco, hbcf, hbl, hmrb, hmto, hrn, hmmap, hfnc, hwd, hsce, hfg⟩
  isplitr
  · ipureintro
    exact ⟨hcmpc, hcrc, hcmpon, hkcmp, hauth, hlease⟩
  isplitr
  · ipureintro
    exact ⟨hraft, hrule, hbootl, hpd, hpf, hcf⟩
  isplitr
  · ipureintro
    exact ⟨hrbN, hwb⟩
  iframe Hfg Hlcp Hzlg Hro

/-- **`kvMember`'s introduction** from today's premises (the KV names' start values, the stand-in's mode and witness)
and rows (`Hkvinv`, `Hkvs`, `Hcok`, `Hrev`, `Hrd`). -/
theorem kvMember_intro (on : Bool) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (hc0 : ρ.rd.kv.c0 = W64 0) (hch : ρ.rd.kv.ch0 = apply.alarmChain on false false)
    (hlog : ρ.rd.kv.log0 = [[], []]) (hcmp : E₀.cmp = ρ.rd.kv.cmp) (hNx : E₀.Nx = srvApi.kvNx ρ.rd on) :
    kvInvM on ρ.rd.raft ρ.rd.kv ∗ srvApi.newServerStoreFreshA E₀.γs ∗
        ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        srvReadNamesFreshNK ρ.rd ⊢
      kvMember (GF := GF) on ρ E₀ := by
  unfold kvMember kvFresh
  iintro ⟨#Hinv, Hkvs, Hcok, Hrev, Hrd⟩
  isplitr
  · ipureintro
    exact ⟨hc0, hch, hlog, hcmp, hNx⟩
  iframe Hinv
  iframe

end MemberDir

end laws

end EtcdGrove
end Perennial

end
