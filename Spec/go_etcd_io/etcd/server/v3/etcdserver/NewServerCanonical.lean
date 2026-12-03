/- Lean-first (no Rocq counterpart).

**DRAFT (the one-spec plan, `notes/etcd-one-spec-plan.md` §2; CS-2 2026-12-02): the canonical `NewServer` spec**
`NewServer.specCanon (ds : DataDir) on cmp`, one spec over the data directory's state (`DataDir.lean`): its fresh
arm `NewServer.specArmF` (`specGAtA` with the loop in keep mode and the keep row) and its crash arm
`NewServer.specArmC` (`specC` at the image's witnesses, the loop in keep mode, the keep row on success).
**Definitions only: no axiom asserts them and no existing spec changes.** If Upamanyu approves the plan, the
existing variants become instances of this text (the corollaries below check that they follow): `specGAtA` from the
fresh arm (`NewServer.specCanon_GAtA`: the stop's token split back out of the keep row, `srvBuiltGK_unkeep`, the rest
dropped), `specC` from the crash arm (`NewServer.specCanon_C`); `specGAt`/`specG` follow from `specGAtA` by the
existing `NewServer.wp_proofGAt`/`wp_proofG` (proof tier, not imported here), `specR` through
`srvDiskImageAt ⊢ srvCrashImageAt` (not yet proved).

What is not yet the plan's final form: the two arms are two texts selected by `match` (the plan's dispatch rows
`dsCfgOk`/`dsBoot`/`dsPre`/`dsBuilt`/`dsErrKeep` would factor their common rows into one text; they are the same rows
word for word, copied from `specGAtA` and `specC`). The k8s line's guard `on = true → authRecordsFit` (KC-8) is in the
dist instance (`ServeDistCanonical.lean`'s `NewServer.specCanon_dist`) and NOT here: in-process `specGAtA` keeps it
unconditional, and whether the in-process proof needs it at auth off is not checked (the plan's §4: a listed
deviation, or the same guard here once checked). The section takes the file extension's instances (the keep row's
`osSpineDur`), as `NewServerDistK.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataDir

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The fresh arm, over the keep rows** (DRAFT): `NewServer.specGAtA`'s text with the loop in keep mode
(`srvBuiltGK`). (CS-8, 2026-12-02, etcd-grove-03's option (ii)) The rows that depend on where the run's crash keeps
live are parameters: `Pre cfg γ id ρ γd` (the WAL's slot, raft's durable state and vacancy, the snapshot map's
authority), `Ok cfg γ id γrn` (the success post's keep row), `Err cfg γ id` (the error post's), as the dist arm's
(`NewServer.specArmF_distK`); `NewServer.specArmF` is today's instance. -/
abbrev NewServer.specArmFK (on cmp : Bool)
    (Pre : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → ReqNames → GName → IProp GF)
    (Ok : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → RNNames GF → IProp GF)
    (Err : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString)
    (γd : GName)
    (m : lease.Mode)
    -- (F7 step 2) the member's lessor name, the caller's
    (γl : GName)
    -- (#50 F7 S2, P-A1) the member's auth names, the caller's
    (γa : auth.AuthNames)
    -- (2026-11-27, restartN's first boots) the frame `bootstrap`'s contract borrows (`bootstrapContractF`)
    (R : IProp GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  γ.rule = srvRule (W64 0) γ.boot →
  (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain on false false →
  ρ.rd.kv.log0 = [[], []] →
  ρ.rd.kv.cmp = cmp →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' cmp ρ.rd.kv.cret →
  (cmp = true → on = false) →
  E₀.cmp = cmp →
  E₀.Nx = srvApi.kvNx ρ.rd on →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  etcdURLsFit U.peer → etcdURLsFit U.client →
  raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
  (on = true → cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧
    uint.Z cfg.TokenTTL' < 2 ^ 32) →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m on →
  bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ -- (#50 F7 S2, P-A1) with auth on, `γa`'s fresh authorities (`srvAuthNamesFresh`)
      "Hγa" ∷ (if on then srvAuthNamesFresh γa else iprop(True)) ∗
      -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
      "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      "#Hboot" ∷ bootstrapContractF R cfg U γ id ctxs N dir ∗ "HR" ∷ R ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      -- (CS-8) the keep-dependent rows (today's: `wal.bootRes cfg`, `raftState … init ∗ nodeVacant`, the map)
      "Hrows" ∷ Pre cfg γ id ρ γd ∗
      "Hnboot" ∷ nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "#Hkvinv" ∷ kvInvM on ρ.rd.raft ρ.rd.kv ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
      "%Haufit" ∷ ⌜authRecordsFit⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ Err cfg γ id) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
          ⌜envAgree E E₀ ∧ E.authOn = on ∧ (on = true → E.authMode = .on γa) ∧
            mvcc.api.mvccLeases E.γ = γl⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- (keep mode) the loop's WAL share without the stop's token, which the keep row holds
          srvBuiltGK on srv γA ci TM E ρ ρ.rd (srvErM on ρ E₀ (W64 0) (W64 0) (bootKVOf on) id (srvTrKey γn γk) (srvTrStopK γk))
            γrn b (W64 0)
            (W64 0) (bootKVOf on) N ∗
          srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          lease.srvInv on srv E m ∗
          leaseTTLRowR srv γ.vs ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ (⌜on = true⌝ → srvAuthStoreOn srv E.RD) ∗
          srvStop.keep srv cfg E γrn γk ∗
          -- (the keep row, both arms) the generation's keeps for its next crash (CS-8: the row `Ok`)
          Ok cfg γ id γrn) }}

/-- **Today's fresh arm**: `NewServer.specArmFK` with the keep rows in the triple. -/
abbrev NewServer.specArmF (on cmp : Bool) : Prop :=
  NewServer.specArmFK (GF := GF) (hG := hG) on cmp
    (fun cfg γ id _ γd => iprop(wal.bootRes cfg ∗ (raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id) ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit)))
    (fun cfg γ id γrn => srvKeepRow γ id cfg.DataDir' γrn)
    (fun _ _ _ => iprop(True))

/-- **The crash arm** (DRAFT): `NewServer.specC`'s text at the image's witnesses, with the loop in keep mode
(`srvBuiltRC .off … rnWalTokLK`) and the keep row on success (`specC`'s two tokens on the error arm). -/
abbrev NewServer.specArmCK (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64)
    (A : List EntryModel) (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec)
    (Pre : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → IProp GF)
    (Ok : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → RNNames GF → IProp GF)
    (Err : go_etcd_io.etcd.server.v3.config.ServerConfig → SrvRaft → w64 → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  -- the restarted names the stopped ones where the cluster sees them
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  -- (auth-lease S4, 2026-11-16) a cluster outside raft's no-snapshot mode (`RestartNode`'s)
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain false false false →
  ρ.rd.kv.log0 = [[], []] →
  ρ.rd.kv.cmp = false →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' false ρ.rd.kv.cret →
  E₀.cmp = false →
  E₀.Nx = srvApi.kvNx ρ.rd false →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  -- (fmt stage 1, 2026-11-24) the URLs within etcd's URL bounds (`NewServer.spec`'s)
  etcdURLsFit U.peer → etcdURLsFit U.client →
  raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  -- what the crash contract covers: no forced new cluster, the WAL in the data directory's
  -- dedicated WAL directory (wal-link P2)
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  -- (AR-10, bootstrap restart S5, 2026-12-03) the image's storage registry empty (fresh after a crash;
  -- `bootstrapCrashContract`'s premise)
  M = ∅ →
  -- (G7, bootstrap restart S5, 2026-12-03) the backend file exists when the image is in the `.snap.db`
  -- recovery's window (`bootstrapCrashContract`'s second case)
  (uint.nat i < σ.b → D ≠ ∅) →
  -- (bootstrap restart S5, 2026-12-03, twelfth session; approved, coordinator-E #50 7370266248) the deployment's names
  -- as `bootstrap.specCrashContract` takes them (at `ps := γ.vs`): `bootstrap`'s crash contract is proved from its code
  -- (`bootstrapCrashContract_of_core`), so the proof gets it from `#Hpkg` in place of a premise `#HbootC`
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  γ.vs ≠ [] → γ.vs.Nodup → W64 0 ∉ γ.vs → id ∈ γ.vs → srvBootLogOk γ.vs γ.boot →
  id = bootGo.id cfg U → bootGo.idRaftOk cfg U →
  (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- (bootstrap restart S5, 2026-12-03) `bootstrap`'s graceful contract, on a data directory a stop left: a crash
      -- image that is a graceful one carries the graceful files (`srvFilesCH`), not the crash contract's (`srvFilesRTA`
      -- at a named area with its share), so that case restarts through this one (`NewServer.wp_proofC`). (Twelfth
      -- session) The crash contract is no longer a premise (`#HbootC`): the proof has it from `#Hpkg`.
      "#HbootG" ∷ bootstrapRestartContract cfg U γ id N dir ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      -- the image the crash left, in the configuration's data directory
      -- (CS-8) the keep-dependent rows `Pre` (today's: the whole image `srvCrashImageAt`)
      "Himg" ∷ Pre cfg γ id ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      -- this incarnation's names, fresh (the caller allocates them per incarnation)
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      -- the cluster's KV invariant (the caller has it at `ρo`: `kvInv_restartNames`)
      "#Hkvinv" ∷ kvInvM false ρ.rd.raft ρ.rd.kv ∗
      "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Haufit" ∷ ⌜authRecordsFit⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      -- (the error arm) `specC`'s keeps: raft's crash token of the vacancy `NewServer` arms and the snapshot
      -- directory's crash token (on success both are in the keep row)
      ((⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ Err cfg γ id) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data),
          -- (R3-34 S2, 2026-11-29) the restarted apply state and backend data: the image's, or, after the
          -- `.snap.db` recovery (a revived WAL snapshot above the image's index), the snapshot file's, a
          -- longer committed log
          ⌜envAgree E E₀ ∧ E.authOn = false ∧
            ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part's restart form, at the restart's apply state (the KV model of `A`)
          -- (keep mode) the restart's built part, the loop's WAL share without the stop's token
          srvBuiltRC .off srv γA ci TM E ρ ρ.rd
            (srvErM false ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk))
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv)) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
          -- the lease subsystem's part, its lessor's history from the snapshot `NewLessor` recovers
          -- of the image's `lease` bucket (CP2 review finding 2: a first start's is empty)
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt false srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          srvStop.keep srv cfg E γrn γk ∗
          -- (the keep row, both arms; stronger than `specC`'s post) (CS-8: the row `Ok`)
          Ok cfg γ id γrn) }}

/-- **Today's crash arm**: `NewServer.specArmCK` with the keep rows in the triple. -/
abbrev NewServer.specArmC (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64)
    (A : List EntryModel) (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec) : Prop :=
  NewServer.specArmCK (GF := GF) (hG := hG) ρo S σ i A D mb M
    (fun cfg γ id => srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M)
    (fun cfg γ id γrn => srvKeepRow γ id cfg.DataDir' γrn)
    (fun cfg γ id => iprop((∃ x, nodeCrashTok γ.cl id x) ∗ srvSnapKeep γ id cfg.DataDir'))

/-- **The canonical `NewServer` spec** (DRAFT): by the data directory's state; the crash arm at auth off and no
compaction (`specC`'s and `etcd_safe`'s class: widening it later deletes the premise). -/
abbrev NewServer.specCanon (ds : DataDir) (on cmp : Bool) : Prop :=
  match ds with
  | .fresh => NewServer.specArmF (GF := GF) (hG := hG) on cmp
  | .crash ρo S σ i A D mb M =>
      on = false → cmp = false → NewServer.specArmC (GF := GF) (hG := hG) ρo S σ i A D mb M

end spec

section corollaries
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`specGAtA` is an instance of the fresh arm** (the plan's step-1 scratch check, in Lean): the stop's token
split back out of the keep row (`srvKeepRow_stop`) recombines the keep-mode built part into `srvBuiltG`
(`srvBuiltGK_unkeep`); the rest of the keep is dropped. -/
theorem NewServer.specCanon_GAtA (on cmp : Bool)
    (h : NewServer.specCanon (GF := GF) (hG := hG) .fresh on cmp) :
    NewServer.specGAtA (GF := GF) (hG := hG) on cmp := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hkcmp Hcbl Hmrb Hmto Hcb Hcon Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded as Hpre
  iapply (h cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hkcmp Hcbl Hmrb Hmto Hcb Hcon Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb) $$ [Hpre]
  · iNamed Hpre
    icases Hnboot with ⟨Hnb, Hrs, Hnv⟩
    iframe Hγa Hlslot Hpkg Htok Hfg Hlcp Hboot HR Hzlg Hvoff Hcfgro Hrauth Hnb Hsrl Hidc Hpfxi Hidk HNZ0 Hpmint
    iframe Hrdctx Hids Hwtok Hkvs Hcok Hrev Hrd Hkvinv Hnet Hcci
    iframe %Hγn
    iframe %Hsloc
    iframe %Haufit
    iframe %Hbuq
    iframe %Hdisk
    isplitl [Hwdf Hrs Hnv Hsdir]
    · dsimp only
      isplitl [Hwdf]; · iexact Hwdf
      isplitl [Hrs Hnv]; · iframe Hrs Hnv
      iexact Hsdir
    ipureintro; exact Hmmap
  iintro !> %srv %err ⟨HR, Hpost⟩
  iapply HΦ
  iframe HR
  icases Hpost with (⟨%Hl, Htok, -⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %Hq, Hss, Hwb, Hbg, Hgap, Hsb, Hsv, Hmc,
    Hrc, Hnm, Htt, Hlist, Hls, Httl, Hcf, #Hau, Hsk, Hkr⟩)
  · ileft; iframe Htok; ipureintro; exact Hl
  ihave ⟨Hst, -, -⟩ := srvKeepRow_stop (GF := GF) γ id cfg.DataDir' γrn $$ Hkr
  ihave Hbg := srvBuiltGK_unkeep (GF := GF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ [Hst Hbg]
  · iframe Hst Hbg
  iright
  iframe Htok
  isplitr; · ipureintro; exact He
  iexists γA, ci, TM, E, γrn, b, γk, τ
  isplitr; · ipureintro; exact Hq
  iframe Hss Hwb Hbg Hgap Hsb Hsv Hmc Hrc Hnm Htt Hlist Hls Httl Hcf Hau Hsk

/-- **`specC` is an instance of the crash arm**, its keep weakened: raft's crash token and the snapshot directory's
come from the keep row on success (`srvKeepRow_stop`, with the stop's token for `srvBuiltRK_unkeep`). -/
theorem NewServer.specCanon_C
    (h : ∀ ρo S σ i A D mb M, NewServer.specCanon (GF := GF) (hG := hG) (.crash ρo S σ i A D mb M) false false) :
    NewServer.specC (GF := GF) (hG := hG) := by
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M
  intro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43
  have h' := h ρo S σ i A D mb M rfl rfl cfg U γ id ρ E₀ N Φs γn dir m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded as Hpre
  iapply h' $$ [Hpre]
  · isplitr; · iassumption
    iexact Hpre
  iintro !> %srv %err Hpost
  iapply HΦ
  icases Hpost with (⟨%Hl, Htok, Hct, Hsk⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %Hq,
    Hss, Hwb, Hbr, Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hlist, Hls, Hcf, Hstk, Hkr⟩)
  · iframe Hct Hsk
    ileft
    iframe Htok
    ipureintro; exact Hl
  ihave ⟨Hst, Hct, Hsk⟩ := srvKeepRow_stop (GF := GF) γ id cfg.DataDir' γrn $$ Hkr
  ihave Hbr := srvBuiltRK_unkeep (GF := GF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ [Hst Hbr]
  · iframe Hst Hbr
  iframe Hct Hsk
  iright
  iframe Htok
  isplitr; · ipureintro; exact He
  iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
  isplitr; · ipureintro; exact Hq
  iframe Hss Hwb Hbr Hsb Hsv Hmc Hrc Hnm Htt Hlist Hls Hcf Hstk

end corollaries
