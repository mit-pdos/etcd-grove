/- Lean-first (no Rocq counterpart).

**`NewServer` at a first start, over the skeleton's resources** (G2, d4 hSC M1, 2026-12-11; row G2 of
`notes/crash-dev/obligations.md`; the lead's design v2: no kit, no lent mode of `NewServer`; the handover at
`EtcdServer.Start`, so all of `NewServer` runs in the fresh cell's pre-handover arm). Spec tier: statements only.

* `bootstrap.specFresh` (the walk's, G1, `skel/Specs/BootFreshRows.lean`) is a callee spec of `NewServer.wp_proofFresh`;
  with the stores' laws (`dataU.serverRows.law`, `walU.serverRows.law`, `walU.histLend.law`) its post gives `bootOkK`'s rows
  at the backend open's crash tag.
* `NewServer.specFresh`: `NewServer(cfg)` (`server.go:296-441`) from `codeFresh`'s pieces, the run's start facts and
  the generation's request/KV parts (as `NewServer`'s first-start specs take them, at the request names `ρ`), to
  `MainLogger.nsStepC`'s post at keep mode `true` (`memberBuiltLK true …`), so that law (4) at `.fresh` is a wrapper.
  The order: `bootstrap` → `newRaftNode` (`server.go:322` → `bootstrap.go:677` `StartNode`, served from the
  pre-handover arm by `fresh_startNode` and raft's lend, `CodeR` lend-shaped) → the constructors (`NewLessor` `:344`,
  `mvcc.New` `:365`, `NewAuthStore` `:368`, `restoreAlarms` `:386`; at ci 0 no constructor writes the stored index
  or a ConfState: the hooks skip index 0, `schema/cindex.go:101-105`, `:83-86`, and no `SetConfState` runs before the
  first apply, `storage/hooks.go:45-53`) → the transport (`:408-439`).

DRAFT: not built yet. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberBuiltK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable (R : ImgR GF)

/-- **`NewServer(cfg)` at a first start** (G2; see the file header): `NewServer`'s first-start precondition at the
request names `ρ` (as `NewServer.wp_proofLent`'s, `NewServerLent.lean`, its kit's rows replaced by `codeFresh`'s
pieces in the FIX helper's shape: the unborn stores, the member invariant, the boot thread's share, the fresh cell
with the code's tokens `γh`, `γs`, the armed vacancy, the registry, the rows), to `nsStepC`'s post at keep mode
`true` (`memberBuiltLK true … (2 ^ 48 - 1) false m γl`). -/
abbrev NewServer.specFresh [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (L : GooseLocalGS GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF) (dir : w64 → List GoString)
    (γsd : GName) (m : lease.Mode) (γl : GName) (γa : auth.AuthNames)
    (γw γd γc γt γma γh γp γcl γs : GName) (x : CrashNames) (d : DA),
    ρ.rd.raft = ⟨γ, [], W64 0⟩ →
    γ.rule = srvRule (W64 0) γ.boot →
    (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
    ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
    ρ.rd.kv.log0 = [[], []] →
    mvcc.batchLimitOk cfg.CompactionBatchLimit' →
    v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
    v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
    E₀.Nx = srvApi.kvNx ρ.rd →
    threadBound GF ≤ backend.rdPoolN →
    receiptBound GF ≤ 2 ^ 48 →
    γ.boot.length ≤ 2 ^ 60 →
    ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
    (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
    netDirOk dir →
    peerURLsDir dir id U.peer →
    etcdURLsFit U.peer → etcdURLsFit U.client →
    raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
    cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
    lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
    bootCfgOk cfg → bootCfgFresh cfg U → (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit →
    R.cl = γ.cl → R.id = id →
    letI : MemStorReg GF := ⟨γ.reg⟩
    {{ "Hγa" ∷ srvAuthNamesFresh γa ∗
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- `codeFresh`'s pieces (FIX's shape)
        "Hws" ∷ (R.FW L).isWalStoreU γw ∗ "Hds" ∷ (R.FD L).isDataStoreU γd ∗
        "#Hmi" ∷ memberInvU R.K (RHf R L γp) (R.WH L γw) R.cl R.id γw γd γc γt γma ∗
        "Hbpre" ∷ bootPreU γd γc d ∗
        -- (FIX: the cell gains the start token `γs`; until it lands, the cell at `d4-skel`'s arity)
        "#Hcell" ∷ freshCell R L γw γd γma γh γp γcl ∗ "Hth" ∷ token (GF := GF) γh ∗
        "Hts" ∷ token (GF := GF) γs ∗
        "#Hrows" ∷ R.rows L ∗
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id x) ∗
        -- the request/KV parts at `ρ` (`NewServer`'s)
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
        "Hlw" ∷ srvLateFresh ρ ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γsd⌝ ∗
        "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
        (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          memberBuiltLK true srv ρ E₀ cfg.Logger' γn id (2 ^ 48 - 1) false m γl) }}

end specs

end Skel
end etcd_dist
end EtcdGrove
end Perennial
