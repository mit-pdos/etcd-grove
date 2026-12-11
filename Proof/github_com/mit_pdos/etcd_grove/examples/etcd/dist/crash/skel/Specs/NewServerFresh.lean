/- Lean-first (no Rocq counterpart).

**DRAFT (G2 step 1, d4 hSC M1, 2026-12-11; not built, for the lead's review).** `NewServer`'s crash-aware spec at a
first start, over the skeleton's resources (`skel/FacadeImage.lean`'s `codeFresh` after the FIX helper's handover-at-
`Start` change; row G2 of `notes/crash-dev/obligations.md`). No kit, no lend mode of `NewServer`:

* `bootstrap.specFresh` is the walk's (G1) contract, a callee spec of `NewServer.wp_proofFresh`: from the unborn stores'
  handles and the member invariant, `bootstrap(cfg)` (`bootstrap.go:52-158`) returns the record with the stores' code
  handles (`walHandleU`, `backendU`, `snapU`), the code's WAL half at `made`, and the receipt of `Create`'s index-0
  record; the walk's draft (forwarded by the lead) plus the rows marked **(G2 needs)** below;
* `NewServer.specFresh`: `NewServer(cfg)` (`server.go:296-441`) from `codeFresh`'s pieces, the run's start facts and the
  generation's fresh request/KV parts, to `MainLogger.nsStepC`'s post (`memberBuiltLK true …`), with the order
  `bootstrap` → `fresh_startNode` (`newRaftNode`, `server.go:322` → `bootstrap.go:677` `StartNode`) → the constructors
  (`NewLessor` `:344`, `mvcc.New` `:365`, `NewAuthStore` `:368`, `restoreAlarms` `:386`, each at `bootStage`, D5) →
  the transport (`:408-439`), all in the fresh cell's pre-handover arm.

What `NewServer`'s proof gets from the stores' handles is by named laws of their interfaces (the WAL and data helpers'),
listed at the end; they are hypotheses of `NewServer.wp_proofFresh`, not part of the spec. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberBuiltK

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable (R : ImgR GF)

/-- **`bootstrap(cfg)` at a first start, over the unborn stores** (G1's contract; `bootstrap.go:52-158`). The walk's draft
with what `NewServer` needs added (G2 needs):
* (G2 needs) the thread token through both posts (`NewServer`'s error post returns it, `nsStepC`);
* (G2 needs) the raft names `γ`, the id `id`, the peers' contexts `ctxs`, the directory `dir` and the budget `N` in the
  post's raft/cluster rows (`bootOkK`'s `Hraft`, `Hctx`, `Hrcd`, `Hcid`: `rnStartCfg`, `cv.ID' = id`, `γ.vs = ps`,
  `srvBootLogOk ps γ.boot`, `peersCtx pv ctxs`, `srvClusterDir bc.cl' dir`, `membership.clusterCid bc.cl' cid` with the
  `cid` of `walMetaEnc id cid`);
* (G2 needs) the link `Lk` and row `Ir` the consistent-index invariant is allocated at (`bootOkK`'s `Hcons`:
  `inv applyN (consInv γA Rw Lk)`): `NewServer` passes `srvLink γ ρ.lw`, so the contract is `∀ Lk Ir` as
  `bootContractL`'s, with `Lk.B ∗ ∀ γB, Ir γB` in its pre; or `backendU` carries no `consInv` and the data helper's law
  (`dataU.serverRows.law` below) allocates it at the caller's `Lk` after the return.
Written here with `bootRaftBuilt`/`FinPost` replaced by the `bootOkK` rows they stand for (`InvBoot.lean:366`), the
backend's, the WAL's and the snapshot directory's rows left to the handles. -/
abbrev bootstrap.specFresh (L : GooseLocalGS GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (γw γd γc γt γa γp : GName) (d0 : DA),
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ threadTok ∗ (R.FW L).isWalStoreU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γp) (R.WH L γw) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (∃ H, bootNetOk H cfg U) ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
       ⌜err = GoInterface.nil⌝ ∗ ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
          (bc : bootstrappedCluster) (bv : bootstrappedRaft) (bkl h ss : Loc) (cid : w64),
        b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
        ⌜sto.backend' = bkl ∧ bw.w' = h ∧ bs.ss' = ss⌝ ∗ transport.peerRtOk bs.prt' ∗
        bootRaftRows cfg γ id ctxs bv ∗ bootClusterRows γ id dir cid bc ∗
        (R.FD L).isDataStoreU γd ∗ (R.FD L).backendU γd bkl ∗ (R.FD L).snapU γd ss ∗ (R.FW L).walHandleU γw h ∗
        walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) ∗ snapAvailR (GF := GF) γa 0) }}

/-- **`NewServer(cfg)` at a first start** (G2; `server.go:296-441`): `codeFresh`'s pieces (after FIX: `token γs` and the
cell at `γs`), the run's start facts, the generation's request and KV parts, to `nsStepC`'s post at keep mode `true`.
The request/KV parts by kind (the lead's question):
* at the cluster's fixed names, persistent (from the start facts or the rows): `idClusterInv` (issued, cnt, wn, fs,
  gen), `idNoZero`, `srvRaftLogInv`, `srvPropMint`, `srvRdCtxInv`, `kvInv γ Γ.kv` (to `ρ.rd.kv` by `kvInv_congr`),
  `idPfxInv gen pfx` (the data handle's, R1);
* per generation, at the cluster's maps (must come from law (2) / `codeFresh`): the key's entry
  `ρ.ids.key ↪[cnt] ([], none)` of `idShare` at this generation's key, `idWaitTokAt wn key`, and the key's fact
  `idKeyFactAt fs key E₀.γs.slog` (persistent, but minted per key) with the store log's authority
  `monoListAuthOwn E₀.γs.slog 1 [[],[]]` at the same `slog` (`newServerStoreFreshA`'s): these four together;
* per generation, fresh names (allocated inside `NewServer`'s proof, nothing from law (2)): `srvAuthNamesFresh γa`, the
  lessor slot `γl`, `idShare`'s `slot`/`pend` maps, `newServerStoreFreshA`'s `st`/`cr`/`nlog`, the `cok`/`rev` maps,
  `srvReadNamesFreshNK` (cursor, applied, committed, notifier, logs, pend, `kv.hi`), `srvLateFresh`;
* `memStorRegAuth ∅`: `codeFresh`'s `ghostMapAuth γr 1 ∅` (the raft names at `reg := γr`). -/
abbrev NewServer.specFresh (L : GooseLocalGS GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (γn : NetNames GF) (Γ : DistView) (lg : Loc)
    (γw γd γc γt γa γh γp γl γs : GName) (x : CrashNames) (d : DA) (ids : IdNames) (slog : GName),
  -- `wp_proofLent`'s pure premises on the configuration, the URLs and the raft names, as there (unchanged),
  -- with `ρ.rd.raft = ⟨γ, [], 0⟩` and `ρ.ids = ids` moved inside the post's `∃ ρ`
  NewServerFresh.pure cfg U γ id ctxs dir γn →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      isFeatureGate cfg.ServerFeatureGate' ∗ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      zapLoggerOk cfg.Logger' ∗ ⌜cfg.Logger' = lg⌝ ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗
      -- `codeFresh`'s pieces (FIX's shape)
      (R.FW L).isWalStoreU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γp) (R.WH L γw) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d ∗
      freshCell R L γw γd γa γh γp γl γs ∗ token (GF := GF) γh ∗ token (GF := GF) γs ∗
      nodeVacantA R.cl R.id x ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ R.rows L ∗
      ⌜R.cl = γ.cl ∧ R.id = id⌝ ∗
      -- the cluster's persistent facts
      nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ srvTermPos γ.cl ∗ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
      idClusterInv ids.issued ids.cnt ids.wn ids.fs ids.gen srvFloorFacts ∗ idNoZero ids ∗
      srvPropMint ⟨γ, [], W64 0⟩ ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ ids.issued ∗ kvInv ⟨γ, [], W64 0⟩ Γ.kv ∗
      netHttpOk γn id ∗
      -- the generation's parts at the cluster's maps (law (2))
      ids.key ↪[ids.cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗ idWaitTokAt ids.wn ids.key ∗
      idKeyFactAt ids.fs ids.key slog ∗ monoListAuthOwn slog 1 ([[], []] : mvcc.Log) ∗
      ⌜storage.diskOk ∧ storage.openMmapOk cfg ∧ apply.backendUnderQuota⌝ ∗ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err);
      (⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl' : GName),
          ⌜kvCongr ρ.rd.kv Γ.kv ∧ ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ E₀.γs.slog = slog⌝ ∗
          memberBuiltLK true srv ρ E₀ lg γn id (2 ^ 48 - 1) false .none γl') }}

/-! ## The handles' laws `NewServer.wp_proofFresh` takes (asked of the WAL and data helpers; names proposed)

* `walU.serverRows.law` (WAL): `walHandleU γw h ⊢ ∃ hw : WalH GF, ⌜hw.w = h⌝ ∗` the open WAL's server rows
  (`walMetaIs hw id cid`, `walPurgeRight hw`, `∃ qp, walAreaHeld hw.toWalA qp`, the storage reads `NewStorage` takes) `∗
  walHistLendU γw hw`.
* `walU.histLend.law` (WAL; StartNode's allocation, inside `newRaftNode`'s `raftStatusMu.Lock()` step,
  `bootstrap.go:656`): `walHistLendU γw hw ={E, E ∖ ↑W.N}=∗ ▷ walHistH hw [] true ∗ (▷ rnDurInvK γr id νk hw ={E ∖ ↑W.N, E}=∗
  True)`: the empty history leaves the unborn store for raft's durability, the store keeping its files and
  `walAbsU ½` (its crash reads the files only). If the store's crash law does not need `walHistH`, the simpler
  `walHandleU γw h ⊢ … ∗ walHistH hw [] true` (no lend) suffices, provided the plain `Save`'s file rights stay in the store
  (pre-handover no `Save`; the store's `made md [] 0` crash claim depends on it).
* `dataU.serverRows.law` (data): `isDataStoreU γd ∗ backendU γd bkl ∗ snapU γd ss ={⊤}=∗` `bootOkK`'s backend rows at the
  crash tag `some i0` and the caller's `Lk`/`Ir` (`Hbk` `bkl ↦ bk`, `Hci`, `HisCI`, `HbtEnd`, `Hcons`, `Hbh`, `Hthr`,
  `Happ`, `Hown`, `Hrt`, `HmetaB`, `HγB`, `HmetaSnap`, `Hbe`, `HhkAt`, `Hnew` (`newPostKM … (bootLeft N) … (some i0)`),
  `Hm0`, `HD`, `Hlate`, `HDr`, `HmEmpty`, `Hpath`, `Hbfile`, `HrDirs`), `snap.isSnapshotter ss (snapDirOf cfg.DataDir')`,
  `idPfxInv gen pfx` (R1), `snapDir_init`'s inputs (`snapDirOwn`, `snapFreeAll`, `ghostMapAuth γd 1 ∅`), the
  constructors' `bootStage` certificate (D5: every commit of `NewLessor`, `mvcc.New`, the auth backend and the alarm
  store at ci 0 is a boot stage), and `isDataStoreU γd` back.
-/

end specs

end Skel
end etcd_dist
end EtcdGrove
end Perennial
