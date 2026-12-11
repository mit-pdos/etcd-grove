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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootFreshRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt

@[expose] public section

set_option linter.unusedVariables false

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
  -- `L` is a local instance (a class): shadowed by the heap's local state, so the triple is at `atCtx L`
  letI : GooseLocalGS GF := atCtx L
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
    -- (G1's contract) the walk's premises, and `bootstrap`'s computed names are the server's
    R.cfgOk cfg → R.dataNamesOk γ.cl (2 ^ 48 - 1) γn.N.img γsd → bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
    dir = bootGo.dir U cfg.InitialClusterToken' →
    memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
    letI : MemStorReg GF := ⟨γ.reg⟩
    {{ "Hγa" ∷ srvAuthNamesFresh γa ∗
        "#Hbnet" ∷ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- `codeFresh`'s pieces (FIX's shape)
        "Hws" ∷ (R.FW L).walProbeU γw ∗ "Hds" ∷ (R.FD L).isDataStoreU γd ∗
        "#Hmi" ∷ memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) R.cl R.id γw γd γc γt γma ∗
        "Hbpre" ∷ bootPreU γd γc d ∗
                "#Hcell" ∷ freshCell R L γw γd γma γh γp γcl γs ∗ "Hth" ∷ token (GF := GF) γh ∗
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

/-! ## The laws `NewServer.wp_proofFreshCore` takes, at any heap (the core is generic in it, as `wp_proofLent`) -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable (R : ImgR GF)

/-- (G1 + D + C, linked) **`bootstrap(cfg)` at a first start, its rows assembled** (the seam of the port): the walk's
contract (`bootstrap.specFresh`, `skel/Specs/BootFreshRows.lean`) with the data store's `dataU.serverRows.law` and the WAL
store's `walU.serverRows.law` applied to its post, at the caller's link `Lk` and row `Ir`: `bootOkK`'s rows at the
backend open's crash tag `some i0` and the created WAL `h`, the WAL's lend `(R.FW L).walHistLendU γw h` (`walHistLendU`), the data store
back, the code's WAL half at `made`, and receipt 0. Proof-internal: no statement law (4) exposes names it. -/
abbrev bootFreshK.law (L : GooseLocalGS GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (img : w64 → backend.Data → IProp GF) (γsd : GName)
    (γw γd γc γt γa γp γs : GName) (d0 : DA),
  R.cfgOk cfg → R.dataNamesOk γ.cl N img γsd → bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
  dir = bootGo.dir U cfg.InitialClusterToken' →
  -- (`bootOkK_of_partsF`'s) the bootstrap log's members the initial cluster's, and the walk's post gives the initial cluster accepted (`membersOk`)
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf (G := hG.goose_globalGS) R L γw γp γs) (R.WH L γw) (R.U L γw) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      ((⌜err ≠ GoInterface.nil⌝) ∨
       ⌜err = GoInterface.nil⌝ ∗
       -- (WAL r3) the WAL's rows need the generation's `notCrashed` (the store opens its invariant): the caller's next
       -- program step supplies it (`wp_notCrashed_acc`)
       (notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
       ∃ (i0 : Fs.Ino) (h : WalH GF) (cid : w64),
        bootOkKP cfg γ id ctxs N dir b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
        (R.FW L).walHistLendU γw h ∗ (R.FD L).isDataStoreO γd ∗
        -- (L6, L7: the vacuity audit) the WAL handle's handover part and the backend handle, for the handover at `Start`
        (∃ hl bkl : Loc, (R.FW L).walHandleHoU γw hl ∗ (R.FD L).backendHoU γd bkl Lk Ir cfg) ∗
        walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) ∗ snapAvailR (GF := GF) γa 0 ∗
        -- (F-B2, revised) the snapshot directory's open handle, allocated by the data store at the realization's image
        -- predicate `img` (the network's) and its own removal counter `γrm`, with half the counter's authority (F-B2 (ii):
        -- the store keeps the other half until the handover at `Start`)
        ∃ γrm : GName, □ snapDirInvH (config.snapDirOf cfg.DataDir') γsd img (snapRmM γrm) ∗
          monoNatAuthOwn γrm (1 : Qp).half 0)) }}

/-- (E9, FIX; item 5, accepted) **`StartNode`'s lend from the pre-handover arm** (`bootstrap.go:654-656`, raft `node.go:271`):
the member invariant, the fresh cell with the code's tokens, receipt 0 and the WAL's lend give raft's lend, and the code's handover token back (`fresh_startNode`'s)
(`rnFreshLendK`, `newRaftNode.spec`'s crash-aware `ln = some _`) at the vacancy's arm `x`: raft's state read in place
and moved into raft's durability at the allocation, the WAL's empty history with it (`fresh_startNode` with `raftStart`,
`CodeR L .fresh` lend-shaped). Its take-back `Qa` is the keep's (`RH`/`PreR`'s invariant). -/
abbrev codeR_lend.law (L : GooseLocalGS GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (γ : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (γw γd γc γt γa γh γp γcl γs : GName),
    R.cl = γ.cl → R.id = id →
    ⊢ memberInvU R.K (RHf (G := hG.goose_globalGS) R L γw γp γs) (R.WH L γw) (R.U L γw) R.cl R.id γw γd γc γt γa -∗
      freshCell (G := hG.goose_globalGS) R L γw γd γa γh γp γcl γs -∗ token (GF := GF) γh -∗ token (GF := GF) γs -∗
      snapAvailR (GF := GF) γa 0 -∗ (R.FW L).walHistLendU γw h ={⊤}=∗
      ∃ (Qr : IProp GF) (Qa : WalNamesK GF → IProp GF),
        rnFreshLendK γ id h x (fun _ => iprop(True)) Qr Qa ∗ token (GF := GF) γh

/-- (D, the data helper's; G2 item 4, with the lead's B1/B2/F-B2/F-Lk rulings) **The server's rows of the open backend
after `Finalize`** (`bootstrap.go:302-345`, `:584-599`, `:63-70`): from the data store's code side after the walk
(`isDataStoreU`, `backendU`, `finU`, `snapU`), `bootOkK`'s backend rows at the crash tag `some i0` (`bootOkK_of_partsF`'s
inputs, `robust/BootFirstG.lean:196`: the record's field read-only `bkl ↦□ bk` (the store keeps it), `bootBackendRows` with code's share of the path's claim,
`newPostKM … (some i0)` over `Finalize`'s data, code's share `dataHalfKA`, D30 route (A)), the snapshot directory's open handle at the
realization's image predicate `img` and the store's removal counter `γrm` with half its authority (F-B2, revised: the
other half stays with the store until the handover at `Start`), and the backend's handover part `backendHoU` in place of `backendU` (L7; the open token `bOpen γB 1` goes to `Hnew`).
`Lk`/`Ir` are the open's (F-Lk: `backendU`/`finU` indexed by them, batch 3 item 8). -/
abbrev dataU.serverRows.law (L : GooseLocalGS GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (N : Nat) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (img : w64 → backend.Data → IProp GF) (γsd γd : GName) (bkl be ss : Loc),
    R.cfgOk cfg → R.dataNamesOk cl N img γsd →
    ⊢ (R.FD L).isDataStoreO γd -∗ (R.FD L).backendU γd bkl Lk Ir cfg true -∗ (R.FD L).finU γd bkl be Lk Ir cfg -∗
      (R.FD L).snapU γd ss ={⊤}=∗
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino),
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRows cfg bk γA cil d cl (Lk := Lk)
          (Hp := iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be (bootGo.withMemBkts D)
          (some i0) ∗
        dataHalfKA cfg.DataDir' ∗
        (∃ γrm : GName, □ snapDirInvH (config.snapDirOf cfg.DataDir') γsd img (snapRmM γrm) ∗
          monoNatAuthOwn γrm (1 : Qp).half 0) ∗
        (R.FD L).isDataStoreO γd ∗ (R.FD L).backendHoU γd bkl Lk Ir cfg

/-- (C, the WAL helper's; G2 item 4, L6) **The server's rows of the created WAL** (`bootstrapNewWAL`, `wal.go:102-283`):
from the WAL store's handle at the created WAL `w` (and the code's half of the store's abstract state, which pins its
metadata) and the generation's `notCrashed` (given back: the store opens its invariant to tie the handle's metadata to
`walAbsU`, WAL r3), the open WAL's server rows (`wal.bootOkL` at the WAL's names `h`, the area's share), the empty history's lend
to raft's durability (`walHistLendU`, one-shot) and the handle's handover part (`walHandleHoU`, for `Start`). -/
abbrev walU.serverRows.law (L : GooseLocalGS GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) (γw : GName) (w : Loc),
    R.cfgOk cfg →
    ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ (R.FW L).walHandleU γw w -∗
      walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ h : WalH GF, wal.bootOkL cfg id cid w h ∗ walAreaHeld h.toWalA 1 ∗ (R.FW L).walHistLendU γw h ∗
        (R.FW L).walHandleHoU γw w ∗ walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0)

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial
