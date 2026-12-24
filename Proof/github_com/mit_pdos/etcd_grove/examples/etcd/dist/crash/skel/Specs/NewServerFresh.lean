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

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite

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

end specs

/-! ## The laws `NewServer.wp_proofFreshCore` takes, at any heap (the core is generic in it, as `wp_proofLent`) -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable (R : ImgR GF)

/-- The evidence returned by a backend open and consumed once, at fresh handover.
The selected instance closes over the apply names chosen by the open. -/
abbrev FreshBackendHo (GF : BundledGFunctors) :=
  GooseLocalGS GF → GName → Loc → TLink GF → (backend.BNames → IProp GF) →
    go_etcd_io.etcd.server.v3.config.ServerConfig → backend.BNames → Fs.Ino → IProp GF

/-- **`NewServer(cfg)` at a first start, the core's triple** (G2; `NewServer.wp_proofFreshCore`'s conclusion, verbatim,
`NewServerFreshCore.lean`, at its seam and lend laws): from `codeFresh`'s pieces, the run's request/KV parts at `ρ`
and the start's facts, `NewServer(cfg)` (`server.go:296-441`) fails with the thread token, or builds the crash-aware
member's rows (`builtCF`'s) with the fresh keep's handover inputs (the code's handover token, receipt 0, the WAL handle's
and backend's handover parts, the code's WAL half at `Create`'s commit, the opened data store), which the handover at the
end of `NewServer` takes (`fresh_handover`; until 2026-12-12 `Start` took them, as the facade row's Start kit, and the
boot-only realization's law (4), `NewServerFreshLaw4.lean`, deleted then, took this triple).
`NewServerFreshCoreLinked.lean` proves it. -/
abbrev NewServer.specFreshK (SdL : GooseLocalGS GF → GName → w64 → IProp GF)
    (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF) (L : GooseLocalGS GF)
    (qo : Option Qp := none)
    (Ho : ApplyNames → FreshBackendHo GF := fun _ L => (R.FD L).backendHoU)
    -- (2026-12-14, #92 7694885888, 7698274624; ledger) CI, lock (indexed by cluster and `lw`), hook, meta-snapshot, and boot-cursor binder
    (TMs : Cluster → GName → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun cl _ => @metaTMR _ _ _ _ _ cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (CIP : Cluster → GName → GName → ApplyNames → GName → GName → w64 → w64 → w64 → IProp GF :=
      fun cl _ _ _ => srvCIP cl)
    (MSo : Option (Cluster → ApplyNames → IProp GF) := none)
    (SelG : (GName → IProp GF) → IProp GF := fun k => k 0) : Prop :=
    -- (G2) `L` is a local instance (its type is a class): the heap's local state shadows it, so that the triple is at
    -- `hG`'s, not at `L`
    letI : GooseLocalGS GF := hG.goose_localGS
    -- (CS-6, 2026-12-02) `NewServer.specGAtA` with the keep-mode built part and the partial keep row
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
      -- (G2) the skeleton's names: the unborn stores, the member invariant's, the fresh cell's and the code's tokens,
      -- the vacancy's arm, the boot share's data state
      (γw γds γc γmt γma γh γp γcl γst γil : GName) (x : CrashNames) (dd0 : Perennial.EtcdGrove.etcd_dist.Skel.DA)
      -- (W02, ledger 2026-12-12 "the fresh keep's handover at NewServer's last step") what the handover gives
      (Ko : ApplyNames → backend.BNames → Fs.Ino → IProp GF)
      -- (I-S, I-W; W45 Addendum 7, P1.b′) the server's own-snapshot hook (`RNNames.sdo`, `newRaftNode`'s `sdO`), the
      -- caller's: the seam's `K.Sd` at the floor the data store pinned
      (Sd : w64 → IProp GF)
      -- (I-S, I-W; WAL lead 17, ledger "W02's `hWh`: P1 fails …", A) the floor the data store pinned: `Sd` is the lend's
      -- hook at it, and raft's lend's receipt `Rc` names it (the fresh keep's handover reads the WAL store's records at it)
      (γf : GName),
    Sd = SdL L γf →
    ρ.rd.raft = ⟨γ, [], W64 0⟩ →
    γ.rule = srvRule (W64 0) γ.boot →
    (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
    ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
    ρ.rd.kv.log0 = [[], []] →
    -- (D67 lead 12; stage 1, auth off, as `NewServer.specRCore`) the boot's meta-read mode `!au = true`
    ρ.rd.kv.au = false →
    -- (I-L; G1, D67 leads 18-19) no lease grant in the cluster (theorem A's `lmOf d = .none`): the store's lease deletes
    -- keep the installed `srvPr` (`srvPr_rbUpdAll_noGrant`)
    ρ.rd.kv.lg = false →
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
    bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
    R.cl = γ.cl → R.id = id →
    R.cfgOk cfg → R.dataNamesOk L γ.cl N γn.N.img γd → Perennial.EtcdGrove.etcd_dist.Skel.bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
    dir = bootGo.dir U cfg.InitialClusterToken' →
    memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
    letI : MemStorReg GF := ⟨γ.reg⟩
    {{ "#Hbnet" ∷ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ -- (#50 F7 S2, P-A1; no-mode N3 m5a: every server) `γa`'s fresh authorities (`srvAuthNamesFresh`)
        "Hγa" ∷ srvAuthNamesFresh γa ∗
        -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        -- (G2) `codeFresh`'s pieces (the unborn stores, the member invariant, the boot share, the fresh cell, the code's tokens)
        "Hws" ∷ (R.FW L).walProbeU γw ∗ "Hds" ∷ (R.FD L).isDataStoreU γds ∗
        "#Hmi" ∷ Perennial.EtcdGrove.etcd_dist.Skel.memberInvU R.K
          (Perennial.EtcdGrove.etcd_dist.Skel.RHf (G := hG.goose_globalGS) R L γw γp γst) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γds) R.cl R.id γw γds γc γmt γma ∗
        "Hbpre" ∷ Perennial.EtcdGrove.etcd_dist.Skel.bootPreU γds γc dd0 ∗
        "#Hcell" ∷ Perennial.EtcdGrove.etcd_dist.Skel.freshCell (G := hG.goose_globalGS) R L γw γds γma γh γp γcl γst ∗
        "Hth" ∷ token (GF := GF) γh ∗ "Hts" ∷ token (GF := GF) γst ∗
        -- (W02, ledger 2026-12-12) the fresh keep's handover (`fresh_handover`), run at `NewServer`'s last step, where
        -- `notCrashed` is available: from the code's handover token, receipt 0, the WAL handle's and the backend's
        -- handover parts and the opened data store; (WAL lead 11, 2026-12-13) two credits (the handover opens the member
        -- invariant and raft's lender) and the refutation of the WAL's unlent evidence (from raft's lend's take-back `Qa`)
        "Hho" ∷ (£ 1 -∗ £ 1 -∗ □ (R.U L γw -∗ False) -∗ □ Rc L γw γf -∗
          token (GF := GF) γh -∗ Perennial.EtcdGrove.etcd_dist.Skel.snapAvailR (GF := GF) γma 0 -∗
          ∀ (γA : ApplyNames) (γB : backend.BNames) (i0 : Fs.Ino), ⌜γA.rd = true⌝ -∗
          (∃ hl bkl : Loc, (R.FW L).walHandleHoU γw hl ∗
            Ho γA L γds bkl (writerLink (srvLink γ ρ.lw) ρ.rd ρ.rd.raft.raft.boot.length γil) (fun _ => iprop(True)) cfg γB i0) -∗
          -- (ruling (C), WAL lead 6, 2026-12-13: until then the code's WAL half, which raft's lend now takes,
          -- `codeR_lend.law`)
          (R.FD L).isDataStoreO γds -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
          notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Ko γA γB i0) ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- (d4-hsc core) raft's boot token and the vacancy armed at the kit's arm (`compK` `.fresh`'s); raft's durable
        -- state and the WAL's history are lent (`rnFreshLendK`), made from `bootstrap`'s extra post
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id x) ∗
        "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
        "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
        "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
        "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
        "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
        "Hids" ∷ idShare ρ.ids ∗
        "Hwtok" ∷ idWaitTok ρ.ids ∗
        -- (pg14) the registration right (`NewServer.specGAtA`'s `"Hsp"`; registered at step 4)
        "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
        "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
        "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
        "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
        "Hlw" ∷ srvLateFresh ρ ∗
        "HilFlag" ∷ dghostVar γil (DFrac.own 1) false ∗
        "#HilOpen" ∷ (R.FD L).openLinkU (writerLink (srvLink γ ρ.lw) ρ.rd ρ.rd.raft.raft.boot.length γil)
          ρ.rd ρ.rd.raft.raft.boot.length ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        "#Hcodec" ∷ encoding.json.codecDirect ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
        -- (I-S, I-W; ledger "the fresh core starts raft at the seam's snapshot hook") the received-snapshot row at the
        -- seam's hook `Sd` (`NodeStartSpec`'s `#Hsdr`, `seamRecvRow`), from receipt 0 and the opened data store, which
        -- it gives back
        "#Hsdr" ∷ □ (Perennial.EtcdGrove.etcd_dist.Skel.snapAvailR (GF := GF) γma 0 -∗ (R.FD L).isDataStoreO γds -∗
          (R.FD L).isDataStoreO γds ∗
          □ (∀ j : w64, □ (∀ γd' : GName, ⌜γ.snapLoc id = some γd'⌝ -∗ snapSaved γd' j) -∗
            £ 1 -∗ |NC={⊤}=> □ Sd j)) ∗
        "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); (
        (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
            (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (i0 : Fs.Ino) (h : WalH GF) (d : mvcc.KBReal),
            ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
              γrn.wal.h = h ∧ γrn.walK.x = x ∧ E.BkTie = srvBkTie d⌝ ∗
            srvCfgFieldAddr srv go!"DataDir" ↦□ cfg.DataDir' ∗
            -- (W02, ledger 2026-12-12) what the fresh keep's handover `Hho` gave at the last step
            Ko γA d.γB i0 ∗
            -- (I-W, I-R; WAL lead 23, ledger "W02's `freshSeam.law`: the node's WAL rows carried from the give") the
            -- node's own WAL rows, from raft's lend's take-back at the started node's deposit and lent WAL
            □ Rn L γw γf γrn.walK h ∗
            srvServeStock srv E ∗
            srvWatchBuilt srv E ∗
            -- (P0) the floor the store pins; the snapshot rows at the store's removal facts there
            (∃ γf : GName, (R.FD L).pinF γds γf ∗ dghostVar γil DFrac.discard true ∗
            SelG (fun gBoot =>
              Perennial.EtcdGrove.etcd_dist.Skel.srvBuiltGF (some i0) ((R.FD L).Rm γds γf) srv γA ci TM E ρ ρ.rd (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true)
                γrn b (W64 0)
                (W64 0) bootKVOn N Sd (Lk := (writerLink (srvLink γ ρ.lw) ρ.rd ρ.rd.raft.raft.boot.length γil))
                (PrW := srvPr ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (qo := qo)
                (TMs := TMs ρ.rd.raft.raft.cl ρ.lw) (HkS := HkS) (CIP := CIP ρ.rd.raft.raft.cl gBoot ρ.lw γA)
                (MS := srvMetaSnapOpt ρ.rd.raft.raft.cl γA MSo))) ∗
            srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
            srvServeBuilt srv E cfg ∗
            srvSVRes srv E ∗
            srvMonitorCfg srv cfg ∗
            -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
            srvCorruptRaw srv E dir ∗
            srvReadyCloser srv E ∗
            srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
            srvServeSlots γn τ ∗
            lease.srvInv srv E m ∗
            leaseTTLRowR srv γ.vs ∗
            srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
            □ srvAuthStoreOn srv E.authMode E.RD ∗
            srvStop.keepL srv cfg E γrn γk (Perennial.EtcdGrove.etcd_dist.Skel.dataHalfKA cfg.DataDir')) }}

/-- (G1 + D + C, linked) **`bootstrap(cfg)` at a first start, its rows assembled** (the seam of the port): the walk's
contract (`bootstrap.specFresh`, `skel/Specs/BootFreshRows.lean`) with the data store's `dataU.serverRows.law` and the WAL
store's `walU.serverRows.law` applied to its post, at the caller's link `Lk` and row `Ir`: `bootOkK`'s rows at the
backend open's crash tag `some i0` and the created WAL `h`, the WAL's lend `(R.FW L).walHistLendU γw h` (`walHistLendU`), the data store
back, the code's WAL half at `made`, and receipt 0. Proof-internal: no statement law (4) exposes names it. -/
abbrev bootFreshK.law (L : GooseLocalGS GF)
    -- (I-R; D67 lead 12) the boot's meta-read mode (the core's `!au`; theorem A's first start: `true`)
    (rd : Bool := false) (qo : Option Qp := none)
    (Ho : ApplyNames → FreshBackendHo GF := fun _ L => (R.FD L).backendHoU)
    -- (2026-12-14, #92 7694885888, 7698274624; ledger) lock (indexed by cluster and `lw`), CI, meta-snapshot, and boot-cursor binder
    (TMs : Cluster → GName → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun cl _ => @metaTMR _ _ _ _ _ cl)
    (CIP : Cluster → GName → GName → ApplyNames → GName → GName → w64 → w64 → w64 → IProp GF :=
      fun cl _ _ _ => srvCIP cl)
    (MSo : Option (Cluster → ApplyNames → IProp GF) := none)
    (SelG : (GName → IProp GF) → IProp GF := fun k => k 0) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (Lk : TLink GF)
    -- (I-B, I-L; D67 lead 16) the read names and window the open's batch-lock resource `srvPr` is at
    (γr : ReadNames) (k0 : Nat)
    (Ir : backend.BNames → IProp GF) (img : w64 → backend.Data → IProp GF) (γsd : GName)
    (γw γd γc γt γa γp γs : GName) (d0 : DA),
  R.cfgOk cfg → R.dataNamesOk L γ.cl N img γsd → R.cl = γ.cl → bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
  dir = bootGo.dir U cfg.InitialClusterToken' →
  -- (`bootOkK_of_partsF`'s) the bootstrap log's members the initial cluster's, and the walk's post gives the initial cluster accepted (`membersOk`)
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  -- (I-L; W02 fresh walk, ledger "`bootFreshK.law` names the writer link"; #92 7698274624) the caller's link is the
  -- server's writer link at `(lw, γl)`: curried so `lw : GName` is bound at Type level for `TMs γ.cl lw` in `bootOkKP`
  -- and `srvAlarmK`
  ∀ (lw γl : GName), Lk = writerLink (srvLink γr.raft.raft lw) γr k0 γl →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf (G := hG.goose_globalGS) R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (R.FD L).openLinkU Lk γr k0 ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      ((⌜err ≠ GoInterface.nil⌝) ∨
       ⌜err = GoInterface.nil⌝ ∗
       -- (WAL r3) the WAL's rows need the generation's `notCrashed` (the store opens its invariant): the caller's next
       -- program step supplies it (`wp_notCrashed_acc`)
       (notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
       ∃ (i0 : Fs.Ino) (h : WalH GF) (cid : w64) (γB : backend.BNames),
        SelG (fun gBoot =>
          bootOkKP cfg γ id ctxs N dir b (some i0) γB (q := qo.getD (1 : Qp).half) (Lk := Lk) (Ir := Ir) (hw := some h) (rd := rd)
            (Pr := fun γA => srvPr γr k0 γA.ph.ls)
            -- (I-L, I-B; D67 lead 23, ledger) the open's hook certificate and its alarm observation, which gives the
            -- backend handle's handover part (`dataU.serverRows.law`'s)
            (X := fun γA d Hk => iprop(srvHkRow γA d.P γr k0 Hk ∗ ∃ bkl : Loc,
              srvAlarmK γA d (batchLockInv γA (TMs γ.cl lw γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True)))) γr k0
                (Ho γA L γd bkl Lk Ir cfg d.γB i0)))
            (CIP := CIP γ.cl gBoot lw) (TM := TMs γ.cl lw)
            (MSo := match MSo with | none => none | some MS => some (MS γ.cl))) ∗
        (R.FW L).walHistLendU γw h ∗ (R.FD L).isDataStoreO γd ∗
        -- (L6, L7: the vacuity audit) the WAL handle's handover part and the backend handle, for the handover at `Start`
        -- (D67 lead 23) the backend handle's part is `bootOkKP`'s row `X`, after the alarm observation
        (∃ hl : Loc, (R.FW L).walHandleHoU γw hl) ∗
        walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) ∗ snapAvailR (GF := GF) γa 0 ∗
        -- (F-B2, revised; P0) the snapshot directory's open handle, allocated by the data store at the realization's image
        -- predicate `img` (the network's), at the store's removal facts at the floor its names pin (one invariant)
        ∃ γf : GName, (R.FD L).pinF γd γf ∗
          □ snapDirInvH (config.snapDirOf cfg.DataDir') γsd img ((R.FD L).Rm γd γf))) }}

/-- (E9, FIX; item 5, accepted) **`StartNode`'s lend from the pre-handover arm** (`bootstrap.go:654-656`, raft `node.go:271`):
the member invariant, the fresh cell with the code's tokens, receipt 0 and the WAL's lend give raft's lend, and the code's handover token back (`fresh_startNode`'s)
(`rnFreshLendK`, `newRaftNode.spec`'s crash-aware `ln = some _`) at the vacancy's arm `x`: raft's state read in place
and moved into raft's durability at the allocation, the WAL's empty history with it (`fresh_startNode` with `raftStart`,
`CodeR L .fresh` lend-shaped). Its take-back `Qa` is the keep's (`RH`/`PreR`'s invariant). (Ruling (C), WAL lead 6,
2026-12-13) It takes the code's half of the WAL's abstract state (which leaves the handover `Hho`): the lend gives raft both
halves, and raft's durability is allocated handed (`rnFreshAllocK_holds`). (WAL lead 11, 2026-12-13; ledger "The
fresh handover reads the keep from raft's lender") It takes and returns the vacancy at the lend's arm `x` and
`notCrashed`, with one credit (ruling 1: so the realization's lender is at the arm of the node's crash token the mark holds,
`nodeVacantA_crashTok_agree`), takes the cluster, and returns the persistent refutation of the WAL's unlent evidence
from the take-back `Qa` (for the fresh handover, which then refutes the member invariant's unstarted raft part). (WAL
lead 17, 2026-12-13; ledger "W02's `hWh`: P1 fails …", A) The lend is at the floor `γf` the data store pinned, at the
realization's hook `SdL L γf`, and the take-back also gives the realization's persistent receipt `Rc L γw γf` (the WAL
store's records at `γf`, set at the give), which the fresh keep's handover takes (`ImgR.walHandover.spec`). (WAL lead 23,
ledger "W02's `freshSeam.law`: the node's WAL rows carried from the give") The take-back also gives the realization's
node rows `Rn L γw γf νk h` at the deposit `νk` and the lent WAL `h` (the core keeps them at the started node, for
`freshSeamW.law`). -/
abbrev codeR_lend.law (SdL : GooseLocalGS GF → GName → w64 → IProp GF)
    (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF) (L : GooseLocalGS GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (γ : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (γw γd γc γt γa γh γp γcl γs : GName)
    -- (I-S, I-W; ledger "the fresh core starts raft at the seam's snapshot hook"; WAL lead 17, ledger "W02's `hWh`: P1
    -- fails …", A) the floor the data store pinned: the durability's snapshot hook is the realization's `SdL L γf`
    (γf : GName)
    -- (I-W; ruling (C), WAL lead 6, 2026-12-13) the cluster id of the code's half of the WAL's abstract state
    (cid : w64)
    -- (WAL lead 57; codex-1 #92 7679218227) the data names the core opened at (`Hdn0`) and the node's snapshot location
    -- at them (`Hsloc`), which the realization's mark keeps for the fresh crash's conversions
    (N : Nat) (img : w64 → backend.Data → IProp GF) (γsd : GName),
    R.cl = γ.cl → R.id = id → R.dataNamesOk L γ.cl N img γsd → γ.snapLoc id = some γsd →
    ⊢ memberInvU R.K (RHf (G := hG.goose_globalGS) R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa -∗
      freshCell (G := hG.goose_globalGS) R L γw γd γa γh γp γcl γs -∗ token (GF := GF) γh -∗ token (GF := GF) γs -∗
      snapAvailR (GF := GF) γa 0 -∗ (R.FW L).walHistLendU γw h -∗
      -- (ruling (C)) the code's half of the WAL's abstract state: the lend allocates raft's durability handed
      walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) -∗
      isCluster (GF := GF) γ.cl srvClusterN -∗ nodeVacantA γ.cl id x -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ £ 1 ={⊤}=∗
      ∃ (Qr : IProp GF) (Qa : WalNamesK GF → IProp GF),
        rnFreshLendK γ id h x (SdL L γf) Qr Qa ∗ token (GF := GF) γh ∗ nodeVacantA γ.cl id x ∗
        notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        □ (∀ νk, Qa νk -∗ □ (R.U L γw -∗ False) ∗ □ Rc L γw γf ∗ □ Rn L γw γf νk h)

/-- (D, the data helper's; G2 item 4, with the lead's B1/B2/F-B2/F-Lk rulings) **The server's rows of the open backend
after `Finalize`** (`bootstrap.go:302-345`, `:584-599`, `:63-70`): from the data store's code side after the walk
(`isDataStoreU`, `backendU`, `finU`, `snapU`), `bootOkK`'s backend rows at the crash tag `some i0` (`bootOkK_of_partsF`'s
inputs, `robust/BootFirstG.lean:196`: the record's field read-only `bkl ↦□ bk` (the store keeps it), `bootBackendRows` with code's share of the path's claim,
`newPostKM … (some i0)` over `Finalize`'s data, code's share `dataHalfKA`, D30 route (A)), the snapshot directory's open handle at the
realization's image predicate `img` and the store's removal facts at the floor its names pin (P0: `pinF`, `Rm`), and the backend's handover part `backendHoU` in place of `backendU` (L7; the open token `bOpen γB 1` goes to `Hnew`), since D67 lead 23 only through the one-use alarm observation `srvAlarmK` beside `newPostKM`, with the hook certificate's facts `srvHkRow`.
`Lk`/`Ir` are the open's (F-Lk: `backendU`/`finU` indexed by them, batch 3 item 8). -/
abbrev dataU.serverRows.law (L : GooseLocalGS GF)
    -- (I-R; D67 lead 12) the opened backend's meta-read mode (the born store's: `true`; M1's `FDU`: `false`)
    (rd : Bool := false) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (N : Nat) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat)
    (Ir : backend.BNames → IProp GF) (img : w64 → backend.Data → IProp GF) (γsd γd : GName) (bkl be ss : Loc),
    R.cfgOk cfg → R.dataNamesOk L cl N img γsd →
    ⊢ (R.FD L).isDataStoreO γd -∗ (R.FD L).backendU γd bkl Lk γr k0 Ir cfg true -∗ (R.FD L).finU γd bkl be Lk Ir cfg -∗
      (R.FD L).snapU γd ss ={⊤}=∗
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino),
        ⌜be = d.be ∧ bootBackendData γA d D⌝ ∗ bkl ↦□ bk ∗
        bootBackendRows cfg bk γA cil d cl (Lk := Lk) (rd := rd)
          (Hp := iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
        -- (I-B, I-L; G1, D67 lead 18) at the batch lock's installed resource, the server's `srvPr` at the open's read
        -- names, and the hook's certificate
        (∃ Hk : backend.Data → IProp GF, backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (fun _ => iprop(True)))) (bootLeft N) d.be
          (bootGo.withMemBkts D) (some i0) (fun _ => srvPr γr k0 γA.ph.ls) (fun _ => Hk) ∗
          -- (I-L; D67 lead 23, ledger) the hook certificate's two facts, for the installed writer's `srvFreezeCert`
          srvHkRow γA d.P γr k0 Hk ∗
          -- (I-B, I-F; D67 lead 23, ledger; codex-1 #92 7681585391) the backend's handover part only after the alarm
          -- observation at the synced writer (the born store's `bootClosed`), one use
          srvAlarmK γA d (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True)))) γr k0
            ((R.FD L).backendHoU γd bkl Lk Ir cfg d.γB i0)) ∗
        -- (claim tie step 4, lean's `bootOkK` `Hck`) the apply thread's half of the backend's claim ghost, at no claim
        dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
        dataHalfKA cfg.DataDir' ∗
        (∃ γf : GName, (R.FD L).pinF γd γf ∗
          □ snapDirInvH (config.snapDirOf cfg.DataDir') γsd img ((R.FD L).Rm γd γf)) ∗
        (R.FD L).isDataStoreO γd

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
