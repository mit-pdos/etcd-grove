/- Lean-first (no Rocq counterpart).

**DRAFT (the one-spec plan's M0, `notes/etcd-one-spec-plan.md` §1.1, §2, §3 and "M0 decisions"; agent OS-M0b,
2026-12-05): the vocabulary of the one `NewServer` triple**, `NewServer.specOne` (`Spec/.../NewServerOne.lean`):

- the data directory's state `DirState` (`fresh ctxs`: a first start, at raft's boot contexts, decision 4; `stopped w`,
  `crashed w`: the image a stop or a crash left, at its witnesses `w : DirImage`), the start point a successful call
  reaches (`dsStart`) and the modes proved so far (`srvModeOk`);
- the custody `SrvCustody` (`solo`: the caller holds the directory; `gen`: the generation's keep slot `srvKeepInv`, with
  the file system extension's instances as a record `SrvKeepCtx`, decision 2, and the backend's keeps `KbL KbcL` as
  fields, abstract here, decision 1);
- `srvMemberDir κ γ ρ id dd ds`, by cases over today's pieces (the solo cases: `specGAtA`'s `Hwdf`/`Hnboot`/`Hsloc`/
  `Hsdir`/`Hrauth` rows, `specR`'s and `specC`'s images with their premises; the `gen` cases: the `Pre` rows of
  `NewServer.crashAware_dist.law`), and the keep rows after the call (`srvDirRun`, `srvDirErr`);
- the §2/§3 bundles over today's pieces, in namespace `MemberDir` (decision 5: `srvEnvOk`/`srvCfgOk` are other
  definitions already): `envOk`, `cfgOk` (with `ρ`; the `bootGo` ties stay in `bootContract` until M2), `bootContract`
  (today's bootstrap contracts by the state), `kvMember` (the lessor's, auth names and network: their
  owners' sealed `lease.lessorFresh`, `auth.namesFresh`, `rafthttp.memberNet`, M1), and
  the post's `srvBuiltS`, `srvServed`, `netUp`, `srvLeaseRun`.

Definitions only, not sealed yet (M1 seals them in their owners' modules, with their laws); nothing uses them but the
draft triple.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KeepSlotRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FirstContractK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWatchBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestartGraceful
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.BootCfg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecover
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorFresh
public import Proof.go_etcd_io.etcd.server.v3.auth.NamesFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.DirFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqIds
public import Proof.go_etcd_io.raft.v3.NodeStartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## The state and the custody (§1.1) -/

section state
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The image's witnesses** (today's binders of `specR`/`specC`): its writer's names `ρo`, raft's durable state `S`,
the WAL's records `σ`, the consistent index `i`, the applied log `A`, the backend's data `D`, the membership `mb`,
the storage registry `M`. -/
structure DirImage where
  ρo : ReqNames
  S : RaftState
  σ : StorContents
  i : w64
  A : List EntryModel
  D : backend.Data
  mb : Membership
  M : GMap Loc MemStorNamesRec

/-- **The data directory's state** at the call: a first start (Go's `!haveWAL` branch), at raft's boot contexts
`ctxs` (M0 decision 4: `nodeBoot`'s), or the image a graceful stop (`stopped`) or a crash (`crashed`) left (its
`haveWAL` branch). -/
inductive DirState where
  | fresh (ctxs : List (List w8))
  | stopped (w : DirImage)
  | crashed (w : DirImage)

/-- The start point a successful call reaches: a first start's empty applied log and data; an image's own, or
(R3-34 S2) the revived `.snap.db`'s longer committed log. -/
def dsStart : DirState → List EntryModel → backend.Data → Prop
  | .fresh _, A', D' => A' = [] ∧ D' = ∅
  | .stopped w, A', D' | .crashed w, A', D' => (A', D') = (w.A, w.D) ∨ (w.A <+: A' ∧ w.A.length < A'.length)

/-- The modes proved so far (scope; widening deletes a case): a stop's or a crash's image restarts in a deployment
that never enables auth and does not revoke leases (no-mode N3 m5a, 2026-12-06: keyed on the KV names, the
deployment's auth setting `kv.au` and lease mode `kv.lm`, the restart specs' premises; until then on the server's auth
mode, off), the compactor off (`bootContract`'s ties: retention 0; M3 decision 2: the old crash law's coverage; the
`cmp` removal's Stage B′: until then the stop's case also `cmp = false`, which with `cfgOk`'s coupling gave the
retention). -/
def srvModeOk : DirState → KVNames → Prop
  | .fresh _, _ => True
  | .stopped _, kv => kv.au = false ∧ kv.lm ≠ .revocable
  | .crashed _, kv => kv.au = false ∧ kv.lm ≠ .revocable

-- (hNS H3, 2026-12-07) `SrvKeepCtx` moved down to `SrvKeep.lean` (`bootstrapContractK` takes it), unchanged.

/-- **Who holds the member's data directory during the call**: the caller (`solo`: the directory is the call's,
nothing crashes it), or the generation's keep slot (`gen X L γph γt kr KbL KbcL`: `srvKeepInv` at the generation `L`
under the extension's instances `X`, its phase's name `γph`, its crashed side's token name `γt`, its key `kr`, and the
backend's keeps `KbL KbcL`, today's parameters of `crashAware_dist.law`, which dist instantiates: M0 decision 1). -/
inductive SrvCustody (GF : BundledGFunctors) where
  | solo
  | gen (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
      (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF)

/-- Whether the loop runs in keep mode (`rnWalTokLM`'s `K`). -/
def SrvCustody.keeps {GF : BundledGFunctors} : SrvCustody GF → Bool
  | .solo => false
  | .gen .. => true

end state

/-! ## The data directory (§2.1) -/

section dir
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The member's data directory `dd` in state `ds`, held per `κ`** (DRAFT, §2.1's cases over today's pieces):
- `solo, fresh ctxs`: `specGAtA`'s `Hwdf` less its WAL-directory tie (in `MemberDir.cfgOk`), `Hnboot` (raft's sealed
  `raft.nodeStartAt … (.boot ctxs)`, M1), `Hsloc`/`Hsdir` (snap's sealed `snap.dirFresh`, M1) and `Hrauth`;
- `solo, stopped w`: `specR`'s image with its premises `restartNames`, `¬ clusterNoSnap`;
- `solo, crashed w`: `specC`'s image with its premises `restartNames`, `¬ clusterNoSnap`, `M = ∅`, G7;
- `gen …, fresh ctxs`: `crashAware_dist.law`'s fresh `Pre` (a first start's leftovers, `wal.bootResLeftK` less its
  tie: B4 S3's widening, aligned at M3, 2026-12-06; until then the fresh areas, `wal.bootResK`'s rows) with the rows
  of `specArmF_distK` it leaves outside (`Hnboot`'s `nodeBoot`, `Hsloc`, `Hrauth`);
- `gen …, crashed w`: the law's crash `Pre` with `specArmC_distK`'s premises `restartNames`, `¬ clusterNoSnap`;
- `gen …, stopped w`: `False` (no run keeps a stopped image: a graceful stop's image restarts `solo`). -/
def srvMemberDir (κ : SrvCustody GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (ds : DirState) :
    IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  match κ, ds with
  | .solo, .fresh ctxs =>
      iprop(memberAreasFresh dd ∗ raft.nodeStartAt γ.cl srvClusterN γ.vs id (.boot ctxs) ∗
        snap.dirFresh (γ.snapLoc id) ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec))
  | .solo, .stopped w =>
      iprop(⌜restartNames w.ρo ρ ∧ ¬ clusterNoSnap γ.cl⌝ ∗
        srvDiskImageAt γ w.ρo id dd w.S w.σ w.i w.A w.D w.mb w.M)
  | .solo, .crashed w =>
      iprop(⌜restartNames w.ρo ρ ∧ ¬ clusterNoSnap γ.cl ∧ w.M = ∅ ∧ (uint.nat w.i < w.σ.b → w.D ≠ ∅)⌝ ∗
        srvCrashImageAt γ w.ρo id dd w.S w.σ w.i w.A w.D w.mb w.M)
  | .gen X L γph γt kr KbL KbcL, .fresh ctxs =>
      letI := X.ext; letI := X.semOk; letI := X.has
      -- (hNS H4, 2026-12-07) the key also pins raft's names, the WAL area `a` and the snapshot hook `sd`;
      -- (hNS H4 (4b), 2026-12-08; G7 (A)) and raft's arm `x`, the vacancy's
      -- (hNS H7, (d)+F1 amendment (α), 2026-12-09) and the WAL row's state ghost `γw`, code's half of it
      -- (hNS H7, (d)+F1 amendments (u), (v″), coordinator-E #84 7543997377) and the backend file's one-shot `γk`,
      -- pending, and the snapshot map `γd`
      -- (hNS H7, T4 rev. 4, coordinator-E #84 7549400583, 7549709927) and the data row's state ghost `γdr`, code's half
      iprop(∃ (γd γc γi γo γoq : GName) (a : WalA GF) (sd : w64 → IProp GF) (x : CrashNames) (γw γk γdr : GName),
        ⌜kr = srvKeyF ρ γ γc γi γo γoq a sd x γw γk γd γdr ∧ γ.snapLoc id = some γd⌝ ∗
        -- (hNS H3, 2026-12-07) T3's one-shots, pending, their names the key's (allocated with the slot)
        dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ dghostVar γi (DFrac.own 1) false ∗
        -- (T4 rev. 3, G-F2, #84 7547214090) code's half of the backend file's one-shot (the slot's row holds the other)
        dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
        -- (hNS H7, N4 T4 rev. 2, 2026-12-08) the backend open's crashed-side token, its name the key's (allocated
        -- with the slot; `bootstrapContractK`'s `token γt` at `γt = kp.γo`)
        token γo ∗ token γoq ∗ (∃ (i : Nat) (o : Option WalDur), ghostVar γw (1 : Qp).half (WalRowSt.own i o)) ∗
        -- (G-S7c (a), coordinator-E #84 7551321537) code's `γdr` half, its snapshot claim written only at `.touch`
        (∃ x : Fs.Ino × DirCl × DataSub × bbolt.Data, ⌜dataJsTouchOnly x⌝ ∗ ghostVar γdr (1 : Qp).half x) ∗
        -- (hNS H7 (p′), coordinator-E #84 7542494279) the WAL area's rows at the key's area `a`
        ((walAreaFreshAK a (srvWalDirOf dd) ∗ dataAreaLeftK dd false) ∨
         (walAreaBlankAK a (srvWalDirOf dd) ∗ dataAreaLeftK dd true) ∨
         (walAreaUnnamedAK a (srvWalDirOf dd) ∗ dataAreaLeftK dd false)) ∗ nodeVacantA γ.cl id x ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init (KbL L) (KbcL L)
          kr γph γt L ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec))
  | .gen X L γph γt kr KbL KbcL, .crashed w =>
      letI := X.ext; letI := X.semOk; letI := X.has
      iprop(⌜restartNames w.ρo ρ ∧ ¬ clusterNoSnap γ.cl⌝ ∗ ∃ (γm γd : GName),
        ⌜kr = srvKeyR w.ρo γm w.D ∧ γ.snapLoc id = some γd⌝ ∗
        srvCrashImageRest γ w.ρo id dd w.S w.σ w.i w.A w.D w.mb w.M γm ∗ (∃ x, nodeVacantA γ.cl id x) ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd w.S (KbL L) (KbcL L)
          kr γph γt L ∗
        srvKeepPh γph (1 : Qp).half (.restart false false))
  | .gen .., .stopped _ => iprop(False)

/-- (F12, d4's FLAG 1; coordinator-E #84 7578613231) **The slot's phase after a successful call**: a restart's
`.restart true true`; a first start's `.first true true true`, with `γi` still pending (`srvFirstPend`): `NewServer`
writes no `Save` (raft runs from `Start`, `server.go:531`; `newRaftNode` only builds the node, `:321`), so the birth
(the first synced, non-blank `Save`) is after the return. -/
def srvRunPh : DirState → SrvKeepPh
  | .fresh _ => .first true true true
  | _ => .restart true true

/-- **The directory after a successful call** (`solo`: `emp`, the directory is inside the server, `srvStop.keep`;
`gen`: the slot's phase half at `srvRunPh ds` and the keep row's facts `srvKeepRowF`, the law's `Ok`). -/
def srvDirRun (κ : SrvCustody GF) (ds : DirState) (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) :
    IProp GF :=
  match κ with
  | .solo => iprop(emp)
  | .gen X _ γph _ _ _ _ =>
      letI := X.ext; letI := X.semOk; letI := X.has
      iprop(srvKeepPh γph (1 : Qp).half (srvRunPh ds) ∗ srvKeepRowF γ id dd γrn)

/-- **The directory after an error** (`solo`: `emp`; `gen`: half of the slot's phase at some phase, the law's
`Err`). -/
def srvDirErr (κ : SrvCustody GF) : IProp GF :=
  match κ with
  | .solo => iprop(emp)
  | .gen _ _ γph _ _ _ _ => iprop(∃ ph, srvKeepPh γph (1 : Qp).half ph)

end dir

/-! ## The bundles (§2, §3), over today's pieces -/

section bundles
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

namespace MemberDir

/-- **The environment** (§2.9): `Hpkg`, `Hcci`, `Hvoff`, `Hdisk` and the two
bound premises. -/
def envOk : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
    ⌜EtcdVerifyOff (GF := GF) ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 48 ∧
      storage.diskOk⌝)

/-- **The configuration's well-formedness** (§3, with `ρ`: M0 decision 5): the configuration's own fields, the
modes, the deployment's ties but `bootGo`'s (which stay in `bootContract` until M2), the names' ties (§2.2), the write
budget, and the read-only cells. -/
def cfgOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (dir : w64 → List GoString) (ρ : ReqNames) (m : lease.Mode) (N : Nat)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : IProp GF :=
  iprop(
    -- the configuration's own fields
    ⌜bootCfgOk cfg ∧ Fr cfg U ∧ mvcc.batchLimitOk cfg.CompactionBatchLimit' ∧
      v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') ∧ v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') ∧
      raftNode.bootCfg cfg ∧ lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg ∧ storage.openMmapOk cfg ∧
      cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') ∧
      (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p)⌝ ∗
    -- the modes
    ⌜v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret ∧
      (cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32) ∧
      lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au⌝ ∗
    -- the deployment's and the names' ties
    ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ γ.rule = srvRule (W64 0) γ.boot ∧ γ.boot.length ≤ 2 ^ 60 ∧
      peerURLsDir dir id U.peer ∧ etcdURLsFit U.peer ∧ etcdURLsFit U.client ∧
      cfg.Name'.length < 2 ^ 20⌝ ∗
    -- the write budget
    ⌜receiptBound GF ≤ N + 1 ∧ N + 7 + bootWB ≤ backend.wbInit⌝ ∗
    -- read-only cells
    isFeatureGate cfg.ServerFeatureGate' ∗ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
    zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U)

/-- **`bootstrap`'s contract by the directory's state** (M0 decision 5: until M2, when the proof takes `bootstrap`'s
specs as callees and the `bootGo` ties move into `cfgOk`): a first start's `bootstrapContractF` at the boot
contexts and the frame `R`; a stop's image `bootstrapGracefulContract`; a crash image the crash contract `bootstrapCrashContract`
(M3 decision: a crashed directory restarts under it, not the graceful one) with the deployment's names as `bootstrap.specCrashContract` takes them.
By the custody `κ` too (hNS H1, 2026-12-07: ledger "hNS H1"); (hNS H3, 2026-12-07: ledger "hNS H3") `(gen, fresh)` is the
first-start crash-mode contract over the keep slot's lent rows, `bootstrapContractK` (`gen`'s directory holds a first
start's leftovers, which `bootstrapContractF`'s fresh areas are not); the other cases have the same bodies at `solo` and
`gen`. -/
def bootContract (κ : SrvCustody GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ds : DirState)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  match κ, ds with
  | .solo, .fresh ctxs => bootstrapContractF R cfg U γ id ctxs N dir Fr
  -- (hNS H3, 2026-12-07) a first start over the generation's keep slot: the crash-mode contract over the slot's rows
  | .gen X L γph γt kr KbL KbcL, .fresh ctxs => bootstrapContractK R cfg U γ id ctxs N dir X L γph γt kr KbL KbcL Fr
  | _, .stopped _ => iprop(bootstrapGracefulContract cfg U γ id N dir ∗ ⌜cfg.AutoCompactionRetention' = W64 0⌝)
  | _, .crashed _ => iprop(bootstrapCrashContract cfg U γ id N dir ∗
      ⌜γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
        srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
        (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
        cfg.AutoCompactionRetention' = W64 0⌝)

/-! The request-id machinery (§2.3) is etcdserver's sealed `srvReqIds ρ E₀ id` (M1, `InvReqIds.lean`, over idutil's
`idutil.idMember`). -/

/-- This incarnation's fresh store names (§2.4's `srvKVFresh`). -/
def kvFresh (γr : ReadNames) (E₀ : apply.AEnv GF) : IProp GF :=
  iprop(srvApi.newServerStoreFreshA E₀.γs ∗ ghostMapAuth γr.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
    ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗ srvReadNamesFreshNK γr)

/-- **The KV and apply state** (§2.4). -/
def kvMember (ρ : ReqNames) (E₀ : apply.AEnv GF) : IProp GF :=
  iprop(⌜ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain true false false ∧ ρ.rd.kv.log0 = [[], []] ∧
      E₀.Nx = srvApi.kvNx ρ.rd⌝ ∗
    kvInv ρ.rd.raft ρ.rd.kv ∗ kvFresh ρ.rd E₀ ∗
    -- (d6 round (B) B2) the server's late slot, fresh (`srvLateFresh`)
    srvLateFresh ρ)

/-! The lessor's name (§2.5) and the auth names (§2.6) are their owners' sealed `lease.lessorFresh` and
`auth.namesFresh` (M1, `LessorFresh.lean`, `NamesFresh.lean`). -/

/-- `auth.namesFresh` is `srvAuthNamesFresh` (what today's `NewServer` arms take), until M5 deletes the
latter. -/
theorem namesFresh_true_iff_srv (γa : auth.AuthNames) :
    auth.namesFresh (GF := GF) γa ⊣⊢ srvAuthNamesFresh γa := by
  unfold srvAuthNamesFresh authNamesFreshTP
  exact auth.namesFresh_on_iff γa

/-! The network (§2.7) is rafthttp's sealed `rafthttp.memberNet γn (srvNet γ) γ.vs id dir` (M1, rafthttp's
`MemberNet.lean`; the frame `R` stays explicit, §1.5.2). -/

/-! ### The post's bundles -/

/-- The apply thread's KV state at the start point (§1.5.1: two cases until `restartKV kv [] = bootKVOn` is
checked; no-mode N3 m5a: at the auth applier's chain, every server's). -/
def startKV (kv : KVNames) : List EntryModel → apply.ApplyKV
  | [] => bootKVOn
  | A' => restartKV kv A'

/-- A restart at an empty applied log is at the first start's KV state, under `kvMember`'s facts ("M2 decisions",
`startKV`): what `startKV`'s `[]` case gives the image cases (no-mode N3 m5a: at the auth applier's chain). -/
theorem restartKV_nil (kv : KVNames) (hlog : kv.log0 = [[], []])
    (hch : kv.ch0 = apply.alarmChain true false false) : restartKV kv [] = bootKVOn := by
  simp [restartKV, crevOf, kvCrevOf, kvModel_nil, hlog, hch, bootKVOn]

/-- **The built part at the start point** (§1.2's `srvBuiltS`: `isServerBuiltC`'s form, `srvBuiltRC`, at the auth
component `.on γa`, every server's since no-mode N3 m5a, the loop's WAL token `LW`). -/
def srvBuiltS (γa : auth.AuthNames) (srv : Loc) (γA : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (k0 : Nat) (E₀ : apply.AEnv GF) (id : w64)
    (γn : NetNames GF) (γk : GName) (γrn : RNNames GF) (b : GoInterface) (at₀ : w64) (A' : List EntryModel)
    (N : Nat) (LW : IProp GF) : IProp GF :=
  srvBuiltRC (.on γa) srv γA ci TM E ρ ρ.rd k0
    (srvErM ρ E₀ (W64 0) (W64 0) (startKV ρ.rd.kv A') id (srvTrKey γn γk) (srvTrStopK γk))
    γrn b (W64 0) at₀ (W64 0) (startKV ρ.rd.kv A') N LW

/-- **The served rows** (§1.2's `srvServed`): the serve stock, watch, serve-built, storage version, monitors, ready
closer, (#99) the corruption checks' `srvCorruptRaw`, the `ClientCertAuthEnabled` cell and the auth store (no-mode N3 m5a: every server's). -/
def srvServed (srv : Loc) (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (dir : w64 → List GoString) : IProp GF :=
  iprop(srvServeStock srv E ∗ srvWatchBuilt srv E ∗ srvServeBuilt srv E cfg ∗ srvSVRes srv E ∗
    srvMonitorCfg srv cfg ∗
    -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
    srvCorruptRaw srv E dir ∗
    srvReadyCloser srv E ∗
    srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
    □ srvAuthStoreOn srv E.authMode E.RD)

/-- **The network after the call** (§2.7's post; etcdserver's, since `srvNetMember` is stated over the server's own
fields: "M1 decision"). -/
def netUp (γn : NetNames GF) (srv : Loc) (id : w64) (τ : SrvTr GF) : IProp GF :=
  iprop(srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
    ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ))

/-- **The lease subsystem after the call** (§1.2's `srvLeaseRun`: `specR`'s form, its lessor's
history from the `lease` bucket of the start point's data `D'`; at a first start `D' = ∅`), and, at a first start
only, `leaseTTLRowR` ("M2 decisions" (a): its `nodeStartedFresh` is `StartNode`'s; a restarted node is `RestartNode`'s,
and `specR`'s post never had the row). -/
def srvLeaseRun (srv : Loc) (E : apply.AEnv GF) (m : lease.Mode) (vs : List w64)
    (ds : DirState) (D' : backend.Data) : IProp GF :=
  iprop((∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
      ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧ ls.length = recs.length⌝ ∗
      lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
    match ds with
    | .fresh _ => leaseTTLRowR srv vs
    | _ => True)

end MemberDir

end bundles

end EtcdGrove
end Perennial

end
