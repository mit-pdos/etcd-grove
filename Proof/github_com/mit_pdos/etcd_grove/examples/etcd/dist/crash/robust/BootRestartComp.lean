/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt-ASM; branch `robust-m4-bt-asm/2026-12-09`, not for landing).** The concrete contract
`Bt` of `compK` (`RestartComp.lean`): `bootstrap(cfg)`'s restart branch over the two stores, and its proof
`bootRestartS_holds : bootRestartK.law (bootRestartS …)` from the callee specs (defs tier: they are hypotheses; a
linking module applies it to the linked specs).

`bootRestartS R cfg U γ id N dir w := bootRestartS.kept … ∗ bootRestartS.recover …`, `bootstrapCrashContractK`'s two
cases (`CrashContractK.lean`) with the keep slot's rows replaced by the stores, each the instance of CORE's
`bootstrap.wp_restartKeptG`/`wp_restartRecoverG` (`BootRestartG.lean`) at
* the WAL store's lens `bootRestartG.lens_storeR` (`WalRestartLens.lean`): `Wt := walRWQ γw γk γhw` (code's witness
  `walRW` with the run's keep slot's quarter `walHdlQ γhw` of the handle's one-shot, which the handle step shoots: S0
  reshape R3; the pre's `walRW γw γk γhw o ∗ walHdlQ γhw`), `Sl :=` the store
  `walStore walStoreN γw (fun w => walRepR a γk γhw γnm w ∗ X w) (token γtw)` (`X` the store's extra body, round 2) with `walAreaInv a`, phases `o`/`o.drop`, the result
  `walRestartPostH`; the backend's files forms `bootFwL`/`bootFwT` at it, `nt = false` (WAL3 round 2b: a crash may
  tear the WAL's tail; the torn law is the lent `wal.ValidSnapshotEntries.tornLawL.law`, a hypothesis of
  `bootRestartS.backend_of`; the torn tail `bootRestartG.tornTail_storeR`, proved), `Ph` the member's snapshot
  directory's bare handle at the data store's images `dataImgG` and removal facts `dataRmG` (`snapHandle`'s), the
  revival's token `snapSaved γd`, its take `bootRevTake` proved by `dataRevTake` (D13: `snapDir_take` with the counter
  `γm`, `dataImgG_parts`, `srvImageM_meta`, `dataImgRec_of_srvImageM`, `dataRecLaw`) from the pre's `walBornG g.γbn`,
  the client's payload move `dataKBRev` and the client's ties `dataClAt cl γ γm`; the kept case takes
  `storage.snapOpensOk` (a revival recovers);
* the data store's modes (`DataRestartOpen.lean`): `md0 := dataMd … γo`, `Fx := dataFx`, `Qu0 := dataQu0`,
  `Qc0 = Qs := dataQc0`, the path laws `dataPathLaw0`/`dataPathLawJ` (`dataPathLaw` is CORE's `bootPathLaw`, the
  same text: definitional). Both cases take the recovery's parameters `Kp := dataKp`, `bmJ := dataMd … γo1`,
  `QuJ`/`QcJ`/`QrJ := dataQuJ`/`dataQcJ`/`dataQrJ` (with `nt = false` a torn WAL reaches the revival's take in the kept
  case too); the recover case takes `dataRecLaw` at the WAL snapshot's pair (its premises, DATA-REC: `dbLive Ds`
  and the client's payload move `dataKBRen cl Ds`, in the recover case's pre; D10 R1, H7-D10e 2026-12-09: the pre's
  `cl.idx D ≤ cl.idx Ds` is no longer used, the move's bound being at the payload's current data, `dataRen_step`'s
  open `hTie`).
The pre is the custody's resources (code's WAL witness, `walFilesH`, the area's share, the stores' invariants,
`walAreaInv`, the data client's side) and the image's facts; the stores' names and states are bound inside the `□ ∀`
(`compK`'s `Bt` does not take them). The posts leave the data store at the open in flight (`dataKeptK`/`dataRecK`),
which the caller steps to `run true` (`dataPostRun`/`dataPostRec`, an update with two credits).

No `sorry`, no `axiom` here (T+B1, H7-D10e 2026-12-09: `dataRen_step`'s `hTie` discharged, from `Close`'s record, the
recovery's comparison and `dataRecLaw`'s `hidx`, here the image's index key). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartVse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTakeRestart

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The client's payload move at every image the revival can take** (persistent; the restart branch's pre conjunct,
the data analogue of `CrashContractK`'s `srvRevLaw`): for an index `j` above the backend's `i` and the WAL's base `b`
(`bootRevTake`'s premises), the client's certificate of an image `Dj` at `j` gives the payload's move from the backend's
data `D` to `Dj` (`dataRecLaw`'s `dataKBRen`; D10 R1, H7-D10e 2026-12-09: form B, from any pair whose committed data's
index is at most `Dj`'s, so `D` no longer constrains it). Not the image's to give (D13 (3), n2os 7563080285): the member-level
caller builds it with `srvKBWF_move` and its persisted-index floor's lower bound at `Dj`'s index, as
`srvBkRow_renameStep` (`KBStep.lean`:211-234); the restart branch holds neither `γq` nor the payload's names. -/
def dataKBRev (cl : DataCl GF) (D : backend.Data) (i b : w64) : IProp GF :=
  iprop(□ ∀ (j : w64) (Dj : backend.Data), ⌜uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ cl.imgC j Dj -∗
    dataKBRen cl Dj)

instance dataKBRev_persistent (cl : DataCl GF) (D : backend.Data) (i b : w64) :
    Persistent (dataKBRev (GF := GF) cl D i b) := by
  unfold dataKBRev; infer_instance

/-- **The data client at the member's names** (pure; the restart branch's premise): the client's image certificate is
the member's `srvImageM γ` and its index reader `metaIdxOf`, as `DataCl`'s fields document ("today's ...") and
`CompLaws`' `dataImgRec_srvImageM` assumes. ((β′), H7-restcrash 2026-12-09, applied by H7: the removal fact is the
data store's own, `dataRmG`, so its third conjunct, `cl.RmC` at the member's counter `γm`, is gone; `γm` is unused.) -/
def dataClAt (cl : DataCl GF) (γ : SrvRaft) (γm : GName) : Prop :=
  (∀ (j : w64) (Dj : backend.Data), cl.imgC j Dj = srvImageM γ j Dj) ∧
    (∀ Dj : backend.Data, cl.idx Dj = uint.nat (bkImage.metaIdxOf Dj))

/-- **The restart branch over the stores, the backend kept** (`bootstrapCrashContractK.kept` with the slot's rows
replaced by the WAL store at the phase `o` and the data store at `d`; see the file header). -/
def bootRestartS.kept (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (σ : StorContents) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (γd γm : GName) (cn : Nat)
      -- the WAL store: its area, names, code's phase and the phase's closed form
      (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γnm γds γtw : GName) (o : WalRPh) (md : WalMeta)
      (c0 : StorContents) (H : List StorContents) (m : Nat)
      -- the data store: its names, abstract state, the backend file's claim, the open's mode
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
      (IC0 : backend.Data → backend.Data → IProp GF) (Out0 : backend.Data → IProp GF) (gic0 gout0 γo : GName)
      -- the revival's recovery open (a torn WAL may reach it, `nt = false`)
      (IC1 : backend.Data → backend.Data → IProp GF) (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName),
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧
      -- (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) the bootstrap-log bounds for a boot member (`id ∈ γ.vs`):
      -- a member added later may save `Commit: 0` before it catches up (ledger 2026-12-10 "crash restart bounds")
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.commit) ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map
          apply.MemberM.peerURLs =
        ((memBoot (γ.boot.take (min (uint.nat i) γ.boot.length))).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem ∧
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk
          (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem) ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      M = ∅ ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 60 ∧
      -- the raft names (`bootContract`'s crashed case's ties)
      γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
      srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
      (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
      -- the WAL store's phase: a saved WAL, undropped, read as `σ`, at the member's id and the member's directory
      o.w = .made md (c0 :: H) m ∧ o.dr = false ∧ walRead o.Hs = some σ ∧ o.ic.1 = id ∧
      a.dir = srvWalDirOf cfg.DataDir' ∧
      -- the WAL store's extra body (`compKeepX`'s lifecycle half): timeless, kept by the drop record
      (∀ w, Timeless (X w)) ∧ walDropStable X ∧
      -- (#92 H7-lend2 2026-12-09, ledger "bootRestartS.kept/.recover tie the data store") the data store is the member's:
      -- its directory `cfg.DataDir'` and its snapshot directory's invariant at the member's location (`dataRevTake`'s
      -- take is the store's own snapshot directory's; the comp level's `compDiskI`, `compRestartTie`)
      dc.dd = cfg.DataDir' ∧ γ.snapLoc id = some dc.γd ∧
      -- the data store's backend at `D`; the client at the member's names (the revival's take reads its image and
      -- removal facts)
      d.db = some D ∧ dataClAt cl γ γm⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        -- the WAL: code's witness, the store and the area's invariants, the code-held files, the area's share
        walRW γw γk γhw o ∗ walHdlQ γhw ∗ walStore walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- the data client's side, both opens' inputs (the revival's recovery open's), the client's certificate laws
        dataClientR cfg dc cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
        dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC0 Out0 gic0 gout0 γo g.o.γq rfl cl.hKBt)) ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 g.o.γq rfl cl.hKBt)) ∗
        srvRestartDirs cfg.DataDir' ∗
        -- the snapshot directory at the data store's images and removal facts (`snapHandle`'s), the generation's take
        -- token at its boot floor `cn` ((β′), applied by H7: was the member's removal counter `γm` at `cn`)
        (⌜γ.snapLoc id = some γd ∧ cn ≤ cl.idx D⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g) iprop(emp) ∗
          dataTakeFree g cn) ∗
        -- the revival's take's inputs (`dataRevTake`): the generation's birth mark, the client's payload move
        walBornG g.γbn ∗ dataKBRev cl D i σ.base.index' ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ h : WalH GF, bootOkRK cfg γ id N dir σ o.Hs i L D M b (some i0) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ walRestartPostH X γw γhw (token γtw) o md h) ∗
          dataKeptK dc cl g γt d J i0 D γo ∗
          dataTakeFree g cn ∗
          snapDirInvL (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g)) }})

/-- **The restart branch over the stores, the `.snap.db` recovery** (`bootstrapCrashContractK.recover` over the
stores; the data store's received image `j ↦ Ds`). -/
def bootRestartS.recover (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (σ : StorContents) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
      (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (γd γm : GName) (cn : Nat)
      (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γnm γds γtw : GName) (o : WalRPh) (md : WalMeta)
      (c0 : StorContents) (H : List StorContents) (m : Nat)
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
      (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
      (gic0 gout0 γo gic1 gout1 γo1 : GName),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      (metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) ∧
      walReadFacts σ ∧
      -- (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) the bootstrap-log bounds for a boot member (`id ∈ γ.vs`):
      -- a member added later may save `Commit: 0` before it catches up (ledger 2026-12-10 "crash restart bounds")
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.commit) ∧ 0 < γ.cl.bootLen ∧
      γ.cl.bootLen = γ.boot.length ∧
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.b) ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      M = ∅ ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 60 ∧
      γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
      srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
      (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
      o.w = .made md (c0 :: H) m ∧ o.dr = false ∧ walRead o.Hs = some σ ∧ o.ic.1 = id ∧
      a.dir = srvWalDirOf cfg.DataDir' ∧
      (∀ w, Timeless (X w)) ∧ walDropStable X ∧
      -- the data store's backend at `D`, and the WAL snapshot's image `Ds` live, its data index not below the
      -- backend's (`dataRecLaw`'s premises, DATA-REC; D13 (1a), applied by H7; D26 (b) D3, #92 7609291060,
      -- 2026-12-11: the registry fact `dataRegAt` is gone from the pre, with the registry `γs`)
      d.db = some D ∧ dbLive Ds ∧ cl.idx D ≤ cl.idx Ds ∧
      -- (#92 H7-lend2 2026-12-09, ledger "bootRestartS.kept/.recover tie the data store") the data store is the member's:
      -- its directory `cfg.DataDir'` and its snapshot directory's invariant at the member's location (`dataRevTake`'s
      -- take is the store's own snapshot directory's; the comp level's `compDiskI`, `compRestartTie`)
      dc.dd = cfg.DataDir' ∧ γ.snapLoc id = some dc.γd ∧
      -- the client at the member's names (the revival's take reads its image and removal facts)
      dataClAt cl γ γm⌝ -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        walRW γw γk γhw o ∗ walHdlQ γhw ∗ walStore walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        -- the data client's side, both opens' inputs, the client's certificate laws
        dataClientR cfg dc cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
        dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
        -- the client's payload move to the image (`dataRecLaw`'s, from the image's certificate)
        dataKBRen cl Ds ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC0 Out0 gic0 gout0 γo g.o.γq rfl cl.hKBt)) ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 g.o.γq rfl cl.hKBt)) ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ cn ≤ cl.idx D⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g) iprop(emp) ∗
          dataTakeFree g cn) ∗
        -- the revival's take's inputs (`dataRevTake`): the generation's birth mark, the client's payload move
        walBornG g.γbn ∗ dataKBRev cl D i σ.base.index' ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ (is i1 : Fs.Ino) (h : WalH GF), bootOkRK cfg γ id N dir σ o.Hs j Ls Ds M b (some i1) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ walRestartPostH X γw γhw (token γtw) o md h) ∗
          R' ∗ dataRecK dc cl g γt d J γo1 j ∗
          dataTakeFree g cn ∗
          snapDirInvL (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g)) }})

/-- **`compK`'s `Bt`**: the restart branch over the stores, both cases. -/
def bootRestartS (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  iprop(bootRestartS.kept R cfg U γ id N dir w ∗ bootRestartS.recover R cfg U γ id N dir w)

instance bootRestartS_persistent (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) :
    Persistent (bootRestartS (GF := GF) R cfg U γ id N dir w) := by
  unfold bootRestartS bootRestartS.kept bootRestartS.recover; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [inj : go.BasicIntoValInj]

/-- **`bootstrapBackend`'s restart arm at the WAL store's files forms** (`bootstrapBackend.wp_proofRestartAtM`'s
statement at `nt = false`: `Fw := bootFwL` of the store, pinned at the phase's ids, read `σ` and history, `FwT :=`
`bootFwT`, the same files with the phase's incarnation torn; `Ph` the member's snapshot directory's bare handle, the
take's token `snapSaved γd`). Holds: `bootRestartS.backend_of`, from the lent torn law. -/
abbrev bootRestartS.backend.law : Prop :=
  ∀ [MemStorReg GF] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (o : WalRPh) (σ : StorContents) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
    o.dr = false → walRead o.Hs = some σ →
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) false
      (bootFwL (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs)
      (bootFwT (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd)

theorem backendPath_child (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    dataBkPath cfg = Fs.child (config.snapDirOf cfg.DataDir') go!"db" := by
  simp [dataBkPath, config.backendPathOf, Fs.child, slashB]

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
